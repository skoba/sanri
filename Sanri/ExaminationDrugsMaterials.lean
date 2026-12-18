import Sanri.Logic
import Sanri.Examinations

namespace Sanri.MedicalFee.ExaminationDrugsMaterials

/-! Ｄ５００・Ｄ６００。薬価・材料価格は大臣の定めにより解決済みの金額を入力する。
金額は非負有理数（円）とし、15円の判定前に丸めない。算定単位は呼出元が解決する。 -/
structure Amount where
  numerator : Nat
  denominator : Nat
  positiveDenominator : 0 < denominator
  deriving DecidableEq, Repr

/-- Ｄ５００：15円以下は０、超過分÷10を切り上げて１点を加える。 -/
def drugPoints (price : Amount) : Nat :=
  if price.numerator ≤ 15 * price.denominator then 0 else
    let excess := price.numerator - 15 * price.denominator
    let divisor := 10 * price.denominator
    (excess + divisor - 1) / divisor + 1

/-- 点数にも非負有理数を使い、材料の端数を丸めない。 -/
abbrev Points := Amount

def materialPoints (price : Amount) : Points :=
  ⟨price.numerator, 10 * price.denominator, Nat.mul_pos (by decide) price.positiveDenominator⟩

def add (a b : Points) : Points :=
  ⟨a.numerator * b.denominator + b.numerator * a.denominator,
   a.denominator * b.denominator, Nat.mul_pos a.positiveDenominator b.positiveDenominator⟩

def wholePoints (n : Nat) : Points := ⟨n, 1, by decide⟩
def totalMaterials (prices : List Amount) : Points :=
  (prices.map materialPoints).foldl add (wholePoints 0)

structure Assessment where
  general : Examinations.Assessment
  drugs : Nat
  materials : Points
  deriving DecidableEq, Repr

def Assessment.total (a : Assessment) : Points :=
  add (wholePoints (a.general.total + a.drugs)) a.materials

inductive Result where
  | calculated (details : Assessment)
  | requiresOutsourcingRule
  deriving DecidableEq, Repr

/-- 二重合算を防ぐため既存の日次入力の薬剤・材料欄は空にして使う。
特則がある薬剤はＤ５００の通常式に入れず、別の特則モデルで解決する。 -/
def assessDaily (existing : Examinations.DailyContext) (drugPrices materialPrices : List Amount) :
    Option Result := do
  if existing.drugs != .none || !existing.section6MaterialPoints.isEmpty then none else
    match ← Examinations.assess existing with
    | .requiresOutsourcingRule => some .requiresOutsourcingRule
    | .calculated general => some (.calculated {
        general := general
        drugs := (drugPrices.map drugPoints).sum
        materials := totalMaterials materialPrices })

example : (List.map (fun yen => drugPoints ⟨yen, 1, by decide⟩) [0, 14, 15, 16, 25, 26, 35, 36]) =
    [0, 0, 0, 2, 2, 3, 3, 4] := by decide
example : drugPoints ⟨1501, 100, by decide⟩ = 2 := by decide
example : drugPoints ⟨2501, 100, by decide⟩ = 3 := by decide
example : materialPoints ⟨15, 1, by decide⟩ = ⟨15, 10, by decide⟩ := rfl
example : (assessDaily {} [⟨26, 1, by decide⟩] [⟨15, 1, by decide⟩]) =
    some (.calculated ⟨⟨0, 0, 0, 0, 0, 0⟩, 3, ⟨15, 10, by decide⟩⟩) := by decide
example : assessDaily { drugs := .ordinary 3 } [] [] = none := by decide
example : assessDaily { section6MaterialPoints := [1] } [] [] = none := by decide

end Sanri.MedicalFee.ExaminationDrugsMaterials

namespace Sanri.MedicalFee.ExaminationDrugsMaterials
open Sanri.Logic

private def source (location : String) : SourceRef :=
  ⟨.primaryText, "令和8年厚生労働省告示第69号・別表第一", "令和8年度・2026-10-22取得版",
    "PDF212頁 " ++ location, .checkedAgainstSource,
    some "https://www.mhlw.go.jp/content/12400000/001686842.pdf"⟩

/-- 単位・使用・特則なしを確認した通常薬剤。some は適用薬価確認済み。
正の超過分の切上げは、分子から1を引いた商の次の整数。 -/
def drugBody : Rule (Option Amount) Examinations.Drugs :=
  ⟨"primary/D500/heading", source "D500本文", fun c r =>
    ∀ p, c = some p → 15 * p.denominator < p.numerator →
      r = .ordinary ((p.numerator - 15 * p.denominator - 1) / (10 * p.denominator) + 1 + 1)⟩

def lowPrice : Rule (Option Amount) Examinations.Drugs :=
  ⟨"primary/D500/note/1", source "D500注1", fun c r =>
    ∀ p, c = some p → p.numerator ≤ 15 * p.denominator → r = .none⟩

def drugTariff : Rule (Option Amount) Examinations.Drugs :=
  ⟨"primary/D500/note/2", source "D500注2", fun c _ => c.isSome⟩

def drugRules := [drugBody, lowPrice, drugTariff]

def charge (p : Amount) : Examinations.Drugs :=
  if p.numerator ≤ 15 * p.denominator then .none else .ordinary (drugPoints p)

theorem drug_iff (p : Amount) (r : Examinations.Drugs) :
    Satisfies drugRules (some p) r ↔ r = charge p := by
  simp [drugRules, satisfies_cons, satisfies_nil, drugBody, lowPrice, drugTariff, charge]
  split
  · rename_i h
    simp [h, Nat.not_lt.mpr h]
  · rename_i h
    have he : p.numerator - 15 * p.denominator + 10 * p.denominator - 1 =
        p.numerator - 15 * p.denominator - 1 + 10 * p.denominator := by omega
    have hd := Nat.mul_pos (show 0 < 10 by decide) p.positiveDenominator
    simp [drugPoints, h, Nat.lt_of_not_ge h, he, Nat.add_div_right _ hd]

theorem legacyDrug (p : Amount) : (charge p).points = drugPoints p := by
  unfold charge
  split <;> simp_all [Examinations.Drugs.points, drugPoints]

theorem drugDetermines (p : Amount) : DeterminesAt drugRules (some p) :=
  ⟨⟨_, (drug_iff p _).2 rfl⟩, fun a b ha hb =>
    ((drug_iff p a).1 ha).trans ((drug_iff p b).1 hb).symm⟩

/-- 指定材料の適用価格を確認。既存型の表現を分母10倍に固定する。 -/
def materialBody : Rule (Option Amount) Points :=
  ⟨"primary/D600/heading", source "D600本文", fun c r =>
    ∀ p, c = some p → r.numerator = p.numerator ∧ r.denominator = 10 * p.denominator⟩

def materialTariff : Rule (Option Amount) Points :=
  ⟨"primary/D600/note/unnumbered/1", source "D600注", fun c _ => c.isSome⟩

def materialRules := [materialBody, materialTariff]

theorem material_iff (p : Amount) (r : Points) :
    Satisfies materialRules (some p) r ↔ r = materialPoints p := by
  cases r
  simp [materialRules, satisfies_cons, satisfies_nil, materialBody, materialTariff, materialPoints]

theorem materialDetermines (p : Amount) : DeterminesAt materialRules (some p) :=
  ⟨⟨_, (material_iff p _).2 rfl⟩, fun a b ha hb =>
    ((material_iff p a).1 ha).trans ((material_iff p b).1 hb).symm⟩

example : ¬ SatisfiableAt drugRules none ∧ ¬ SatisfiableAt materialRules none := by
  simp [SatisfiableAt, drugRules, materialRules, satisfies_cons, drugTariff, materialTariff]

example : [15,16,25,26].map (fun n => charge ⟨n,1,by decide⟩) =
    [.none, .ordinary 2, .ordinary 2, .ordinary 3] := by decide

end Sanri.MedicalFee.ExaminationDrugsMaterials
