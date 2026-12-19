import Sanri.CardiorespiratoryOutpatient
import Sanri.ClinicalOutpatient

namespace Sanri.MedicalFee.PhysiologicalProjection

/-! 合成した一患者・一施設の入力で、指定条項の採否だけを比較する。
CSV の読込、実施の適格性や請求全体への十分性は対象外。 -/

open Clinical

private def sample (t : Tariff) (es : List Evidence) (gaps : List Nat := []) : Facts :=
  ⟨t, .sixOrOlder, es, gaps, 90, 0, 1, 0, 0, 15, 0, none, none⟩

-- 同日二種類で今回の一件を求める。方向3は他方を算定していないことだけを要求。
private def psych (main other : Bool) :=
  psychChecks[2].test (sample .screening ([.multipleToday] ++
    (if main then [.principal] else []) ++ (if other then [.otherTodayCharged] else [])))

example : psychChecks[2].id = "primary/D285/note/unnumbered/1" := by decide
theorem dayProjection (main other : Bool) : psych main other = true → other = false := by
  cases main <;> cases other <;> decide
example : psych true false = true ∧ psych false false = false := by decide

-- GH 一枝一コード。一連の分割なし。月差0のみが既算定数に入る。
private def monthly (gaps : List Nat) :=
  loadChecks[12].test (sample .gh [] gaps)

example : loadChecks[12].id = "notice/D287/paragraph/1" := by decide
theorem monthProjection (gaps : List Nat) :
    monthly gaps = true ↔ (gaps.filter (· < 1)).length < 2 := by
  change (decide ((gaps.filter (· < 1)).length < 2)) = true ↔ _
  exact decide_eq_true_iff
example : monthly [1,0] = true ∧ monthly [0,0] = false := by decide

section
open Cardiorespiratory
-- 同日の負荷の一環として実施した肺気量分画測定。親を算定する。
private def included (separate : Bool) :=
  Outpatient.exerciseChecks[3].test
    ⟨{ item := .lungVolumes, sameDayCardiopulmonaryExercise := true },
     { (default : Outpatient.Evidence) with partOfExercise := true }⟩
    { included := if separate then none else some .d211SameDay }

-- 文字列の照合はビルド時の検査。採否の定理は下で別に証明する。
#guard Outpatient.exerciseChecks[3].id == "notice/D211/paragraph/1"
theorem inclusionProjection (separate : Bool) :
    included separate = true ↔ separate = false := by
  cases separate <;> decide
end

end Sanri.MedicalFee.PhysiologicalProjection
