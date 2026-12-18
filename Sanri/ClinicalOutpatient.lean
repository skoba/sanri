import Sanri.NuclearMedicine
import Sanri.PhysiologicalRemarks
import Sanri.ClinicalTariff
import Sanri.ExamChecks

namespace Sanri.MedicalFee.Clinical
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)
open PhysiologicalExaminations (AgeGroup additionRate)

/- 一患者・一施設・選択済み一候補。リストは関連事実を全て確認した後の真集合。
月差0は同じ暦月。各履歴は当該検査の既算定（D287では枝ごと）。 -/
inductive Evidence where
  | derivedOnly | multipleMethods | principalMethod
  | pigmented | alopecia | actinic | diagnosis | followUp | newOther | necessary | reason
  | multipleToday | principal | otherTodayCharged | standardized | established
  | approx40 | approx60 | earlyDetection | physician | instructed | onsite | analyzed | recorded
  | listedForItem | shortWais | similarities | symbolSearch | gazeProgram | continuousGaze
  | coghealth | doctorOrNurse | psychologist | employed20190331 | examEligible
  | reading | specificDisorder | detailedGrounds | nationalScreen
  | serialAfterLoad | continuousAfterLoad | liver | renal | icgEtc | renalMethod
  | scopePerformed | scopeBilled | injectionFee | drawFee | assayFee | drugIncluded
  | renalAndInulin | splitSeries | biochem | applicableLoad | adrenalSampling | samplingFee
  | usual | insulinBoth | peptideBoth | lactose | drugOutsideD500 | singleSugar | changeMeasured
  | collectionFee | fluoroscopyFee | stimulus | gastricOrBloodAnalysis | probePapilla
  | bileStimulus | fractions | doubleTube | secretinIV | volumeBicarbAmylase | enzymeFee
  | splitSides | splitMethods | incontinent | motionPad | quantified | padFee
  | skin | skinMethod | preMedicationSensitivity | irradiation
  | strongSuspicion | identifyAntigen | tolerance | writtenExplained | delivered | chartCopy
  | medicationFee | procedureFee | mealFee | guide2017
  | eligibleIsotopeExam | sameTracerMultiple | separateNuclide | priorSeries | imaging | judgmentThisMonth
  deriving DecidableEq

structure Facts where
  item : Tariff
  age : AgeGroup
  evidence : List Evidence
  gaps : List Nat
  minutes : Nat
  priorEndocrinePoints : Nat
  sites : Nat
  allergensByStrength : Nat
  exposures : Nat
  years : Nat
  priorYear : Nat
  registration : Option Registration
  periodRecord : Option PhysiologicalExaminations.PeriodRecord

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
def Facts.within (f : Facts) (m : Nat) := (f.gaps.filter (· < m)).length
def Facts.registered (f : Facts) :=
  f.registration.any fun r => r.conforms && r.filed && r.validOnServiceDate
def bundled (f : Facts) := !f.has .injectionFee && !f.has .drawFee && !f.has .assayFee

abbrev Check := ExamCheck Facts

def note (d i page : String) (p : Facts → Bool) : Check :=
  ⟨"primary/" ++ d ++ "/note/" ++ i, primary ("PDF" ++ page ++ "頁 " ++ d ++ "注" ++ i),
    fun f => f.item.rate.division != d || p f⟩

def n (d i page : String) (p : Facts → Bool) : Check :=
  ⟨"notice/" ++ d ++ "/paragraph/" ++ i, notice ("PDF" ++ page ++ "頁 " ++ d ++ "(" ++ i ++ ")"),
    fun f => f.item.rate.division != d || p f⟩

def exception (f : Facts) := f.has .newOther && f.has .necessary

def original := note "D282-4" "unnumbered/1" "205" fun f => f.within 4 == 0

-- 通知による適用範囲改訂。本文単独の original との単純な連言にはしない。
def skinChecks : List Check := [
  { original with test := fun f => original.test f || exception f },
  n "D282-4" "unnumbered" "434" fun f => f.within 4 == 0 ||
    (exception f && f.has .reason && f.within 1 == 0),
  n "D282-4" "unnumbered" "434" fun f =>
    (f.has .pigmented || f.has .alopecia || f.has .actinic) &&
    (f.has .diagnosis || f.has .followUp)]

-- 通知の連続する三見出しの後に置かれた共通段落。
def psych (i : Nat) (p : Facts → Bool) : Check :=
  let page := if i < 8 then "434" else if i == 8 then "434–435" else "435"
  ⟨"notice/D285/paragraph/" ++ toString i,
    notice ("PDF" ++ page ++ "頁 D283〜285(" ++ toString i ++ ")"), fun f =>
    !(283 <= f.item.rate.code && f.item.rate.code <= 285) || p f⟩

def deemed (f : Facts) := f.has .employed20190331 || f.has .examEligible

-- 基準日に限る。立会い者の資格に関する命題を実施料とは分ける。
def psychologistRule : Rule Facts Bool :=
  ⟨"notice/D285/paragraph/15", notice "PDF435頁 D283〜285(15)",
    fun f b => b = (f.has .psychologist || deemed f)⟩

def psychChecks : List Check :=
  ["D283","D284","D285"].map (fun d => note d "unnumbered/1" (if d == "D285" then "206" else "205")
    fun f => !f.has .otherTodayCharged && (!f.has .multipleToday || f.has .principal)) ++ [
  psych 1 fun f => f.has .standardized && f.has .established,
  psych 2 fun f => f.has .onsite && (f.has .physician || f.has .instructed) && f.has .analyzed &&
    (f.item != .screening || f.has .earlyDetection) &&
    (match f.item.rate.number with
    | 1 => f.has .approx40
    | 2 => f.has .approx60
    | _ => f.minutes >= 90),
  psych 3 fun f => f.has .recorded,
  psych 4 fun f => f.item != .development || f.has .listedForItem,
  psych 5 fun f => f.item != .developmentComplex || f.has .listedForItem,
  psych 6 fun f => f.item != .developmentAdvanced || (f.has .listedForItem && !f.has .shortWais),
  psych 7 fun f => f.item != .personality || f.has .listedForItem,
  psych 8 fun f => f.item != .personalityComplex || f.has .listedForItem,
  psych 9 fun f => f.item != .personalityAdvanced || f.has .listedForItem,
  psych 10 fun f => (f.item != .screening || (f.has .listedForItem &&
      (!f.has .gazeProgram || f.has .continuousGaze))) &&
    (f.item != .otherEasy || (f.has .listedForItem && (!f.has .reading || f.has .specificDisorder))),
  psych 11 fun f => f.item != .screening || f.within 3 == 0 || f.has .necessary,
  psych 11 fun f => f.item != .screening || f.within 3 == 0 ||
    (f.has .reason && f.has .detailedGrounds),
  psych 12 fun f => f.item != .cognitiveComplex || f.has .listedForItem,
  psych 13 fun f => f.item != .cognitiveAdvanced || f.has .listedForItem,
  psych 14 fun f => !f.has .nationalScreen,
  psych 10 fun f => f.item != .otherEasy || !f.has .coghealth ||
    f.has .doctorOrNurse || f.has .psychologist || deemed f,
  ⟨"clarification/r08-08/question/11",
    ⟨.clarification, "疑義解釈その8", "2026-06-17", "PDF7頁 別添1 医科問11",
      .checkedAgainstSource, some "https://www.mhlw.go.jp/content/12400000/001712853.pdf"⟩,
    fun f => f.item.rate.code != 283 || !f.has .shortWais ||
      (f.item == .development && f.has .similarities && f.has .symbolSearch)⟩]

def endocrine (i : Nat) : Check :=
  n "D287" (toString (i+2)) (if i < 4 then "436" else if i == 4 then "436–437" else "437")
    fun f => f.item.rate.number != i || f.has .applicableLoad

def loadChecks : List Check := [
  note "D286" "1" "206" fun f => !f.has .scopePerformed || f.has .scopeBilled,
  note "D286" "2" "206" bundled,
  n "D286" "1" "436" fun f => f.has .serialAfterLoad || f.has .continuousAfterLoad,
  n "D286" "2" "436" fun f => (!f.has .liver || f.has .icgEtc) && (!f.has .renal || f.has .renalMethod),
  n "D286" "3" "436" fun f => f.has .renal || f.has .liver,
  n "D286" "4" "436" fun f => !f.has .drugIncluded,
  n "D286-2" "1" "436" fun f => bundled f && !f.has .drugIncluded,
  n "D286-2" "2" "436" fun f => f.within 6 == 0,
  ⟨"notice/D286-2/paragraph/3", notice "PDF436頁 D286-2(3)", fun f =>
    !(f.item == .inulin || (f.item == .clearance && f.has .renal)) ||
    !f.has .renalAndInulin || f.has .principal⟩,
  ⟨"primary/D287/item/1/note", primary "PDF206頁 D287 1イ注", fun f =>
    f.item != .gh || f.within 1 < 2⟩,
  note "D287" "1" "206" fun f => f.priorEndocrinePoints < 3600,
  note "D287" "2" "206" bundled,
  n "D287" "1" "436" fun f => !f.has .splitSeries && f.within 1 < (if f.item == .gh then 2 else 1),
  n "D287" "2" "436" fun f => !f.has .biochem,
  endocrine 1, endocrine 2, endocrine 3, endocrine 4, endocrine 5, endocrine 6,
  n "D287" "9" "437" fun f => !f.has .drugIncluded,
  ⟨"primary/D287/note/2", primary "PDF206頁 D287注2ただし書", fun f =>
    f.item.rate.code != 287 || !f.has .samplingFee || f.has .adrenalSampling⟩,
  n "D287" "10" "437" fun f => !f.has .samplingFee || f.has .adrenalSampling,
  note "D288" "unnumbered/1" "206" bundled,
  n "D288" "1" "437" fun f => !f.has .biochem && !f.has .splitSeries,
  n "D288" "2" "437" fun f => f.item != .detailed ||
    (f.has .usual && (f.has .insulinBoth || f.has .peptideBoth)),
  n "D288" "3" "437" fun f => !f.has .lactose || !f.has .drugOutsideD500,
  n "D288" "4" "437" fun f => !f.has .singleSugar || f.has .changeMeasured,
  n "D288" "5" "437" fun f => !f.has .drugIncluded,
  note "D289" "unnumbered/1" "206" fun f =>
    !f.has .injectionFee && !f.has .collectionFee && !f.has .assayFee && !f.has .fluoroscopyFee,
  n "D289" "1" "437" fun f => f.item != .gastric || (f.has .stimulus && f.has .gastricOrBloodAnalysis),
  n "D289" "2" "437" fun f => f.item != .bile || (f.has .probePapilla && f.has .bileStimulus && f.has .fractions),
  n "D289" "3" "437–438" fun f => f.item != .secretin ||
    (f.has .doubleTube && f.has .secretinIV && f.has .volumeBicarbAmylase),
  n "D289" "3" "437–438" fun f => f.item != .secretin || !f.has .enzymeFee,
  n "D289" "4" "438" fun f => !f.has .drugIncluded,
  n "D290" "unnumbered" "438" fun f => !f.has .splitSides && !f.has .splitMethods,
  n "D290-2" "unnumbered" "438" fun f =>
    f.has .incontinent && f.has .motionPad && f.has .quantified && f.within 1 == 0,
  n "D290-2" "unnumbered" "438" fun f => !f.has .padFee]

def inpatientOnly := n "D291-3" "1" "438" fun _ => false

def allergyChecks : List Check := [
  n "D291" "1" "438" fun f => f.sites > 0 && (f.item == .early) == (f.sites <= 21),
  n "D291" "2" "438" fun f => (f.item == .late) == (f.sites >= 22),
  n "D291" "3" "438" fun f => !f.has .skin || (f.has .skinMethod && !f.has .drugOutsideD500),
  n "D291" "4" "438" fun f => !f.has .skin || f.allergensByStrength == 0 ||
    f.sites == f.allergensByStrength,
  n "D291" "5" "438" fun f => !f.has .preMedicationSensitivity,
  n "D291" "6" "438" fun f => !f.has .irradiation || f.sites == f.exposures,
  note "D291-2" "1" "207" fun f => f.registered && f.years < 16 && f.priorYear < 3,
  note "D291-2" "2" "207" fun f => !f.has .medicationFee && !f.has .injectionFee && !f.has .procedureFee,
  n "D291-2" "1" "438" fun f => f.years < 16 && f.within 12 < 3 &&
    f.has .strongSuspicion && (f.has .identifyAntigen || f.has .tolerance),
  n "D291-2" "2" "438" fun f => f.has .writtenExplained && f.has .delivered && f.has .chartCopy,
  n "D291-2" "3" "438" fun f => !f.has .mealFee,
  n "D291-2" "4" "438" fun f => f.has .guide2017,
  n "D291-2" "5" "438" fun f => !f.has .drugIncluded,
  note "D291-3" "unnumbered/1" "207" fun f => f.registered && f.within 2 == 0,
  inpatientOnly,
  n "D291-3" "2" "438–439" fun f => f.has .writtenExplained && f.has .delivered && f.has .chartCopy]

def isotope (f : Facts) := f.item.rate.code == 292 || f.item.rate.code == 293

def isotopeChecks : List Check := [
  ⟨"primary/D292/note/1", primary "PDF207頁 D292注1", fun f =>
    !isotope f || !f.has .sameTracerMultiple || f.has .principal⟩,
  note "D292" "2" "207" fun f => !f.has .priorSeries,
  note "D292" "3" "207" fun f => !f.has .separateNuclide,
  note "D293" "unnumbered/1" "207" fun f => !f.has .separateNuclide,
  ⟨"primary/D293/heading", primary "PDF207頁 D293本・1", fun f =>
    f.item.rate.code != 293 || (!f.has .imaging && (f.item != .uptake || !f.has .priorSeries))⟩,
  ⟨"primary/ch2-part3-section3-subsection11/general/unnumbered", primary "PDF207頁 RI通則",
    fun f => f.item != .judgment || f.has .eligibleIsotopeExam⟩,
  note "D294" "unnumbered/1" "207" fun f => !f.has .judgmentThisMonth,
  ⟨"notice/ch2-part3-section3/general/1", notice "PDF404頁 第3節1", fun f =>
    f.item != .judgment || !f.has .judgmentThisMonth⟩]

def needsRecord (f : Facts) := [Tariff.derm,.screening,.inulin,.drug].contains f.item

def common : List Check := [
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部14", fun f =>
    !f.has .multipleMethods || f.has .principalMethod⟩,
  ⟨"notice/ch2-part3/general/15", notice "PDF327頁 第3部15", fun f =>
    !needsRecord f || f.periodRecord.any (·.correct)⟩]

def checks := common ++ skinChecks ++ psychChecks ++ loadChecks ++ allergyChecks ++ isotopeChecks

structure Amount where
  base : Nat
  judgment : Nat
  totalTenths : Nat
  deriving DecidableEq

/-- 同一月に先行する実施分を確定し、上限までの差分だけを配分する。 -/
def subtotal (f : Facts) :=
  if f.item.rate.division == "D291" then
    min 21 f.sites * Tariff.early.rate.points + (f.sites - 21) * Tariff.late.rate.points
  else if f.item.rate.code == 287 then min f.item.rate.points (3600 - f.priorEndocrinePoints)
  else if f.item == .judgment then 0 else f.item.rate.points

def fee (f : Facts) :=
  if f.item == .judgment || (isotope f && !f.has .judgmentThisMonth) then Tariff.judgment.rate.points else 0

def total (f : Facts) (b j : Nat) :=
  b * (10 + additionRate f.age f.item.rate.code .ordinary) +
    j * (10 + additionRate f.age 294 .radioisotopeJudgment)

def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  ⟨"primary/" ++ path, primary ("PDF" ++ r.page ++ "頁 " ++ path ++ " 枝" ++ toString r.branch),
    fun f a => f.item = t → a.base = subtotal f⟩

def judgmentRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3-subsection11/general/unnumbered",
    primary "PDF207頁 RI通則・D294", fun f a => a.judgment = fee f⟩

theorem capped (f : Facts) (h : f.item.rate.code = 287)
    (prior : f.priorEndocrinePoints ≤ 3600) :
    f.priorEndocrinePoints + subtotal f ≤ 3600 := by
  have hd : f.item.rate.division ≠ "D291" := by
    revert h
    cases f.item <;> decide
  simp [subtotal, h, hd]
  omega

/-- 判断料を除く年齢加算込み実施料を核医学の選択に渡す。整数点に限る。 -/
def nuclearItem (f : Facts) (a : Amount) : Option NuclearMedicine.Item := do
  let x := a.totalTenths - 10 * a.judgment
  if x % 10 != 0 then none
  else match f.item.rate.code with
    | 292 => some (.d292 (x / 10))
    | 293 => some (.d293 (x / 10))
    | _ => none

theorem nuclear_exact {f : Facts} {a : Amount} {i : NuclearMedicine.Item}
    (h : nuclearItem f a = some i) :
    (NuclearMedicine.basePoints i).map (· * 10) = some (a.totalTenths - 10 * a.judgment) ∧
    NuclearMedicine.principalRuleApplies i = true := by
  simp [nuclearItem] at h
  split at h <;> simp at h
  all_goals
    obtain ⟨hmod, rfl⟩ := h
    simp [NuclearMedicine.basePoints, NuclearMedicine.principalRuleApplies]
    omega

def ageRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1・2",
    fun f a => a.totalTenths = total f a.base a.judgment⟩

def eligibilityRules : List (Rule Facts Amount) := checks.map ExamCheck.rule

def rules (t : Tariff) := baseRule t :: judgmentRule :: ageRule :: eligibilityRules

def evaluate (f : Facts) : Option Amount :=
  if checks.all (·.test f) then some ⟨subtotal f, fee f, total f (subtotal f) (fee f)⟩ else none

theorem iff_evaluate (f : Facts) (a : Amount) :
    Satisfies (rules f.item) f a ↔ evaluate f = some a := by
  rw [rules, eligibilityRules, satisfies_cons, satisfies_cons, satisfies_cons, ExamCheck.all_iff]
  cases a
  simp only [baseRule, judgmentRule, ageRule, evaluate]
  split <;> grind

theorem noDrugSolution (f : Facts) (h : f.item = .drug) :
    ¬ SatisfiableAt (rules f.item) f := by
  rintro ⟨a, ha⟩
  have mem : inpatientOnly ∈ checks := by
    simp only [checks, List.mem_append]
    exact Or.inl (Or.inr (by simp [allergyChecks]))
  have bad : inpatientOnly.test f = true := by
    apply ha (ExamCheck.rule inpatientOnly)
    simp only [rules, eligibilityRules, List.mem_cons]
    exact Or.inr (Or.inr (Or.inr (List.mem_map.mpr ⟨_, mem, rfl⟩)))
  simp [inpatientOnly, n, h, Tariff.rate] at bad

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f :=
  ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if (needsRecord f && f.periodRecord.isNone) ||
    (f.item.rate.code == 287 && f.priorEndocrinePoints < f.within 1 * f.item.rate.points &&
      f.priorEndocrinePoints < 3600) || ((f.item == .food || f.item == .drug) && f.registration.isNone) ||
    (f.item == .food && ((f.priorYear < 3) != (f.within 12 < 3) ||
      PhysiologicalExaminations.ageGroup f.years (f.age == .newborn) != some f.age)) then none
  else some (evaluate f)

theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

/-- 旧 assess の本体と判断料を別成分として足した値。年齢の確定後に限る。 -/
theorem assess_eq (f : Facts) (years : Nat) (newborn : Bool)
    (h : PhysiologicalExaminations.ageGroup years newborn = some f.age) :
    (do
      let b ← PhysiologicalExaminations.assess
        {kind := 1, code := f.item.rate.code, scheduledPoints := subtotal f} years newborn
      let j ← PhysiologicalExaminations.assess
        {kind := 2, code := 294, component := .radioisotopeJudgment, scheduledPoints := fee f} years newborn
      pure (b.total.tenths + j.total.tenths)) = some (total f (subtotal f) (fee f)) := by
  simp [PhysiologicalExaminations.assess, PhysiologicalExaminations.Assessment.total, h, total,
    Nat.mul_add, Nat.mul_comm]

end Sanri.MedicalFee.Clinical
