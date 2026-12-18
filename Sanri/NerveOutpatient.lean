import Sanri.NerveTariff

namespace Sanri.MedicalFee.Nerve
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)
open PhysiologicalExaminations (AgeGroup additionRate)

inductive Side where
  | left | right
  deriving DecidableEq

inductive Site where
  | arm (s : Side) | leg (s : Side) | face (s : Side) | trunk (s : Side) (back : Bool)
  deriving DecidableEq

def Site.unit : Site → Site
  | .face _ => .face .left
  | .trunk .. => .trunk .left false
  | s => s

inductive Fiber where
  | sensory | motor
  deriving DecidableEq

/-- 混合神経の別測定は同じ神経IDの異なる線維として入力する。 -/
structure NerveKey where
  id : Nat
  side : Side
  fiber : Fiber
  deriving DecidableEq

inductive Evidence where
  | derivedOnly | multipleMethods | mainMethod
  | needle | phrenicIndication | beforeImplant | priorBeforeImplant
  | motorDisorderDiagnosis | singleOrPairedPulse | myastheniaDiagnosis
  | trainedExperiencedDoctor | motorUnitEvaluation | certificateAttached | dateFacilityDiagnosis
  | detailedNecessity | peripheralSeverityAndEffect | stimulatedThreshold
  | comprehensiveExamAndDiagnosis | child | chart19 | chart19Child | dedicatedNeurologist
  | doctorFiledAndCurrent | explainedPatientAndFamily | relatedSeriesCharged
  | sweatIndication | iodineOrCapsule | wholeBodyMapped | effectAssessment
  | directDoctor | monitoredByStaff | sameBuilding | constantContact | immediateResponse
  | nerveInjuryRepairOrEntrapment | trained | quantitativeMonofilament | followsManual
  | associatedTestsCharged | hornerOrAdie | bloodTestsOrCollectionCharged
  | pressureFlow | detrusorWithRectal | simultaneousFullSleep
  deriving DecidableEq

structure Facts where
  item : Tariff
  age : AgeGroup
  evidence : List Evidence
  registration : Option Registration
  sites : List Site
  muscles : List Nat
  nerves : List NerveKey
  priorSeries : Nat
  yearsDedicated : Nat
  priorDiagnosis : Nat
  priorEffect : Nat
  /-- D242内圧流量検査で追加実施した別項。 -/
  additional : List Tariff

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
private def valid (f : Facts) :=
  f.registration.any fun x => x.conforms && x.filed && x.validOnServiceDate

def units (f : Facts) :=
  if f.has .needle then f.muscles.eraseDups.length else (f.sites.map Site.unit).eraseDups.length

def nerveCount (f : Facts) := f.nerves.eraseDups.length

structure Amount where
  base : Nat
  extra : Nat
  adjusted : Nat
  related : Nat
  totalTenths : Nat
  deriving DecidableEq

structure Check where
  id : String
  source : SourceRef
  test : Facts → Bool

def Check.rule (c : Check) : Rule Facts Amount :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

private def n (code k page : String) (test : Facts → Bool) : Check :=
  ⟨"notice/" ++ code ++ "/paragraph/" ++ k, notice ("PDF" ++ page ++ "頁 " ++ code ++ "(" ++ k ++ ")"),
    fun f => f.item.rate.division != code || test f⟩

def checks : List Check := [
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部通則12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部通則14",
    fun f => !f.has .multipleMethods || f.has .mainMethod⟩,
  n "D239" "1" "424" fun f => f.item != .muscle || units f > 0,
  n "D239" "2" "424" fun f => f.item != .induced || (nerveCount f > 0 &&
    (!f.has .phrenicIndication || (f.has .beforeImplant && !f.has .priorBeforeImplant))),
  n "D239" "3" "424" fun f => f.item != .magnetic ||
    (f.has .motorDisorderDiagnosis && f.has .singleOrPairedPulse && f.priorSeries == 0),
  n "D239" "4" "424" fun f => f.item != .singleFiber || (f.has .myastheniaDiagnosis &&
    f.has .trainedExperiencedDoctor && f.has .motorUnitEvaluation && f.has .certificateAttached &&
    f.has .dateFacilityDiagnosis && f.has .detailedNecessity && f.priorSeries == 0),
  ⟨"primary/D239/note/3", primary "PDF201頁 D239注3", fun f => f.item != .singleFiber || valid f⟩,
  ⟨"primary/D239-3/note/unnumbered/1", primary "PDF201頁 D239-3注",
    fun f => f.item != .neurological || valid f⟩,
  ⟨"notice/D237/paragraph/3+notice/D237/paragraph/4+notice/D237/paragraph/5", notice "PDF421–423頁 D237(3)エ(4)ウ(5)ウ", fun f => f.item.rate.division != "D239" ||
    !f.has .simultaneousFullSleep⟩,
  n "D239-2" "unnumbered" "424" fun f =>
    f.has .peripheralSeverityAndEffect && f.has .stimulatedThreshold && f.priorSeries == 0,
  n "D239-3" "1" "424" fun f => f.has .comprehensiveExamAndDiagnosis && f.priorSeries == 0 &&
    (if f.has .child then f.has .chart19Child else f.has .chart19),
  n "D239-3" "2" "424" fun f => f.has .dedicatedNeurologist && f.yearsDedicated >= 10 &&
    f.has .doctorFiledAndCurrent && f.has .explainedPatientAndFamily,
  n "D239-3" "3" "424" fun f => !f.has .relatedSeriesCharged,
  n "D239-4" "1" "424" fun f => f.has .sweatIndication && f.has .iodineOrCapsule &&
    f.has .wholeBodyMapped && (if f.has .effectAssessment then f.priorEffect == 0 else f.priorDiagnosis == 0),
  n "D239-4" "2" "424" fun f => f.has .directDoctor || (f.has .monitoredByStaff &&
    f.has .sameBuilding && f.has .constantContact && f.has .immediateResponse),
  n "D239-5" "unnumbered" "425" fun f => f.has .nerveInjuryRepairOrEntrapment && f.has .trained &&
    f.has .quantitativeMonofilament && f.has .followsManual,
  n "D240" "1" "425" fun f => f.item != .tensilon || !f.has .associatedTestsCharged,
  n "D240" "2" "425" fun f => f.item != .pupil || (f.has .hornerOrAdie && f.priorSeries == 0),
  n "D240" "3" "425" fun f => f.item != .ischemia || !f.has .bloodTestsOrCollectionCharged,
  n "D242" "unnumbered" "425" fun f =>
    (f.additional.isEmpty || (f.has .pressureFlow &&
      f.additional.all (fun t => t.rate.division == "D242") && (f.item :: f.additional).Nodup)) &&
    (!f.has .detrusorWithRectal || (f.item :: f.additional).contains .bladder)]

def eligibilityRules := checks.map Check.rule

def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  let page := if r.division == "D242" then "202" else "201"
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path),
    fun f a => f.item = t → a.base = r.points * (if t == .muscle then units f else 1)⟩

def extra (f : Facts) :=
  if f.item == .induced then min 1050 ((nerveCount f - 1) * extraNerve) else 0

def adjusted (f : Facts) (x : Nat) :=
  if f.item == .magnetic && !valid f then x * 8 / 10 else x

def related (f : Facts) :=
  if f.item.rate.division == "D242" then
    (f.additional.map (·.rate.points)).sum +
      (if f.has .detrusorWithRectal then
        UltrasoundMonitoring.Outpatient.Tariff.anorectalOne.rate.points else 0)
  else 0

def total (f : Facts) (x : Nat) :=
  let code := match f.item with
    | .tensilon | .pupil | .ischemia => 240
    | .bladder | .urethra | .flow | .sphincter => 242
    | _ => 239
  x * (10 + additionRate f.age code .ordinary)

def extraRule : Rule Facts Amount :=
  ⟨"primary/D239/note/1", primary "PDF201頁 D239注1", fun f a => a.extra = extra f⟩

def reductionRule : Rule Facts Amount :=
  ⟨"primary/D239/note/2", primary "PDF201頁 D239注2",
    fun f a => a.adjusted = adjusted f (a.base + a.extra)⟩

def relatedRule : Rule Facts Amount :=
  ⟨"notice/D242/paragraph/unnumbered", notice "PDF425頁 D242", fun f a => a.related = related f⟩

def youngRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1",
    fun f a => f.age = .newborn ∨ f.age = .underThreeNonNewborn →
      a.totalTenths = total f (a.adjusted + a.related)⟩

def olderRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/2", primary "PDF193–194頁 第3節通則2",
    fun f a => ¬(f.age = .newborn ∨ f.age = .underThreeNonNewborn) →
      a.totalTenths = total f (a.adjusted + a.related)⟩

def rules (t : Tariff) := baseRule t :: extraRule :: reductionRule :: relatedRule :: youngRule ::
  olderRule :: eligibilityRules

def amount (f : Facts) : Amount :=
  let b := f.item.rate.points * (if f.item == .muscle then units f else 1)
  let x := adjusted f (b + extra f)
  ⟨b, extra f, x, related f, total f (x + related f)⟩

def evaluate (f : Facts) := if checks.all (·.test f) then some (amount f) else none
theorem iff_evaluate (f : Facts) (a : Amount) :
    Satisfies (rules f.item) f a ↔ evaluate f = some a := by
  have h : Satisfies (checks.map Check.rule) f a ↔ checks.all (·.test f) = true := by
    rw [List.all_eq_true]
    constructor
    · intro ha c hc
      exact ha c.rule (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro ha r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact ha c hc
  rw [rules, eligibilityRules, satisfies_cons, satisfies_cons, satisfies_cons, satisfies_cons, satisfies_cons, satisfies_cons, h]
  cases a
  simp only [baseRule, extraRule, reductionRule, relatedRule, youngRule, olderRule, evaluate, amount]
  by_cases hc : checks.all (·.test f) = true <;> simp [hc] <;> grind

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f := by
  exact ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if [Tariff.magnetic, .singleFiber, .neurological].contains f.item && f.registration.isNone then none
  else some (evaluate f)

/-- 保留・候補不成立を除いた入口からも、存在と一意性を得る。 -/
theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

end Sanri.MedicalFee.Nerve
