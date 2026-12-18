import Sanri.PhysiologicalRemarks
import Sanri.EegTariff

namespace Sanri.MedicalFee.Eeg
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)
open PhysiologicalExaminations (AgeGroup additionRate)

/-- 選択した項について確認済みの事実の集合。必要な事実に未確認があれば Facts 全体を保留。 -/
inductive Evidence where
  | derivedOnly | multipleMethods | mainMethod
  | sleepActivation | drugActivation | cardiacOrBrainSurgery | recordedElsewhere
  | refractory | subduralOrDeep | seizureTyping | localization | perioperative
  | recordedWithEvoked | stimulatedRecording | analyzed | concurrentEegCharged | mainWithinThree | bothThreeFour
  | mainAcrossThreeFour | approvedHemoglobinDevice | languageLesionNeedsDominance
  | refractoryFocus | surgeryDateOrPlan | cancelled | reasonRecorded
  | depressiveSymptoms | inHouseDesignatedDoctor | organicExcludedByInHouseSpecialist
  | treatedDepressionNeedsDifferential | priorOptical | changedNeedsRepeat
  | yearElapsed | previousDateRecorded | specifiedEmergencyCenter | rotatingOrPartner
  | designatedDoctorCooperates | registeredPublicDuty
  | epilepsyDiagnosis | epilepsyTreatmentPlan | abnormalActivityAnalyzed | guideline
  | specifiedDifferential | resultSummaryRecorded
  | travelChargedToInsurance | travelBeyondCost | homeVisitFee | chartSummary
  | strongSuspicionAny | strongSuspicionAll | apneaDiagnosis | effect | cpapManagement
  | dentalRequestAfterReferral | withinSixMonths | overnightSensors | pulseModule
  | charged214 | charged223Or223_2 | seriesAlreadyCharged
  | firstMonth | breathingSuspected | sleepSignals | airflow | chestAndAbdomen | continuousOxygen
  | inFacility | visitedAndFittedByProfessional | interrupted | concurrentExcludedCharge
  | belowStandardSpeed | safetyNeeded | qualifyingComorbidity | specifiedSleepDisorder | physicianOtherNeed
  | safetyBasisRecorded | dedicatedProfessional | safetyRecordAttached | safetyClaimDetails
  | comorbidityDetails | provenApnea | frequentSleepSeizures | severeRhythmWithDepressionOrNarcolepsy
  | suspectedNarcolepsyOrIdiopathic | diagnosticAid | hypersomnolenceSeverityOrEffect
  | roughlyTwoHours | combinedLatencySleep | mainCombined
  deriving DecidableEq

structure Facts where
  item : Tariff
  evidence : List Evidence
  years : Nat
  age : AgeGroup
  registration : Option Registration
  /-- D236-2注2専用。注1と別の基準。 -/
  fullRate : Option Registration
  leads : Nat
  alreadyToday : Bool
  /-- 患者別。ビデオは選択目的別、術前は手術別、脳磁図は項別。 -/
  prior : Nat
  auditoryKinds : Nat
  channels : Nat
  annualAdmissions : Nat
  referredAdmissions : Nat
  annualOutpatients : Nat
  annualCooperation : Nat
  annualPublicDuties : Nat
  priorMonthClaims : Nat
  /-- D237項3イ〜ハを通じた当月実施の主たる順（1起算）。 -/
  rank : Nat
  continuousSleepMinutes : Nat
  electrodes : Nat
  trials : Nat
  periodRecord : Option PhysiologicalExaminations.PeriodRecord

def Facts.has (f : Facts) (e : Evidence) := f.evidence.contains e
private def valid (r : Option Registration) :=
  r.any fun x => x.conforms && x.filed && x.validOnServiceDate

private def requiresRegistration (t : Tariff) :=
  [Tariff.intracranial, .video1, .emergency, .depression, .spontaneous, .otherMagnetic,
    .managed].contains t

private def emergency (f : Facts) :=
  f.has .specifiedEmergencyCenter ||
  (f.has .rotatingOrPartner && ((f.annualAdmissions >= 4 && f.referredAdmissions >= 1 &&
    f.referredAdmissions <= f.annualAdmissions) || f.annualOutpatients >= 10)) ||
  (f.has .designatedDoctorCooperates && (f.annualCooperation >= 6 ||
    (f.has .registeredPublicDuty && f.annualPublicDuties >= 1)))

private def surgery (f : Facts) :=
  f.has .surgeryDateOrPlan && (!f.has .cancelled || f.has .reasonRecorded)

private def diagnostic (f : Facts) :=
  (f.has .strongSuspicionAny || f.has .strongSuspicionAll) && f.has .apneaDiagnosis

private def simpleSleep (f : Facts) :=
  (diagnostic f || (f.has .effect && (f.has .cpapManagement || f.has .dentalRequestAfterReferral)
    && !f.has .withinSixMonths)) && !f.has .charged223Or223_2 &&
    !f.has .seriesAlreadyCharged && f.has .chartSummary

private def monthlyLimit (f : Facts) : Nat :=
  if f.has .effect && f.has .cpapManagement && f.has .firstMonth then 2 else 1

private def fullSleep (f : Facts) (allSignals : Bool) :=
  f.continuousSleepMinutes >= 480 && f.has .sleepSignals &&
  (!(allSignals || f.has .breathingSuspected || f.has .provenApnea || f.has .qualifyingComorbidity) ||
    (f.has .airflow && f.has .chestAndAbdomen && f.has .continuousOxygen)) &&
  !f.has .interrupted && !f.has .concurrentExcludedCharge && !f.has .charged214 &&
  !f.has .charged223Or223_2 && f.priorMonthClaims < monthlyLimit f

private def trials (f : Facts) :=
  f.trials >= 4 && f.has .roughlyTwoHours && f.priorMonthClaims == 0

structure Amount where
  base : Nat
  activation : Nat
  adjusted : Nat
  total : Nat
  deriving DecidableEq

structure Check where
  id : String
  source : SourceRef
  test : Facts → Bool

def Check.rule (c : Check) : Rule Facts Amount :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

private def p (path page : String) (test : Facts → Bool) : Check :=
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path), test⟩

private def n (code k page : String) (test : Facts → Bool) : Check :=
  ⟨"notice/" ++ code ++ "/paragraph/" ++ k, notice ("PDF" ++ page ++ "頁 " ++ code ++ "(" ++ k ++ ")"),
    fun f => f.item.rate.division != code || test f⟩

private def needsRecord (f : Facts) :=
  (f.item == .portable || f.item == .pressure) && f.has .effect

def checks : List Check := [
  ⟨"notice/ch2-part3/general/15", notice "PDF327頁 第3部通則15",
    fun f => !needsRecord f || f.periodRecord.any (·.correct)⟩,
  ⟨"notice/ch2-part3/general/12", notice "PDF327頁 第3部通則12", fun f => !f.has .derivedOnly⟩,
  ⟨"notice/ch2-part3/general/14", notice "PDF327頁 第3部通則14",
    fun f => !f.has .multipleMethods || f.has .mainMethod⟩,
  p "D235/note/2" "200" fun f => f.item.rate.exam != .eeg ||
    ((f.item == .outside) == f.has .recordedElsewhere),
  n "D235" "1" "418" fun f => f.item == .outside || f.leads >= 8,
  n "D235" "2" "418" fun f => f.item == .outside || (f.leads > 0 && (shortRecording f.leads).isNone),
  n "D235" "3" "418" fun f => !f.has .cardiacOrBrainSurgery || f.leads >= 8,
  p "D235-2/note/unnumbered/1" "200" fun f => f.item != .intracranial || valid f.registration,
  n "D235-2" "unnumbered" "418" fun f => f.has .refractory && f.has .subduralOrDeep &&
    !f.alreadyToday && f.prior < 14,
  p "D235-3/note/unnumbered/1" "200" fun f => f.item != .video1 || valid f.registration,
  n "D235-3" "unnumbered" "418" fun f => f.has .refractory && !f.alreadyToday && f.prior < 5 &&
    (f.has .seizureTyping || (f.has .localization && f.has .subduralOrDeep) || f.has .perioperative),
  p "D236/item/3/note" "200" fun f => f.item != .auditory ||
    (f.auditoryKinds >= 1 && f.auditoryKinds <= 4 && (f.auditoryKinds == 1 || f.has .mainWithinThree)),
  ⟨"notice/D236/paragraph/1", notice "PDF418頁 D236(1) 同時記録",
    fun f => f.item != .eeg || !f.has .recordedWithEvoked⟩,
  n "D236" "1" "418" fun f => f.has .stimulatedRecording && f.has .analyzed && !f.has .concurrentEegCharged,
  n "D236" "2" "418" fun f => !(f.item == .auditory || f.item == .steady) ||
    !f.has .bothThreeFour || f.has .mainAcrossThreeFour,
  p "D236-2/note/1" "200" fun f => !(f.item == .emergency || f.item == .depression) || valid f.registration,
  n "D236-2" "1" "418" fun f => f.item != .preop || (f.has .approvedHemoglobinDevice &&
    (f.has .languageLesionNeedsDominance || f.has .refractoryFocus) && f.prior == 0 && surgery f),
  n "D236-2" "2" "418–419" fun f => f.item == .preop || (f.has .depressiveSymptoms &&
    f.has .inHouseDesignatedDoctor && f.has .organicExcludedByInHouseSpecialist &&
    f.has .treatedDepressionNeedsDifferential && f.has .approvedHemoglobinDevice && f.channels >= 10 &&
    f.has .reasonRecorded && (!f.has .priorOptical ||
      (f.has .changedNeedsRepeat && f.has .yearElapsed && f.has .previousDateRecorded))),
  n "D236-2" "3" "419–420" fun f => f.item == .preop || ((f.item == .emergency) == emergency f),
  p "D236-3/note/1" "200" fun f => f.item != .spontaneous ||
    (valid f.registration && f.has .epilepsyDiagnosis),
  p "D236-3/note/2" "200" fun f => f.item != .otherMagnetic || valid f.registration,
  n "D236-3" "1" "420" fun f => f.item != .spontaneous || (f.has .epilepsyTreatmentPlan &&
    f.has .abnormalActivityAnalyzed && f.prior == 0 && surgery f && f.has .guideline),
  n "D236-3" "2" "420" fun f => f.item != .otherMagnetic || (f.has .specifiedDifferential &&
    f.prior == 0 && f.has .reasonRecorded && f.has .resultSummaryRecorded),
  p "D237/note/1" "201" fun f => f.item != .managed || valid f.registration,
  p "D237/note/2" "201" fun f => f.item.rate.exam != .sleep || !f.has .travelChargedToInsurance,
  n "D237" "1" "420" fun f => f.item != .portable ||
    (simpleSleep f && f.has .overnightSensors && !f.has .charged214),
  n "D237" "2" "420–421" fun f => f.item != .pressure ||
    (simpleSleep f && f.has .pulseModule && f.has .analyzed),
  n "D237" "3" "421–422" fun f => f.item != .managed ||
    (f.has .safetyNeeded && (f.has .qualifyingComorbidity || f.has .specifiedSleepDisorder ||
      f.years < 13 || f.has .physicianOtherNeed) && f.has .safetyBasisRecorded &&
      fullSleep f false && f.has .inFacility && f.electrodes >= 8 && f.has .dedicatedProfessional &&
      f.has .chartSummary && f.has .safetyRecordAttached && f.has .safetyClaimDetails &&
      (!f.has .qualifyingComorbidity || f.has .comorbidityDetails)),
  n "D237" "4" "422" fun f => f.item != .attended || (f.has .chartSummary &&
    ((f.has .inFacility && fullSleep f false && ((f.has .provenApnea && f.has .apneaDiagnosis) ||
      f.has .frequentSleepSeizures || f.has .severeRhythmWithDepressionOrNarcolepsy)) ||
    (f.has .visitedAndFittedByProfessional && fullSleep f true && f.has .strongSuspicionAll &&
      f.has .apneaDiagnosis && !f.has .travelBeyondCost && !f.has .homeVisitFee))),
  n "D237" "5" "422–423" fun f => f.item != .otherSleep ||
    (f.has .strongSuspicionAll && f.has .apneaDiagnosis && fullSleep f true),
  n "D237" "6" "423" fun f => f.item.rate.number != 3 ||
    (f.priorMonthClaims < monthlyLimit f && f.rank >= 1 && f.rank <= monthlyLimit f),
  n "D237-2" "1" "423" fun f => f.has .suspectedNarcolepsyOrIdiopathic && f.has .diagnosticAid && trials f,
  n "D237-2" "2" "423" fun f => f.has .guideline,
  ⟨"notice/D237-2/paragraph/3", notice "PDF423頁 D237-2(3)", fun f =>
    !(f.item == .latency || f.item.rate.exam == .sleep) ||
    !f.has .combinedLatencySleep || f.has .mainCombined⟩,
  n "D237-3" "1" "423" fun f => f.has .hypersomnolenceSeverityOrEffect && trials f,
  n "D237-3" "2" "423" fun f => f.has .guideline]


def baseRule (t : Tariff) : Rule Facts Amount :=
  let r := t.rate
  let path := r.division ++ (if t == .outside then "/note/2" else
    if r.number == 0 then "/heading" else "/item/" ++ toString r.number)
  let page := if r.division > "D237" then "201" else "200"
  ⟨"primary/" ++ path, primary ("PDF" ++ page ++ "頁 " ++ path),
    fun f a => f.item = t → a.base = r.points⟩

private def activation (f : Facts) :=
  if f.item == .eeg && (f.has .sleepActivation || f.has .drugActivation) then activationPoints else 0

private def adjusted (f : Facts) (x : Nat) :=
  if f.item.rate.exam == .optical && !valid f.fullRate then x * 8 / 10 else x

private def total (f : Facts) (x : Nat) :=
  let component := if f.item == .outside then PhysiologicalExaminations.Component.electroencephalogramNote2
    else .ordinary
  let code := match f.item.rate.exam with
    | .eeg | .video | .intracranial => 235
    | .evoked | .optical | .magnetic => 236
    | _ => 237
  x + x * additionRate f.age code component / 10

def activationRule : Rule Facts Amount :=
  ⟨"primary/D235/note/1", primary "PDF200頁 D235注1", fun f a => a.activation = activation f⟩

def reductionRule : Rule Facts Amount :=
  ⟨"primary/D236-2/note/2", primary "PDF200頁 D236-2注2",
    fun f a => a.adjusted = adjusted f (a.base + a.activation)⟩

def youngRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1",
    fun f a => f.years < 3 → a.total = total f a.adjusted⟩

def olderRule : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3/general/2", primary "PDF193–194頁 第3節通則2",
    fun f a => 3 ≤ f.years → a.total = total f a.adjusted⟩

def eligibilityRules := checks.map Check.rule

def rules (t : Tariff) := baseRule t :: activationRule :: reductionRule :: youngRule :: olderRule ::
  eligibilityRules

def amount (f : Facts) : Amount :=
  let x := adjusted f (f.item.rate.points + activation f)
  ⟨f.item.rate.points, activation f, x, total f x⟩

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
  rw [rules, eligibilityRules, satisfies_cons, satisfies_cons, satisfies_cons, satisfies_cons, satisfies_cons, h]
  cases a
  simp only [baseRule, activationRule, reductionRule, youngRule, olderRule, evaluate, amount]
  split <;> grind

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt (rules f.item) f := by
  exact ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if (needsRecord f && f.periodRecord.isNone) ||
      (f.item.rate.exam == .sleep && f.item.rate.number == 3 && f.has .belowStandardSpeed) ||
      (requiresRegistration f.item && f.registration.isNone) ||
      (f.item.rate.exam == .optical && f.fullRate.isNone) ||
      PhysiologicalExaminations.ageGroup f.years (f.age == .newborn) != some f.age then none
  else some (evaluate f)

/-- 同日一実施。旧入力の任意の金額を引き継がない。 -/
def attach (f : Facts) (a : Amount) (j : EegJudgment.Facts) :=
  { j with exams := [(f.item.rate.exam, a.total)] }

def withJudgment (input : Option Facts) (j : EegJudgment.Facts) :
    Option (Option EegJudgment.Amount) := do
  let f ← input
  let result ← resolve input
  let some a := result | return none
  if j.choice == .remoteFirst && f.item != .eeg then return none
  EegJudgment.resolve (some (attach f a j))

theorem connected {f : Facts} {a : Amount} {j : EegJudgment.Facts} {b : EegJudgment.Amount}
    (ha : evaluate f = some a) (hb : EegJudgment.evaluate (attach f a j) = some b) :
    DeterminesAt (rules f.item) f ∧ DeterminesAt EegJudgment.rules (attach f a j) ∧
      b.total = a.total + b.judgment := by
  have h := (EegJudgment.iff_evaluate _ _).mpr hb
  refine ⟨determines ha, EegJudgment.determines hb, ?_⟩
  have g := h EegJudgment.general (by simp [EegJudgment.rules])
  exact g.2.trans (by simp [attach, EegJudgment.sum])

/-- 保留・候補不成立を除いた入口からも、存在と一意性を得る。 -/
theorem determinesResolved {f : Facts} {a : Amount} (h : resolve (some f) = some (some a)) :
    DeterminesAt (rules f.item) f := by
  apply determines (a := a)
  simp [resolve] at h
  grind

/-- 同一患者・同日で重複と併算定の選択を確認した各候補。個々の成立は証明を要求する。 -/
structure Confirmed where
  facts : Facts
  fee : Amount
  checked : resolve (some facts) = some (some fee)

def attachAll (xs : List Confirmed) (j : EegJudgment.Facts) :=
  { j with exams := xs.map fun (x : Confirmed) => (x.facts.item.rate.exam, x.fee.total) }

def combinedDay (xs : List Confirmed) (j : EegJudgment.Facts) :=
  if j.choice == .remoteFirst && xs.map (·.facts.item) != [.eeg] then some none
  else EegJudgment.resolve (some (attachAll xs j))

theorem connectedDay (xs : List Confirmed) (j : EegJudgment.Facts) {b : EegJudgment.Amount}
    (hb : combinedDay xs j = some (some b)) :
    xs ≠ [] ∧ (∀ x ∈ xs, DeterminesAt (rules x.facts.item) x.facts) ∧
    DeterminesAt EegJudgment.rules (attachAll xs j) ∧
    b.total = (xs.map (·.fee.total)).sum + b.judgment := by
  have h : EegJudgment.evaluate (attachAll xs j) = some b := by
    simp [combinedDay, EegJudgment.resolve] at hb
    grind
  have g := (EegJudgment.iff_evaluate _ _).mpr h EegJudgment.general (by simp [EegJudgment.rules])
  refine ⟨?_, fun x _ => determinesResolved x.checked, EegJudgment.determines h, ?_⟩
  · intro hx
    exact g.1 (by simp [attachAll, hx])
  · exact g.2.trans (by simp [EegJudgment.sum, attachAll, Function.comp_def])

end Sanri.MedicalFee.Eeg
