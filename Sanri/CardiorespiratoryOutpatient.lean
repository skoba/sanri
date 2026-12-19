import Sanri.CardiorespiratoryTariff

namespace Sanri.MedicalFee.Cardiorespiratory.Outpatient
open Sanri.Logic PhysiologicalExaminations

/-! 2026-10-22、外来。入力は一患者・一施設の一実施（負荷前後は各一実施）。
未確認の事実があるときは Facts 自体を none にする。履歴は同患者の当該暦月・暦年。
別請求の有無はこの実施に付随する費用だけを指す。 -/

/-- 第3節全体については検査の所属と除外構成項目の同定を済ませた率を検証する。
D325 は通則1の除外だが通則2の列挙区分。 -/
structure AgeInput where
  group : AgeGroup
  division : Nat
  component : Component

def underThreeRule : Rule AgeInput Nat :=
  ⟨"primary/ch2-part3-section3/general/1", primary "PDF193頁 第3節通則1 イ〜レ",
    fun x r => x.group = .newborn ∨ x.group = .underThreeNonNewborn →
      r = if underThreeExclusion x.component then 0 else if x.group = .newborn then 10 else 7⟩

def preschoolRule : Rule AgeInput Nat :=
  ⟨"primary/ch2-part3-section3/general/2", primary "PDF193–194頁 第3節通則2 イ〜ヲ",
    fun x r => x.group = .threeToUnderSix ∨ x.group = .sixOrOlder →
      r = if x.group = .threeToUnderSix && preschoolCode x.division &&
        !commonExclusion x.component then 4 else 0⟩

theorem age_iff (x : AgeInput) (r : Nat) :
    Satisfies [underThreeRule, preschoolRule] x r ↔
      r = additionRate x.group x.division x.component := by
  cases x with
  | mk g d k => cases g <;>
      simp [satisfies_cons, satisfies_nil, underThreeRule, preschoolRule, additionRate]

theorem age_determines (x : AgeInput) : DeterminesAt [underThreeRule, preschoolRule] x := by
  exact ⟨⟨_, (age_iff x _).mpr rfl⟩, fun p q hp hq =>
    ((age_iff x p).mp hp).trans ((age_iff x q).mp hq).symm⟩

structure Facility where
  attributes : Option Bool
  conforms : Option Bool
  filed : Option Bool
  validOnServiceDate : Option Bool
  deriving Inhabited

def Facility.check (f : Facility) (filing : Bool) : Option Bool := do
  let a ← f.attributes
  let b ← f.conforms
  let d ← f.validOnServiceDate
  let n ← if filing then f.filed else some true
  return a && b && d && n

inductive Extra where
  | spirometer | calculated | lungComponent | forcedCurve | separateLungBundle | compliancePart
  | catheterBundle | angiography | suture | reserveMaterial | injectionOrBlood | flapDrugOrInjection
  | indicator | vascularUltrasound | insertionImages | otherEcg | analysis | monitoring
  | waveform | rehabMinutes
  deriving DecidableEq

inductive Operator where
  | physician | nurse | technician | therapist | other
  deriving Inhabited, DecidableEq

structure Walk where
  oxygenTherapy : Bool
  meetsC103 : Bool
  mayQualifyAndConsidering : Bool
  operator : Operator
  supervised : Bool
  sameBuilding : Bool
  reachable : Bool
  emergencyReady : Bool
  minutes : Nat
  shuttleCourse : Bool
  saturationMonitored : Bool
  physicianEvaluationAndPlan : Bool
  chartEvaluation : Bool
  chartMeasurements : Bool
  pastDatesInRemarks : Bool
  oxygenPlanInRemarks : Bool
  timedThisYear : Nat
  shuttleThisYear : Nat
  deriving Inhabited

structure Coronary where
  combinedSides : Bool
  otherSideNotes : List Nat
  analyzerGuideline : Bool
  e200_2 : Bool
  myocardialBiopsy : Bool
  d417Linked : Bool
  acute : Bool
  chronic : Bool
  vesselCount : Nat
  diabetes : Bool
  kidneyDisease : Bool
  highCholesterol : Bool
  tvcNirsGuideline : Bool
  guidelineFollowed : Bool
  ischemicSymptoms : Bool
  ischemiaConfirmed : Bool
  noOvertStenosis : Bool
  afterSpasmTest : Bool
  microvascularDiagnosticAssessment : Bool
  deriving Inhabited

inductive WaveKind where
  | pulse | cardiac | polygraph
  deriving Inhabited, DecidableEq

inductive Pulse where
  | heartLiver | artery | vein | volume | finger | apex
  deriving DecidableEq

/-- 同一患者のD230同日実施と、併施時の主検査。未確認は外側のnone。 -/
inductive PulmonaryChoice where
  | differentDayOrAbsent | rightPrincipal | pressurePrincipal
  deriving DecidableEq

structure Evidence where
  pulmonaryChoice : Option PulmonaryChoice
  extras : List Extra
  facility : Facility
  walk : Walk
  coronary : Coronary
  /-- 同一検査群の実施回数。準用は準用先へ帰属させる。 -/
  earlierOutpatient : List Item
  earlierInpatient : List Item
  judgmentInpatient : Bool
  judgmentOutpatient : Bool
  gasYen : Nat
  basalNitrogenOxygenYen : Nat
  load : Bool
  asthmaChallenge : Bool
  priorSamePhase : Nat
  volumesAndWashoutSimultaneous : Bool
  curveDrawnRecorded : Bool
  bodyPlethysmograph : Bool
  specificProvision : Bool
  sameDayTimed : Bool
  sameDayShuttle : Bool
  partOfExercise : Bool
  partOfAsthma : Bool
  partOfStress : Bool
  partOfAlternans : Bool
  partOfLatePotential : Bool
  electromagneticBloodFlow : Bool
  priorPerFlap : Nat
  eligiblePostoperativeCirculation : Bool
  priorPostoperative : Nat
  sites : Nat
  priorInSeries : Nat
  priorEndothelialMonth : Nat
  leads : Nat
  unipolarLimbsAndChest : Bool
  otherInstitutionTracing : Bool
  diagnosisOnly : Bool
  visitedForDisease : Bool
  eventMemoryRecorded : Bool
  lethalArrhythmiaRisk : Bool
  exerciseOrDrug : Bool
  portableLongRecording : Bool
  recordMinutes : List Nat
  unavoidableInterruption : Bool
  unexplainedRecurrentSyncopeSuspectedArrhythmia : Bool
  qualifyingCryptogenicStroke : Bool
  causeInvestigation : Bool
  implantedContinuous : Bool
  cardiopulmonaryForRespiratoryDisease : Bool
  ventilationBeforeAfter : Bool
  simultaneousAnalysis : Bool
  abnormalOnlyRecordingCapable : Bool
  recorderCapacityDays : Nat
  includesBeforeSwitch : Bool
  amylNitrite : Bool
  d500Linked : Bool
  waveKind : WaveKind
  pulses : List Pulse
  curveRecorded : Bool
  cardiacSimultaneousSignals : Nat
  circulationAnalyzed : Bool
  priorLoadsBilled : Nat
  /-- D214負荷前後で単価が異なるとき、上限の基準点と既算定所定点数を外部で確定。 -/
  loadLimitBase : Option Nat
  priorLoadPoints : Nat
  pulseVelocity : Bool
  arteriosclerosisObliterans : Bool
  deriving Inhabited

structure Facts where
  c : Context
  e : Evidence

def sameTest (i j : Item) : Bool :=
  i == j || (code i == code j && (code i == 208 || code i == 209) &&
    i != .externalEcgDiagnosis && i != .externalStressEcgDiagnosis &&
    j != .externalEcgDiagnosis && j != .externalStressEcgDiagnosis)

def prior (f : Facts) : Nat :=
  ((f.e.earlierOutpatient ++ f.e.earlierInpatient).filter (sameTest f.c.item)).length

def facilityOK (f : Facts) : Option Bool :=
  if isWalking f.c.item || (isCardiacCatheter f.c.item && f.c.catheter.angioscopy) then
    f.e.facility.check true
  else if f.c.item == .implantedEcg then f.e.facility.check false else some true

/-- 証拠から旧計算に渡す入力を作る。判定の根拠がない既定値は使用しない。 -/
def prepare (f : Facts) (facility : Bool) : Context :=
  let c := f.c
  let e := f.e
  { c with
    priorExecutionsThisMonth := prior f
    repeatExceptionApplies := c.item == .externalEcgDiagnosis || c.item == .externalStressEcgDiagnosis
    respiratoryJudgmentClaimedThisMonth := e.judgmentInpatient || e.judgmentOutpatient
    sameDayWalking := e.sameDayTimed || e.sameDayShuttle
    durationMinutes := if c.item == .holter || c.item == .implantedEcg then
      e.recordMinutes.sum else c.durationMinutes
    facilityStandardMet := facility
    facilityStandardNotified := facility
    catheter := { c.catheter with angioscopyStandardNotified := facility }
    gasPurchaseYen := if c.item == .basalMetabolism then e.gasYen - e.basalNitrogenOxygenYen
      else e.gasYen }

structure Check where
  id : String
  source : SourceRef
  test : Facts → Assessment → Bool

def Check.rule (q : Check) : Rule Facts Assessment :=
  ⟨q.id, q.source, fun f a => q.test f a = true⟩

private def body (id page : String) (test : Facts → Assessment → Bool) : Check :=
  ⟨"primary/" ++ id, primary ("PDF" ++ page ++ "頁 " ++ id), test⟩

private def paragraph (d n page : String) (test : Facts → Assessment → Bool) : Check :=
  let id := d ++ "/paragraph/" ++ n
  let parent := match n.splitOn "/" with
    | [k, _] => "notice/" ++ d ++ "/paragraph/" ++ k ++ "+"
    | _ => ""
  ⟨parent ++ "notice/" ++ id, notice ("PDF" ++ page ++ "頁 " ++ id), test⟩

private def para (d n page : String) (test : Facts → Bool) : Check :=
  paragraph d n page fun f _ => test f

private def general (n : String) (test : Facts → Assessment → Bool) : Check :=
  ⟨"notice/ch2-part3-section3/general/" ++ n, notice ("PDF404頁 第3節 " ++ n), test⟩

private def common (n : String) (test : Facts → Bool) : Check :=
  ⟨"notice/ch2-part3-section3-subsection1/general/" ++ n,
    notice ("PDF404頁 呼吸循環共通 " ++ n), fun f _ => test f⟩

private def absent (f : Facts) (x : Extra) : Bool := !f.e.extras.contains x
private def external (i : Item) : Bool :=
  i == .externalEcgDiagnosis || i == .externalStressEcgDiagnosis

private def ordinaryAge (i : Item) : Bool :=
  !external i && !isCardiacCatheter i && i != .respiratoryJudgment

private def ageAmount (f : Facts) (a : Assessment) (rate : Nat) : Bool :=
  a.ageAdditionHundredths == (a.baseHundredths + a.otherAdditionsHundredths) * rate / 10 ||
    isCardiacCatheter f.c.item

private def charged (a : Assessment) : Bool := a.included.isNone

/-- 共通(2)イb。D200〜203の方法・機器を変えても同じ項なら単価は変わらない。
個別条項で方法により項・枝が変わる場合は別入力。 -/
def methodRule : Rule (Tariff × Nat × Nat) Nat :=
  ⟨"notice/ch2-part3-section3-subsection1/general/2/2/b", notice "PDF404頁 共通(2)イb",
    fun x p => x.1.rate.division ≤ "D203" → p = x.1.rate.points⟩

def sectionChecks : List Check := [
  body "ch2-part3-section3/general/1" "193" fun f a =>
    f.c.completedYears >= 3 || ageAmount f a
      (if !ordinaryAge f.c.item then 0 else if f.c.newborn then 10 else 7),
  body "ch2-part3-section3/general/2" "193–194" fun f a =>
    f.c.completedYears < 3 || ageAmount f a
      (if f.c.completedYears < 6 && ordinaryAge f.c.item then 4 else 0),
  general "1" fun f a => f.c.item != .respiratoryJudgment ||
    (charged a == !(f.e.judgmentInpatient || f.e.judgmentOutpatient)),
  general "2" fun _ a => a.repeatRateTenths != 9 ||
    a.unroundedHundredths == (a.baseHundredths + a.otherAdditionsHundredths +
      a.ageAdditionHundredths) * 9 / 10 + a.gasHundredths + a.filmHundredths,
  general "3" fun f _ => f.c.priorExecutionsThisMonth == prior f,
  general "4" fun _ a => a.repeatRateTenths != 9 || a.ageAdditionHundredths == 0 ||
    a.totalHundredths == ((a.baseHundredths + a.otherAdditionsHundredths +
      a.ageAdditionHundredths) * 9 + 500) / 1000 * 100 + a.gasHundredths + a.filmHundredths,
  body "ch2-part3-section3-subsection1/general/1" "194" fun f a =>
    !charged a || a.repeatRateTenths ==
      (if code f.c.item >= 206 && !external f.c.item && prior f > 0 then 9 else 10),
  body "ch2-part3-section3-subsection1/general/2" "194" fun f a =>
    !charged a || a.gasHundredths == 10 * f.c.gasPurchaseYen,
  common "1" fun f => f.c.priorExecutionsThisMonth == prior f,
  common "2/1/a" fun f => f.c.repeatExceptionApplies == external f.c.item,
  common "2/2/a" fun f => code f.c.item > 203 || absent f .calculated,
  common "2/2/c" fun f => code f.c.item > 203 || !f.e.load || f.e.priorSamePhase == 0,
  common "2/2/d" fun f => code f.c.item > 203 || f.c.gasPurchaseYen == f.e.gasYen,
  common "2/2/e" fun f => code f.c.item > 203 || !f.e.asthmaChallenge || f.e.load,
  common "3" fun f => absent f .spirometer ]

/-- D200〜204の別算定分とD205を合算する単位は、同一患者の当日分。 -/
structure RespiratoryDay where
  feesHundredths : List Nat
  alreadyThisMonth : Bool

def dayRule : Rule RespiratoryDay Nat :=
  ⟨"primary/ch2-part3-section3-subsection1/general/1", primary "PDF194頁 呼吸循環通則1",
    fun d p => p = d.feesHundredths.sum +
      (if d.alreadyThisMonth || d.feesHundredths.isEmpty then 0 else 14000)⟩

theorem day_determines (d : RespiratoryDay) : DeterminesAt [dayRule] d := by
  simp only [DeterminesAt, SatisfiableAt, UniqueAt, satisfies_cons, satisfies_nil,
    dayRule, and_true]
  exact ⟨⟨_, rfl⟩, fun _ _ a b => a.trans b.symm⟩

def respiratory : List Check := [
  para "D200" "1" "404" fun f => f.c.item != .lungVolumes || absent f .lungComponent,
  para "D200" "2" "404" fun f => f.c.item != .functionalResidualCapacity ||
    !f.e.volumesAndWashoutSimultaneous,
  para "D200" "3" "404–405" fun f => f.c.item != .flowVolumeCurve ||
    (f.e.curveDrawnRecorded && absent f .forcedCurve && absent f .calculated),
  para "D200" "4" "405" fun f => f.c.item != .separateLungFunction || absent f .separateLungBundle,
  para "D200" "5" "405" fun f => !f.e.bodyPlethysmograph || f.e.specificProvision ||
    f.c.item == .functionalResidualCapacity,
  para "D201" "unnumbered" "405" fun f => f.c.item != .compliance || absent f .compliancePart,
  para "D204" "unnumbered" "405" fun f => f.c.item != .basalMetabolism ||
    (f.e.basalNitrogenOxygenYen <= f.e.gasYen &&
      f.c.gasPurchaseYen + f.e.basalNitrogenOxygenYen == f.e.gasYen),
  body "D205/note/unnumbered/1" "194" fun f a => f.c.item != .respiratoryJudgment ||
    (charged a == !f.c.respiratoryJudgmentClaimedThisMonth) ]

private def cath (n : String) (test : CatheterContext → Coronary → Bool) : Check :=
  para "D206" n "405" fun f => !isCardiacCatheter f.c.item || test f.c.catheter f.e.coronary

private def selected (c : CatheterContext) (x : ExclusiveCatheterTest) : Bool :=
  let now := currentExclusiveTests c
  !c.principalAdditionClaimedThisMonth && now.contains x &&
    ((now ++ c.performedEarlierThisMonth).eraseDups.length < 2 || c.principal == some x)

private def parts (c : CatheterContext) : Nat → Nat
  | 2 => ((c.additions.eraseDups.filter (· != .intracardiacUltrasound)).map
      catheterAdditionPoints).sum
  | 3 => if selected c .intravascularUltrasound || selected c .opticalTomography ||
      selected c .nearInfraredSpectroscopy then 400 else 0
  | 4 => if selected c .flowReserve && c.flowReserve == .ordinary then 600 else 0
  | 5 => if selected c .flowReserve && c.flowReserve == .hemodynamicAnalyzer then 7200 else 0
  | 6 => if selected c .angioscopy then 400 else 0
  | 10 => if c.additions.contains .intracardiacUltrasound then 400 else 0
  | _ => 0

inductive AddOn where
  | technique | intravascular | reserve | analyzer | angioscopy | intracardiac

def AddOn.number : AddOn → Nat
  | .technique => 2
  | .intravascular => 3
  | .reserve => 4
  | .analyzer => 5
  | .angioscopy => 6
  | .intracardiac => 10

/-- 主検査と当月枠を固定した後の、各注単独の加算点数。 -/
def addOnRule (x : AddOn) : Rule CatheterContext Nat :=
  let path := "D206/note/" ++ toString x.number
  ⟨"primary/" ++ path, primary ("PDF194–195頁 " ++ path), fun c p => p = parts c x.number⟩

theorem addOn_determines (x : AddOn) (c : CatheterContext) : DeterminesAt [addOnRule x] c := by
  simp only [DeterminesAt, SatisfiableAt, UniqueAt, satisfies_cons, satisfies_nil,
    addOnRule, and_true]
  exact ⟨⟨_, rfl⟩, fun _ _ a b => a.trans b.symm⟩

private def breakdown (f : Facts) (a : Assessment) : Bool :=
  !isCardiacCatheter f.c.item || !charged a ||
    a.otherAdditionsHundredths == 100 * ([2,3,4,5,6,10].map (parts f.c.catheter)).sum

private def nirs (e : Coronary) : Bool :=
  e.vesselCount >= 2 && e.guidelineFollowed && (e.acute ||
    (e.chronic && [e.diabetes, e.kidneyDisease, e.highCholesterol].count true >= 2))

private def micro (e : Coronary) : Bool :=
  e.ischemicSymptoms && e.ischemiaConfirmed && e.noOvertStenosis &&
    e.afterSpasmTest && e.microvascularDiagnosticAssessment

def catheterChecks : List Check := [
  paragraph "D230" "3" "416" fun f a =>
    f.c.item != .rightHeartCatheter || !charged a ||
      f.e.pulmonaryChoice.any (· != .pressurePrincipal),
  body "D206/note/1" "194" fun f a => !isCardiacCatheter f.c.item ||
    a.ageAdditionHundredths == a.baseHundredths *
      (if f.c.newborn then 3 else if f.c.completedYears < 3 then 1 else 0),
  body "D206/note/6" "195" fun f _ =>
    (!isCardiacCatheter f.c.item || !f.c.catheter.angioscopy || facilityOK f == some true),
  body "D206/note/7" "195" fun f _ =>
    let c := f.c.catheter
    let month := (c.performedEarlierThisMonth ++ currentExclusiveTests c).eraseDups
    !isCardiacCatheter f.c.item || month.length < 2 || c.principal.any month.contains,
  ⟨"composition/D206", ⟨.manualInterpretation, "Sanri", "2026-10-22",
    "注2〜6・10の合算", .transcribed, none⟩, breakdown⟩,
  body "D206/note/8" "195" fun f a => !isCardiacCatheter f.c.item ||
    (absent f .catheterBundle && charged a == !f.c.seriesAlreadyCharged),
  body "D206/note/9" "195" fun f a => !isCardiacCatheter f.c.item || !charged a ||
    a.filmHundredths == 100 * f.c.catheter.filmPoints,
  para "D206" "1" "405" fun f => !isCardiacCatheter f.c.item || absent f .angiography,
  para "D206" "2" "405" fun f => !isCardiacCatheter f.c.item || absent f .suture,
  cath "3" fun c e => c.flowReserve != .hemodynamicAnalyzer || e.analyzerGuideline,
  cath "3" fun c e => c.flowReserve != .hemodynamicAnalyzer || !e.e200_2,
  para "D206" "4" "405" fun f => !isCardiacCatheter f.c.item ||
    f.c.catheter.flowReserve != .hemodynamicAnalyzer || absent f .reserveMaterial,
  para "D206" "5" "405" fun f =>
    let e := f.e.coronary
    !isCardiacCatheter f.c.item || !e.combinedSides || f.c.seriesAlreadyCharged ||
      ((!e.otherSideNotes.contains 1 || f.c.completedYears >= 3) &&
        [2,3,4,5].all fun n => !e.otherSideNotes.contains n || parts f.c.catheter n == 0),
  cath "6" fun c _ => !c.principalAdditionClaimedThisMonth ||
    [3,4,5,6].all fun n => parts c n == 0,
  cath "7" fun _ e => !e.myocardialBiopsy || e.d417Linked,
  cath "8" fun c e => !c.nearInfraredSpectroscopy || nirs e,
  cath "9" fun c e => !c.additions.contains .guidewireMicrocirculation || micro e,
  ⟨"clarification/r08-20260401-02-medical/question/107",
    ⟨.clarification, "令和8年疑義解釈その2", "2026-04-01", "PDF33頁 医科問107",
      .checkedAgainstSource, some "https://www.mhlw.go.jp/content/12400000/001689076.pdf"⟩,
    fun f _ => !isCardiacCatheter f.c.item || !f.c.catheter.nearInfraredSpectroscopy ||
      f.e.coronary.tvcNirsGuideline⟩ ]

def fluidChecks : List Check := [
  body "D207/item/3/note/1" "195" fun f a => f.c.item != .cardiacOutput ||
    ((!f.c.cardiacOutputCatheterInserted || absent f .insertionImages) &&
      a.otherAdditionsHundredths == (if charged a && f.c.cardiacOutputCatheterInserted &&
        f.c.catheterInsertionStartDay then 130000 else 0)),
  body "D207/item/3/note/2" "195" fun f a => f.c.item != .cardiacOutput ||
    charged a == !f.c.seriesAlreadyCharged,
  para "D207" "1" "405" fun f => code f.c.item != 207 || absent f .injectionOrBlood,
  para "D207" "2" "405–406" fun f => f.c.item != .flapBloodFlow ||
    (f.e.priorPerFlap < 2 && absent f .flapDrugOrInjection),
  para "D207" "3" "406" fun f => !f.e.electromagneticBloodFlow || f.c.item == .bloodFlow,
  para "D207" "4" "406" fun f => f.c.item != .indicatorSkinTemperature ||
    (f.e.eligiblePostoperativeCirculation && absent f .indicator),
  para "D207" "4" "406" fun f => f.c.item != .indicatorSkinTemperature ||
    f.e.priorPostoperative == 0,
  para "D207" "5" "406" fun f => f.c.item != .skinPerfusionPressure ||
    f.e.sites < 2 || f.e.priorInSeries < 2,
  para "D207" "6" "406" fun f => f.c.item != .endothelialFunction ||
    (f.e.priorEndothelialMonth == 0 && absent f .vascularUltrasound) ]

private def standard (e : Evidence) : Bool := e.leads >= 12 && e.unipolarLimbsAndChest
private def tracing (f : Facts) : Bool :=
  f.e.otherInstitutionTracing && f.e.diagnosisOnly && f.e.visitedForDisease

def ecgChecks : List Check := [
  body "D208/item/1" "195" fun f _ => f.c.item != .ecg12Lead || standard f.e,
  body "D208/item/5" "195" fun f _ => f.c.item != .ecg6Lead || (f.e.leads >= 6 && !standard f.e),
  body "D208/note/unnumbered/1" "195" fun f _ =>
    f.c.item != .externalEcgDiagnosis || f.e.otherInstitutionTracing,
  para "D208" "1" "406" fun f => f.c.item != .ecg12Lead || standard f.e,
  para "D208" "2" "406" fun f => f.c.item != .externalEcgDiagnosis || tracing f,
  para "D208" "3" "406" fun f => f.c.item != .externalEcgDiagnosis || f.c.repeatExceptionApplies,
  para "D208" "4" "406" fun f => f.c.item != .portableEventMemoryEcg ||
    (f.e.eventMemoryRecorded && f.e.priorInSeries == 0),
  para "D208" "5/a" "406" fun f => f.c.item != .latePotential || f.e.lethalArrhythmiaRisk,
  paragraph "D208" "5/i" "406" fun f a => (f.c.item != .latePotential || absent f .otherEcg) &&
    (!isD208 f.c.item || !f.e.partOfLatePotential || !charged a),
  body "D209/item/1" "195" fun f _ => f.c.item != .stressEcg12Lead || standard f.e,
  body "D209/item/2" "195" fun f _ => f.c.item != .stressEcg6Lead ||
    (f.e.leads >= 6 && !standard f.e),
  body "D209/note/1" "195" fun f _ =>
    f.c.item != .externalStressEcgDiagnosis || f.e.otherInstitutionTracing,
  body "D209/note/2" "195" fun f a => !isD208 f.c.item || !f.c.sameDayStressEcg || !charged a,
  para "D209" "1" "406" fun f => code f.c.item != 209 || external f.c.item ||
    (f.e.exerciseOrDrug && f.e.priorInSeries == 0),
  para "D209" "2" "406" fun f => f.c.item != .externalStressEcgDiagnosis || tracing f,
  para "D209" "3" "406" fun f => f.c.item != .externalStressEcgDiagnosis || f.c.repeatExceptionApplies,
  paragraph "D209" "4" "406" fun f a => !isD208 f.c.item ||
    !(f.e.partOfStress || f.c.sameDayStressEcg) || !charged a ]

def recordingChecks : List Check := [
  body "D210/note/1" "196" fun f _ => f.c.item != .holter || absent f .analysis,
  body "D210/note/2" "196" fun f a => f.c.item != .holter ||
    a.otherAdditionsHundredths == (if f.c.durationMinutes >= 10080 then 32000 else 0),
  para "D210" "1" "407" fun f => f.c.item != .holter ||
    (f.e.portableLongRecording && absent f .analysis),
  para "D210" "2" "407" fun f => f.c.item != .holter ||
    ((f.e.recordMinutes.length == 1 || f.e.unavoidableInterruption) &&
      f.c.durationMinutes == f.e.recordMinutes.sum &&
      (classify f.c == some .longHolter) == (f.c.durationMinutes >= 480)),
  body "D210-3/note/1" "196" fun f _ => f.c.item != .implantedEcg || facilityOK f == some true,
  body "D210-3/note/2" "196" fun f a => f.c.item != .implantedEcg ||
    a.baseHundredths == 9000 * halfHourUnits f.c.durationMinutes,
  body "D210-3/note/3" "196" fun f _ => f.c.item != .implantedEcg || absent f .analysis,
  para "D210-3" "1" "407" fun f => f.c.item != .implantedEcg ||
    ((f.e.unexplainedRecurrentSyncopeSuspectedArrhythmia || f.e.qualifyingCryptogenicStroke) &&
      f.e.causeInvestigation),
  para "D210-3" "2" "407" fun f => f.c.item != .implantedEcg ||
    (f.e.implantedContinuous && f.e.recordMinutes.length == 1 && absent f .analysis),
  para "D210-3" "3" "407" fun f => f.c.item != .implantedEcg ||
    f.c.durationMinutes == f.e.recordMinutes.sum,
  para "D210-4" "1" "407" fun f => f.c.item != .tWaveAlternans || f.e.lethalArrhythmiaRisk,
  paragraph "D210-4" "2" "407" fun f a =>
    !(isD208 f.c.item || code f.c.item == 209 || f.c.item == .holter || isD211 f.c.item) ||
      !f.e.partOfAlternans || !charged a ]

private def walking (w : Walk) (timed : Bool) : Bool :=
  (w.oxygenTherapy || w.meetsC103 || w.mayQualifyAndConsidering) &&
  (w.operator == .physician || (w.supervised && (w.operator == .nurse ||
    w.operator == .technician || (timed && w.operator == .therapist)))) &&
  w.saturationMonitored && (if timed then w.minutes == 6 else w.shuttleCourse) &&
  w.physicianEvaluationAndPlan

private def ready (w : Walk) : Bool :=
  w.operator == .physician || (w.sameBuilding && w.reachable && w.emergencyReady)

private def walkChecks (timed : Bool) : List Check :=
  let d := if timed then "D211-3" else "D211-4"
  let i : Item := if timed then .timedWalking else .shuttleWalking
  [body (d ++ "/note/1") "196" fun f _ => f.c.item != i || facilityOK f == some true,
   body (d ++ "/note/2") "196" fun f a =>
     (f.c.item != i || absent f .monitoring) &&
     (!isD200 f.c.item || !(if timed then f.e.sameDayTimed else f.e.sameDayShuttle) || !charged a),
   para d "1" (if timed then "407–408" else "408") fun f => f.c.item != i ||
     (walking f.e.walk timed && (!timed || (absent f .rehabMinutes && f.e.walk.timedThisYear < 4))),
   para d "2" "408" fun f => f.c.item != i || ready f.e.walk,
   para d "3/a" "408" fun f => f.c.item != i || f.e.walk.chartEvaluation,
   para d "3/i" "408" fun f => f.c.item != i || f.e.walk.chartMeasurements,
   para d (if timed then "4" else "4/a") "408" fun f => f.c.item != i || f.e.walk.pastDatesInRemarks]

def exerciseChecks : List Check := [
  body "D211/note/1" "196" fun f a => !isD211 f.c.item || !charged a || a.baseHundredths == 160000,
  body "D211/note/2" "196" fun f a => !(isD200 f.c.item || isD208 f.c.item) ||
    !f.c.sameDayCardiopulmonaryExercise || !charged a,
  body "D211/note/3" "196" fun f a => !isD211 f.c.item ||
    a.otherAdditionsHundredths ==
      (if charged a && f.c.continuousGasAnalysisForSpecifiedPurpose then 52000 else 0),
  paragraph "D211" "1" "407" fun f a => !(isD200 f.c.item || isD208 f.c.item) ||
    !f.e.partOfExercise || !charged a,
  para "D211" "2" "407" fun f => !f.e.cardiopulmonaryForRespiratoryDisease || isD211 f.c.item,
  body "D211-2/note/unnumbered/1" "196" fun f _ => f.c.item != .asthmaExercise ||
    f.c.asthmaAssessmentOrTreatmentPurpose,
  para "D211-2" "1" "407" fun f => f.c.item != .asthmaExercise || f.e.ventilationBeforeAfter,
  paragraph "D211-2" "2" "407" fun f a =>
    (!(isD200 f.c.item || isD208 f.c.item) || !f.e.partOfAsthma || !charged a) &&
    (f.c.item != .asthmaExercise || f.e.priorInSeries == 0),
  para "D211-4" "1" "408" fun f => !isWalking f.c.item ||
    f.e.walk.timedThisYear + f.e.walk.shuttleThisYear < 4,
  para "D211-4" "4/i" "408" fun f => f.c.item != .shuttleWalking || f.e.walk.oxygenPlanInRemarks
  ] ++ walkChecks true ++ walkChecks false

private def waves (i : Item) : Bool := i == .waveforms || i == .vascularDistensibility

/-- 脈波図の種目。各枝はその種目が実施されたときに限り一種類を寄与する。 -/
def pulseRule (p : Pulse) : Rule (List Pulse) Nat :=
  let branch := match p with
    | .heartLiver => "a" | .artery => "i" | .vein => "u"
    | .volume => "e" | .finger => "o" | .apex => "ka"
  ⟨"notice/D214/paragraph/1/" ++ branch, notice ("PDF409頁 D214(1) " ++ branch),
    fun xs n => n = if xs.contains p then 1 else 0⟩

def finalChecks : List Check := [
  para "D212" "1" "408" fun f => f.c.item != .realtimeEcg ||
    (f.c.durationMinutes >= 480 && f.e.simultaneousAnalysis && f.e.abnormalOnlyRecordingCapable),
  para "D212" "2" "408" fun f => f.c.item != .realtimeEcg ||
    (f.e.priorInSeries == 0 && absent f .analysis),
  para "D212-2" "unnumbered" "409" fun f => f.c.item != .portableEventRecorderEcg ||
    (f.e.recorderCapacityDays >= 2 && f.e.includesBeforeSwitch &&
      f.e.priorInSeries == 0 && absent f .analysis),
  para "D213" "unnumbered" "409" fun f => f.c.item != .phonocardiogram ||
    !f.e.amylNitrite || (f.e.priorSamePhase == 0 && f.e.d500Linked),
  body "D214/note/1" "196" fun f a => f.c.item != .waveforms ||
    waveformPoints (maxSimultaneousCount f.c.simultaneousRecordings) == some (a.baseHundredths / 100),
  body "D214/note/2" "196" fun f _ => f.c.item != .waveforms ||
    f.c.simultaneousRecordings.all fun xs =>
      signalCount xs == signalCount (xs.filter (· != .ecgAsPartOfWaveforms)),
  body "D214/note/3" "196" fun f a => !waves f.c.item || charged a,
  para "D214" "1" "409" fun f => f.c.item != .waveforms ||
    match f.e.waveKind with
    | .pulse => f.e.pulses.eraseDups.length >= 2 && f.e.curveRecorded
    | .cardiac => f.e.cardiacSimultaneousSignals >= 2 && f.e.circulationAnalyzed
    | .polygraph => true,
  para "D214" "2" "409" fun f => f.c.item != .waveforms ||
    basePoints f.c == waveformPoints (maxSimultaneousCount f.c.simultaneousRecordings),
  para "D214" "3" "409" fun f => !waves f.c.item || !f.e.load ||
    (f.e.priorSamePhase == 0 && f.e.priorLoadsBilled < 2 &&
      f.e.loadLimitBase.any fun base => (basePoints f.c).any fun p =>
        f.e.priorLoadPoints + p <= 2 * base),
  para "D214" "4" "409" fun f => f.c.item != .vascularDistensibility ||
    (f.e.curveRecorded && f.e.pulseVelocity && absent f .waveform),
  para "D214" "5" "409" fun f => !waves f.c.item || !f.e.arteriosclerosisObliterans ||
    f.c.item == .vascularDistensibility ]

def checks := sectionChecks ++ respiratory ++ catheterChecks ++ fluidChecks ++ ecgChecks ++
  recordingChecks ++ exerciseChecks ++ finalChecks

def clauses : List (Rule Facts Assessment) := checks.map Check.rule

/-- 単価・回数と既存の内訳計算をつなぐ実装上の関係。 -/
def calculation : Rule Facts Assessment :=
  ⟨"composition/cardiorespiratory",
    ⟨.manualInterpretation, "Sanri", "2026-10-22", "外来一実施", .transcribed, none⟩,
    fun f a => assessWithBase f.c ((classify f.c).map (subtotal f.c)) = some a⟩

def rules := calculation :: clauses

theorem satisfies_iff (f : Facts) (a : Assessment) :
    Satisfies rules f a ↔ assess f.c = some a ∧ checks.all (fun q => q.test f a) = true := by
  rw [rules, satisfies_cons, List.all_eq_true]
  change (assessWithBase _ _ = some a ∧ _) ↔ _
  rw [scheduled_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h q hq
    exact h q.rule (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact h q hq

inductive Decision where
  | rejected
  | accepted (a : Assessment)
  deriving DecidableEq, Repr

def evaluate (f : Facts) : Decision :=
  match assess f.c with
  | none => .rejected
  | some a => if checks.all (fun q => q.test f a) then .accepted a else .rejected

theorem accepted_iff (f : Facts) (a : Assessment) :
    evaluate f = .accepted a ↔ Satisfies rules f a := by
  rw [satisfies_iff]
  unfold evaluate
  cases assess f.c with
  | none => simp
  | some b => by_cases h : b = a <;> simp [h] <;> split <;> simp_all

theorem rejected_iff (f : Facts) :
    evaluate f = .rejected ↔ ¬ SatisfiableAt rules f := by
  simp only [SatisfiableAt, ← accepted_iff]
  cases evaluate f <;> simp

theorem determines {f : Facts} {a : Assessment} (h : evaluate f = .accepted a) :
    DeterminesAt rules f := by
  refine ⟨⟨a, (accepted_iff f a).mp h⟩, ?_⟩
  intro x y hx hy
  exact Decision.accepted.inj (((accepted_iff f x).mpr hx).symm.trans ((accepted_iff f y).mpr hy))

/-- 不足した履歴や主検査を補わず、計算に必要な入力を確定する。 -/
def confirmed (input : Option Facts) : Option Facts := do
  let f ← input
  let ok ← facilityOK f
  if f.c.item == .rightHeartCatheter && f.e.pulmonaryChoice.isNone then none
  else if waves f.c.item && f.e.load && f.e.loadLimitBase.isNone then none
  else if isCardiacCatheter f.c.item &&
    (currentExclusiveTests f.c.catheter ++ f.c.catheter.performedEarlierThisMonth).eraseDups.length >= 2 &&
    f.c.catheter.principal.isNone then none
  else return { f with c := prepare f ok }

/-- 入力不足、要件違反、包括、独立した内訳を区別する。 -/
def resolve (input : Option Facts) : Option Decision :=
  (confirmed input).map evaluate

theorem resolve_iff (input : Option Facts) (a : Assessment) :
    resolve input = some (.accepted a) ↔
      ∃ f, confirmed input = some f ∧ Satisfies rules f a := by
  simp only [resolve, Option.map_eq_some_iff, accepted_iff]

theorem amount_determined {input : Option Facts} {a : Assessment}
    (h : resolve input = some (.accepted a)) :
    ∃ f, confirmed input = some f ∧ DeterminesAt rules f ∧
      ∀ b, Satisfies rules f b → b.totalHundredths = a.totalHundredths := by
  obtain ⟨f, hf, ha⟩ := (resolve_iff input a).mp h
  have hd := determines ((accepted_iff f a).mpr ha)
  exact ⟨f, hf, hd, fun b hb => congrArg Assessment.totalHundredths (hd.2 b a hb ha)⟩

/-- 確認後の入力に対する内訳の存在と一意性。要件違反時は解がない。 -/
theorem determines_iff (f : Facts) : DeterminesAt rules f ↔ evaluate f ≠ .rejected := by
  constructor
  · exact fun h e => (rejected_iff f).mp e h.1
  · intro h
    cases e : evaluate f with
    | rejected => exact False.elim (h e)
    | accepted a => exact determines e

end Sanri.MedicalFee.Cardiorespiratory.Outpatient
