import Sanri.MonitoringTariff
import Sanri.CardiorespiratoryTariff

namespace Sanri.MedicalFee.UltrasoundMonitoring.Outpatient
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)

/-! 2026-10-22。外来の一実施の別算定候補を検査する。
所見・適応・別請求は当該実施に係る確認済みの事実。未確認なら Facts 全体を渡さない。 -/

inductive Finding where
  | fetalDiagnosis | pulseApplied | vascularFlowPurpose
  | microemboliDetected | sameMethodDuplicate | simultaneousSameSiteMethods
  | principalMethod | chartFindings | measurementDocument
  | nonPhysician | reviewCharted | imageObtained
  | imageAttached | documentAttached | surfaceSite
  | atHome | visitFeeSameDay
  | specificRegionListed | separatePulse
  | nonCardiacCombinedM | mModeAlone | strongFetalSuspicion
  | fetalFollowUp | separateFetalSound | separateLoad
  | separateCombinedD211 | chronicOcclusionEvaluation | transcranialDoppler
  | sonogramFlowAnalysis | pulseArterialMapping | separateSuture
  | combinedCardiacCatheter | filmClaimed | filmE400
  | injectedContrast | ischemiaDiagnosis | monthlyScintigraphy
  | contrastPrincipal | medicalNeed | detailedReason
  | medicalBasis | approvedStiffnessDevice | cirrhosisOrSuspected
  | newFracture | newGuidelineRisk | considerBisphosphonatePause
  | boneChangingDrug | boneChangingCondition | noninvasiveStiffness
  | noninvasiveFibrosis | separateStiffnessWithinThreeMonths | approvedAttenuationDevice
  | fattyLiver | suspectedChronicHepatitisOrCirrhosis | fatMeasured
  | attenuationGuideline | separateElastographyWithinThreeMonths | prostateHyperplasia
  | neurogenicBladder | overactiveBladder | bothUrineMethodsSameDay
  | lymphedema | limbIcgInjection | anastomosisFlowEvaluation
  | nearInfraredCamera | osteoporosisEvaluation | sameDayDexaFemur
  | lumbarRems | sameDayRemsFemur | listedDensitometryMethod
  | mdFilmDiagnosis | separateImagingTechnique | firstBirth
  | bmiAtLeast35 | multiplePregnancy | growthRestriction
  | tocolytic | severeHypertension | abruption
  | symptomaticPreviaFrom22 | placentalFailure | amnioticDisorder
  | threatenedPretermBefore30 | pretermSigns | rupture
  | cervixUnder20mm | transferredForPreterm | indexAtLeast3
  | listedMaternalDisease | specialistTreatment | hivPositive
  | rhIncompatibility | nonCesareanLaparotomy | c103
  | homeOxygenMaterialsOnly | specifiedShortStay | sameDayL007
  | separatePunctureCare | separatePunctureMaterials | severeCardiorespiratoryRisk
  | continuousObservation | ecgAndRateCharted | respiratoryCurveObserved
  | respiratoryCurveCharted | multipleMonitorsSameDay | startDateListed
  | inpatientNppvAssessment
  | reattached | circulatoryFailure | respiratoryFailure
  | oxygenRequired | closedAnesthesia | separatedVentilation
  | continuousInvasiveGasesAndPh | suspectedSevereLegIschemia | limbTreatmentDecision
  | limbTreatmentEffect | postoperative | oxygenOngoing
  | specifiedSedationOrRegional | sleepBreathingSuspected | intubatedOrTracheostomy
  | ventilator | insufficientBreathing | highVentilationRisk
  | bothPressureMethodsSameDay | arterialCatheter | arterialNeedleTransducer
  | anesthesiaTonometry | abpmGuideline | sustainedTilt
  | continuousPressurePulseSymptoms | physician | unexplainedSyncope
  | suspectedNeurallyMediated | separateDrugs | separateAccompanyingEcg
  | indicatorsCharted | nonsurgicalCentralInsertion | insertionG005Branch2
  | rectalOrBladderTemperature | bothTemperaturesSameDay | continuousWedgePressure
  | rightHeartRoute | seriesAdditionClaimed | pulmonaryWithRightOrCentralSameDay
  | leftHeartSameDay | diabetesTreatmentPurpose | continuousDoubleLumen
  | physicianFindsControlDifficult | nephropathyDialysis | refractoryHypoglycemia
  | resistantDiabetesTest | separateSameDayGlucose | subcutaneousElectrode
  | categoryListed | typeOneProfileNeeded | unstableTypeTwoSeriousEvent
  | willingToFollow | subcutaneousWithPancreasSameDay | anorectalDisease
  | anorectalEquipment | refluxDiagnosisAndTreatmentSelection | separatePhEquipment
  | approximatelyDayContinuous | sameRecordingClaimed | multichannelImpedance
  deriving DecidableEq, Repr

structure Registration where
  facilityType : Facility
  conforms : Bool
  filed : Bool
  validOnServiceDate : Bool

inductive Region where
  | digestive | urinary | reproductive | vascular | fluid | other
  deriving DecidableEq

structure Facts where
  c : Context
  registration : Option Registration
  has : Finding → Bool
  regions : List Region
  listed : List Region
  separate : List BundledService
  /-- 同一患者の当月実施（入院分も含む）。部位は外部で同定。 -/
  monthly : List (Item × Nat)
  claimsThreeMonths : Nat
  claimsCalendarWeek : Nat
  claimsCalendarMonth : Nat
  /-- 同じ患者の全方式の骨塩算定月からの暦月差。 -/
  boneMonthGaps : List Nat
  yearsInSpecialty : Nat
  fetalCases : Nat
  birthGrams : Nat
  neonatalDaysClaimed : Nat
  /-- 中断を含めた初回算定日からの日数（当日を1とする）。 -/
  daysFromFirst : Nat
  daysSinceRemoval : Nat
  /-- D233の異なる項目。 -/
  anorectal : List (Fin 5)

def registered (f : Facts) : Bool :=
  f.registration.any fun r => r.facilityType == f.c.facility && r.conforms &&
    r.filed && r.validOnServiceDate && f.c.facilityStandardNotified

def us (i : Item) := code i == 215 && suffix i == 0

def prior (f : Facts) : Nat :=
  (f.monthly.filter fun (i, site) =>
    (us f.c.item && us i && site == f.c.siteId) ||
    (f.c.item == .thermography && i == .thermography)).length

def ageAmount (a : Assessment) (rate : Nat) :=
  a.ageAdditionHundredths == (a.baseHundredths + a.additionsHundredths) * rate / 10

structure Check where
  id : String
  source : SourceRef
  test : Facts → Assessment → Bool

def Check.rule (q : Check) : Rule Facts Assessment :=
  ⟨q.id, q.source, fun f a => q.test f a = true⟩

private def body (id page : String) (test : Facts → Assessment → Bool) : Check :=
  ⟨"primary/" ++ id, primary ("PDF" ++ page ++ "頁 " ++ id), test⟩

private def forDivision (d : String) (f : Facts) :=
  (classify f.c).any fun t => t.rate.division == d

private def p (d path page : String) (test : Facts → Bool) : Check :=
  body (d ++ "/" ++ path) page fun f _ => !forDivision d f || test f

private def n (d k page : String) (test : Facts → Bool) : Check :=
  let id := d ++ "/paragraph/" ++ k
  ⟨"notice/" ++ id, notice ("PDF" ++ page ++ "頁 " ++ id),
    fun f _ => !forDivision d f || test f⟩

private def general (k : String) (test : Facts → Assessment → Bool) : Check :=
  ⟨"notice/ch2-part3-section3/general/" ++ k, notice ("PDF404頁 第3節 " ++ k), test⟩

def baseRule (t : Tariff) : Rule Facts Assessment :=
  let r := t.rate
  let path := if r.number == 0 then "heading" else "item/" ++ toString r.number
  let page := if r.division ≤ "D215-3" then "197" else if r.division < "D222" then "198"
    else if r.division == "D234" then "200" else "199"
  (body (r.division ++ "/" ++ path) page fun f a =>
    classify f.c != some t || a.baseHundredths == 100 * subtotal f.c t).rule

def sectionChecks : List Check := [
  body "ch2-part3-section3/general/1" "193" fun f a =>
    f.c.completedYears >= 3 || ageAmount a
      (if ageComponent f.c.item != .ordinary then 0 else if f.c.newborn then 10 else 7),
  body "ch2-part3-section3/general/2" "193–194" fun f a =>
    f.c.completedYears < 3 || ageAmount a
      (if ageComponent f.c.item == .ordinary && f.c.completedYears < 6 then 4 else 0),
  general "2" fun _ a => a.repeatRateTenths != 9 || a.unroundedHundredths ==
    (a.baseHundredths + a.additionsHundredths + a.ageAdditionHundredths) * 9 / 10,
  general "3" fun f _ => !(us f.c.item || f.c.item == .thermography) ||
    f.c.priorExecutionsThisMonth == prior f,
  general "4" fun _ a => a.repeatRateTenths != 9 || a.ageAdditionHundredths == 0 ||
    a.totalHundredths == (a.unroundedHundredths + 50) / 100 * 100,
  body "ch2-part3-section3-subsection2/general/unnumbered" "197" fun f a =>
    a.repeatRateTenths == (if (us f.c.item && f.c.item != .fetalEcho ||
      f.c.item == .thermography) && prior f > 0 then 9 else 10)]

private def cardiacRecords (f : Facts) := !isCardiacEcho f.c.item ||
  !f.separate.any (fun s => [BundledService.simultaneousEcg, .simultaneousPhonocardiogram,
    .simultaneousPulseWave, .simultaneousMechanocardiogram].contains s)

private def ivus (k : String) (test : Facts → Bool) :=
  let q := n "D215" ("19/" ++ k) "411" fun f => f.c.item != .intravascularUltrasound || test f
  { q with id := "notice/D215/paragraph/19+" ++ q.id }

private def ultrasoundAdditions (c : Context) :=
  (if c.contrastUsed && (isTomography c.item || isCardiacEcho c.item) then 180 else 0) +
  (if c.pulsedDopplerPerformed && isTomography c.item then 150 else 0) +
  (if c.item == .fetalEcho && c.fetalEchoDiagnosisPerformed then 1200 else 0) +
  (if c.item == .continuousCerebralDoppler && c.hitsMesDetected then 150 else 0)

def ultrasoundChecks : List Check := [
  p "D215" "heading" "197" fun f => !f.separate.contains .recording,
  p "D215" "item/2/note" "197" fun f => f.c.item != .tomographyHomeVisit ||
    f.c.limitedUltrasoundClaimsThisMonth == 0,
  p "D215" "item/3/note/1" "197" fun f => f.c.item != .fetalEcho ||
    (registered f && f.c.limitedUltrasoundClaimsThisMonth == 0),
  p "D215" "item/3/note/2" "197" fun f => f.c.item != .fetalEcho ||
    f.c.fetalEchoDiagnosisPerformed == f.has .fetalDiagnosis,
  p "D215" "item/4" "197" fun f => !isDoppler f.c.item || !f.c.dailyFeeClaimed,
  body "D215/note/1" "197" fun f a => !us f.c.item || !f.c.contrastUsed ||
    (a.additionsHundredths == 100 * ultrasoundAdditions f.c &&
     !f.separate.contains .contrastInjection && !f.separate.contains .anesthesiaOtherThanL008),
  body "D215/note/2" "197" fun f a => !isTomography f.c.item ||
    (f.c.pulsedDopplerPerformed == (f.has .pulseApplied && f.has .vascularFlowPurpose) &&
     a.additionsHundredths == 100 * ultrasoundAdditions f.c),
  p "D215" "note/3" "197" cardiacRecords,
  p "D215" "note/4" "197" fun f => !f.c.bothCerebralDopplerPerformed ||
    ((f.c.item != .continuousCerebralDoppler || f.c.cerebralPrincipal == some .continuous) &&
     (f.c.item != .mappingCerebralDoppler || f.c.cerebralPrincipal == some .mapping)),
  p "D215" "note/5" "197" fun f => f.c.item != .intravascularUltrasound ||
    !f.separate.any (fun s => s != .sameMonthAngioscopy && serviceIncluded f.c s),
  p "D215" "note/6" "197" fun f => f.c.item != .intravascularUltrasound ||
    !f.separate.contains .sameMonthAngioscopy,
  p "D215" "note/7" "197" fun f => f.c.item != .continuousCerebralDoppler ||
    f.c.hitsMesDetected == f.has .microemboliDetected,
  n "D215" "1" "409" fun f => f.c.priorExecutionsThisMonth == prior f,
  n "D215" "2" "409" fun f => !f.has .sameMethodDuplicate &&
    (!f.has .simultaneousSameSiteMethods || f.has .principalMethod),
  n "D215" "3" "409" fun f => f.c.item == .fetalEcho ||
    ((f.has .chartFindings || f.has .measurementDocument) &&
     (!f.has .nonPhysician || (f.has .measurementDocument && f.has .reviewCharted))),
  n "D215" "4" "409" fun f => (!f.has .imageObtained || f.has .imageAttached) &&
    (!f.has .measurementDocument || f.has .documentAttached),
  n "D215" "5" "409–410" fun f => !f.separate.contains .recording,
  n "D215" "6" "410" fun f => !isTomography f.c.item || !f.has .surfaceSite ||
    f.c.item == .tomographyHomeVisit || f.c.item == .tomographyOther,
  n "D215" "7" "410" fun f => !isTomography f.c.item ||
    (f.c.item == .tomographyHomeVisit) == (f.has .atHome && f.has .visitFeeSameDay),
  n "D215" "8" "410" fun f => f.c.item != .tomographyThoracoabdominal ||
    (!f.regions.isEmpty && f.regions.all f.listed.contains &&
      (!f.regions.contains .other || f.has .specificRegionListed)),
  n "D215" "9" "410" fun f => !isTomography f.c.item || !f.c.pulsedDopplerPerformed ||
    (f.has .vascularFlowPurpose && f.has .pulseApplied),
  n "D215" "10" "410" cardiacRecords,
  n "D215" "11" "410" fun f => !isCardiacEcho f.c.item || !f.has .separatePulse,
  n "D215" "12" "410" fun f => !f.has .nonCardiacCombinedM ||
    f.c.item == .tomographyThoracoabdominal,
  n "D215" "13" "410" fun f => (f.c.item == .mMode) == f.has .mModeAlone,
  n "D215" "14" "410" fun f => f.c.item != .fetalEcho ||
    (f.has .strongFetalSuspicion && f.yearsInSpecialty >= 5 && f.fetalCases >= 20 &&
     (f.has .fetalDiagnosis || f.has .fetalFollowUp) && f.has .chartFindings && !f.has .separateFetalSound),
  n "D215" "15" "410" fun f => f.c.item != .stressEcho ||
    (!f.has .separateLoad && !f.has .separateCombinedD211),
  n "D215" "16" "410" fun f => f.c.item != .peripheralDoppler || f.has .chronicOcclusionEvaluation,
  n "D215" "17" "410" fun f => f.c.item != .continuousCerebralDoppler ||
    (f.has .transcranialDoppler && f.has .sonogramFlowAnalysis),
  n "D215" "18" "410–411" fun f => f.c.item != .mappingCerebralDoppler || f.has .pulseArterialMapping,
  ivus "a" fun f => !f.has .separateSuture,
  ivus "i" fun f => !f.has .combinedCardiacCatheter,
  ivus "u" fun f => !f.has .filmClaimed || f.has .filmE400,
  ivus "e" fun f => !f.separate.contains .respiratoryMonitoring,
  n "D215" "20" "411" fun f => !(isTomography f.c.item || isCardiacEcho f.c.item) ||
    f.c.contrastUsed == (f.has .injectedContrast && (!isCardiacEcho f.c.item ||
      (f.has .ischemiaDiagnosis && (!f.has .monthlyScintigraphy || f.has .contrastPrincipal))))]

private def exceptionDocumented (f : Facts) :=
  f.has .medicalNeed && f.has .detailedReason && f.has .medicalBasis

private def liver (f : Facts) :=
  f.has .approvedStiffnessDevice && f.has .cirrhosisOrSuspected &&
    (f.claimsThreeMonths == 0 || exceptionDocumented f)

private def boneWindow (f : Facts) (short : Bool) :=
  f.boneMonthGaps.all fun gap => gap >= (if short then 4 else 12)

def extendedBoneWindow (f : Facts) :=
  f.c.withinOneYearOfOsteoporosisTreatmentStart || f.has .newFracture ||
  f.has .newGuidelineRisk || f.has .considerBisphosphonatePause ||
  f.has .boneChangingDrug || f.has .boneChangingCondition

def imagingChecks : List Check := [
  n "D215-2" "unnumbered" "411" fun f => liver f && f.has .noninvasiveStiffness,
  p "D215-3" "note/unnumbered/1" "197–198" fun f => !f.c.liverStiffnessClaimedForPatient,
  n "D215-3" "1" "411" fun f => liver f && f.has .noninvasiveFibrosis,
  n "D215-3" "2" "411" fun f => !f.has .separateStiffnessWithinThreeMonths || exceptionDocumented f,
  p "D215-4" "note/unnumbered/1" "198" fun f =>
    !f.c.liverStiffnessClaimedForPatient && !f.c.elastographyClaimedForPatient,
  n "D215-4" "1" "411" fun f => f.has .approvedAttenuationDevice && f.has .fattyLiver &&
    f.has .suspectedChronicHepatitisOrCirrhosis && f.has .fatMeasured && f.claimsThreeMonths == 0,
  n "D215-4" "2" "411" fun f => f.has .attenuationGuideline,
  n "D215-4" "3" "411–412" fun f => !(f.has .separateStiffnessWithinThreeMonths ||
    f.has .separateElastographyWithinThreeMonths) || exceptionDocumented f,
  p "D216" "heading" "198" fun f => !f.separate.contains .recording,
  body "D216/note/unnumbered/1" "198" fun f a => f.c.item != .thermography ||
    a.additionsHundredths == (if f.c.thermographyLoadPerformed then 10000 else 0),
  p "D216-2" "note/unnumbered/1" "198" fun f => f.c.residualUrineClaimsThisMonth < 2,
  n "D216-2" "1" "412" fun f => f.has .prostateHyperplasia || f.has .neurogenicBladder ||
    f.has .overactiveBladder,
  n "D216-2" "2" "412" fun f => !f.has .bothUrineMethodsSameDay || f.has .principalMethod,
  n "D216-3" "unnumbered" "412" fun f => f.has .lymphedema && f.has .limbIcgInjection &&
    f.has .anastomosisFlowEvaluation && f.has .nearInfraredCamera,
  p "D217" "note/unnumbered/1" "198" fun f => boneWindow f f.c.withinOneYearOfOsteoporosisTreatmentStart,
  body "D217/item/1/note" "198" fun f a => f.c.item != .dexaLumbar ||
    a.additionsHundredths == (if f.c.dexaFemurSameDay then 9000 else 0),
  body "D217/item/2/note" "198" fun f a => f.c.item != .remsLumbar ||
    a.additionsHundredths == (if f.c.remsFemurSameDay then 5500 else 0),
  n "D217" "1" "412" fun f => f.has .osteoporosisEvaluation && boneWindow f (extendedBoneWindow f),
  n "D217" "2" "412" fun f => f.c.item != .dexaLumbar || f.c.dexaFemurSameDay == f.has .sameDayDexaFemur,
  n "D217" "3" "412" fun f => f.c.item != .remsLumbar || f.has .lumbarRems,
  n "D217" "4" "412" fun f => f.c.item != .remsLumbar || f.c.remsFemurSameDay == f.has .sameDayRemsFemur,
  n "D217" "5" "412" fun f => f.c.item != .mdSexa || f.has .listedDensitometryMethod,
  n "D217" "6" "412" fun f => !f.has .mdFilmDiagnosis ||
    (!f.has .separateImagingTechnique && (!f.has .filmClaimed || f.has .filmE400)),
  ⟨"clarification/r08-05/question/15",
    ⟨.clarification, "疑義解釈その5", "2026-05-08", "PDF6頁 別添1 医科問15",
      .checkedAgainstSource, some "https://www.mhlw.go.jp/content/12400000/001698587.pdf"⟩,
    fun f _ => !isBone f.c.item ||
      (f.c.boneClaimsInYear == (f.boneMonthGaps.filter (· < 12)).length &&
       f.c.boneClaimsInFourMonthPeriod == (f.boneMonthGaps.filter (· < 4)).length)⟩]

private def highRiskPregnancy (f : Facts) :=
  (f.has .firstBirth && (f.c.completedYears >= 40 || f.has .bmiAtLeast35)) ||
  f.has .multiplePregnancy || f.has .growthRestriction || f.has .tocolytic ||
  f.has .severeHypertension || f.has .abruption || f.has .symptomaticPreviaFrom22 ||
  f.has .placentalFailure || f.has .amnioticDisorder ||
  (f.has .threatenedPretermBefore30 && f.has .pretermSigns &&
    (f.has .rupture || f.has .cervixUnder20mm || f.has .transferredForPreterm || f.has .indexAtLeast3)) ||
  (f.has .listedMaternalDisease && f.has .specialistTreatment) ||
  f.has .hivPositive || f.has .rhIncompatibility || f.has .nonCesareanLaparotomy

private def homeOxygen (f : Facts) :=
  (f.has .c103 || f.has .homeOxygenMaterialsOnly) && !f.has .specifiedShortStay

private def anesthesia (f : Facts) := f.has .sameDayL007 || f.c.sameDayL008Anesthesia

private def puncture (f : Facts) := !f.has .separatePunctureCare && !f.has .separatePunctureMaterials

def monitorChecks : List Check := [
  n "D218" "unnumbered" "413" fun f => f.c.laborMonitoringAssessment.any (fun x =>
    x.fetalDysfunction && x.laborDeviatesFromPhysiologicalCourse && x.augmentationToImproveCourse) &&
    !f.separate.any (serviceIncluded f.c),
  p "D219" "heading" "198" fun f => !f.c.seriesAlreadyClaimed,
  n "D219" "1" "413" highRiskPregnancy,
  n "D219" "2" "413" fun f => f.claimsCalendarWeek == 0,
  p "D220" "item/2" "198" fun f => f.c.durationMinutes <= 180 || !f.c.dailyFeeClaimed,
  p "D220" "note/1" "198" fun f => f.c.observedEcgCurve && f.c.observedHeartRate,
  p "D220" "note/2" "198" fun f => !f.separate.contains .simultaneousRespiratoryCurve,
  p "D220" "note/3" "198" fun f => !f.c.simultaneousMechanicalVentilation,
  p "D220" "note/4" "198" fun f => !f.c.sameDayL008Anesthesia,
  n "D220" "1" "414" fun f => f.c.item != .cardiorespiratoryMonitoring ||
    (f.has .severeCardiorespiratoryRisk && f.has .continuousObservation),
  n "D220" "2" "414" fun f => f.has .ecgAndRateCharted &&
    (!f.has .respiratoryCurveObserved || f.has .respiratoryCurveCharted),
  n "D220" "3" "414" fun f => f.c.item == .cardiorespiratoryMonitoring ||
    (f.has .severeCardiorespiratoryRisk && f.c.observedEcgCurve && f.c.observedHeartRate),
  n "D220" "4" "414" fun f => !f.has .multipleMonitorsSameDay || f.has .principalMethod,
  n "D220" "5" "414" fun f => f.has .startDateListed,
  n "D220" "6" "414" fun f => !f.has .reattached || f.daysSinceRemoval > 30 ||
    f.c.monitoringDay == f.daysFromFirst,
  ⟨"notice/D220/paragraph/7", notice "PDF414頁 D220(7)", fun f a =>
    code f.c.item != 220 || f.c.monitoringDay <= 7 ||
      a.baseHundredths <= (if f.c.monitoringDay <= 14 then 13000 else 5000)⟩,
  n "D220" "8" "414" fun f => !f.c.simultaneousMechanicalVentilation &&
    !f.c.mechanicalVentilationElsewhereSameDay,
  p "D221-2" "note/unnumbered/1" "198" fun f => f.c.suspectedAcuteCompartmentSyndrome &&
    !f.c.compartmentDiagnosisAlreadyClaimedAtSameSite,
  n "D222" "1" "414" fun f => f.c.item != .transcutaneousBloodGas ||
    (f.c.newborn && f.has .circulatoryFailure && f.has .respiratoryFailure && f.has .oxygenRequired &&
     f.birthGrams > 0 && (f.birthGrams >= 1500 ||
       f.neonatalDaysClaimed < (if f.birthGrams < 1000 then 90 else 60))),
  n "D222" "2" "414–415" fun f => f.c.item != .continuousBloodGas ||
    (f.has .closedAnesthesia && f.has .separatedVentilation && f.has .continuousInvasiveGasesAndPh),
  n "D222-2" "unnumbered" "415" fun f => f.has .suspectedSevereLegIschemia &&
    (f.has .limbTreatmentDecision || f.has .limbTreatmentEffect) && f.claimsThreeMonths == 0,
  p "D223" "note/unnumbered/1" "199" fun f => !f.c.simultaneousMechanicalVentilation,
  n "D223" "1" "415" fun f => !anesthesia f &&
    (((f.has .respiratoryFailure || f.has .circulatoryFailure || f.has .postoperative) &&
      (f.has .oxygenRequired || f.has .oxygenOngoing)) || f.has .specifiedSedationOrRegional),
  n "D223" "2" "415" fun f => !homeOxygen f,
  n "D223-2" "1" "415" fun f => f.has .sleepBreathingSuspected && !f.c.seriesAlreadyClaimed,
  n "D223-2" "2" "415" fun f => !homeOxygen f,
  n "D224" "1" "415" fun f => f.has .intubatedOrTracheostomy &&
    (f.has .ventilator || f.has .insufficientBreathing || f.has .highVentilationRisk),
  n "D224" "2" "415" fun f => !anesthesia f]

private def pressurePrincipal (f : Facts) :=
  !f.has .bothPressureMethodsSameDay || f.has .principalMethod

def pressureChecks : List Check := [
  p "D225" "heading" "199" fun f => !f.separate.contains .catheterInsertion &&
    !f.separate.contains .insertionFluoroscopy,
  p "D225" "note/unnumbered/1" "199" fun f => !f.c.catheterSeriesDailyFeeClaimed,
  n "D225" "1" "415–416" fun f => f.has .arterialCatheter || f.has .arterialNeedleTransducer,
  n "D225" "2" "416" puncture,
  p "D225-2" "note/unnumbered/1" "199" fun f => !f.c.simultaneousMechanicalVentilation,
  ⟨"notice/D225-2/paragraph/unnumbered", notice "PDF416頁 D225-2", fun f _ =>
    (f.c.item != .noninvasiveContinuousBloodPressure || f.has .anesthesiaTonometry) &&
    (!(f.c.item == .invasiveArterialPressure || f.c.item == .noninvasiveContinuousBloodPressure) ||
      pressurePrincipal f)⟩,
  n "D225-3" "unnumbered" "416" fun f => f.has .abpmGuideline && f.claimsCalendarMonth == 0,
  p "D225-4" "note/unnumbered/1" "199" registered,
  n "D225-4" "1" "416" fun f => f.has .sustainedTilt && f.has .continuousPressurePulseSymptoms,
  n "D225-4" "2" "416" fun f => f.has .physician && f.has .unexplainedSyncope &&
    f.has .suspectedNeurallyMediated,
  n "D225-4" "3" "416" fun f => !f.has .separateDrugs,
  n "D225-4" "4" "416" fun f => !f.has .separateAccompanyingEcg,
  n "D225-4" "5" "416" fun f => f.has .indicatorsCharted,
  p "D226" "note/unnumbered/1" "199" fun f => !f.c.catheterSeriesDailyFeeClaimed,
  n "D226" "1" "416" puncture,
  n "D226" "2" "416" fun f => !f.has .nonsurgicalCentralInsertion ||
    (f.has .insertionG005Branch2 && !f.separate.contains .insertionImagingAndTests),
  n "D227" "unnumbered" "416" puncture,
  n "D228" "unnumbered" "416" fun f => !f.has .rectalOrBladderTemperature,
  ⟨"notice/D229/paragraph/unnumbered", notice "PDF416頁 D229", fun f _ =>
    !(code f.c.item == 228 || code f.c.item == 229) || !f.has .bothTemperaturesSameDay ||
      f.has .principalMethod⟩,
  body "D230/note/1" "199" fun f a => f.c.item != .pulmonaryArteryPressure ||
    ((!f.c.balloonPulmonaryCatheterInserted || !f.separate.contains .insertionImagingAndTests) &&
      a.additionsHundredths ==
        (if f.c.balloonPulmonaryCatheterInserted && f.c.catheterInsertionStartDay then 130000 else 0)),
  p "D230" "note/2" "199" fun f => !f.c.catheterSeriesDailyFeeClaimed,
  n "D230" "1" "416" fun f => f.has .continuousWedgePressure,
  n "D230" "2" "416" fun f => !f.c.balloonPulmonaryCatheterInserted ||
    (f.has .rightHeartRoute && (!f.c.catheterInsertionStartDay || !f.has .seriesAdditionClaimed)),
  ⟨"notice/D230/paragraph/3", notice "PDF416頁 D230(3)", fun f _ =>
    !(code f.c.item == 226 || code f.c.item == 230) || !f.has .pulmonaryWithRightOrCentralSameDay ||
      f.has .principalMethod⟩,
  ⟨"notice/D230/paragraph/4", notice "PDF416頁 D230(4)", fun f a =>
    code f.c.item != 230 || !f.has .leftHeartSameDay || a.included.isNone⟩,
  n "D230" "5" "416" puncture]

def finalChecks : List Check := [
  p "D231" "note/unnumbered/1" "199" registered,
  n "D231" "1" "417" fun f => f.has .diabetesTreatmentPurpose && f.has .continuousDoubleLumen,
  n "D231" "2" "417" fun f => f.has .physicianFindsControlDifficult &&
    (f.has .nephropathyDialysis || f.has .refractoryHypoglycemia || f.has .resistantDiabetesTest),
  n "D231" "3" "417" fun f => !f.c.seriesAlreadyClaimed,
  n "D231" "4" "417" fun f => !f.has .separateSameDayGlucose,
  n "D231" "5" "417" puncture,
  p "D231-2" "note/1" "199" registered,
  p "D231-2" "note/2" "199" fun f => !isClinic f.c.facility || f.c.glucoseClaimsInSixMonthPeriod < 2,
  n "D231-2" "1" "417" fun f => f.has .diabetesTreatmentPurpose && f.has .subcutaneousElectrode,
  n "D231-2" "2" "417" fun f => f.has .categoryListed &&
    (f.has .typeOneProfileNeeded || (f.has .unstableTypeTwoSeriousEvent && f.has .willingToFollow)),
  n "D231-2" "3" "417" fun f => !f.c.seriesAlreadyClaimed,
  n "D231-2" "4" "417" fun f => !f.has .separateSameDayGlucose,
  ⟨"notice/D231-2/paragraph/5", notice "PDF417頁 D231-2(5)", fun f _ =>
    code f.c.item != 231 || !f.has .subcutaneousWithPancreasSameDay || f.has .principalMethod⟩,
  n "D231-2" "6" "417" puncture,
  p "D233" "note/unnumbered/1" "199" fun f => f.c.anorectalClaimsThisMonth == 0,
  n "D233" "1" "417" fun f => f.c.anorectalItemCount == f.anorectal.eraseDups.length,
  n "D233" "2" "417" fun f => f.has .anorectalDisease,
  n "D233" "3" "417" fun f => f.has .anorectalEquipment,
  n "D234" "1" "417" fun f => f.has .refluxDiagnosisAndTreatmentSelection,
  n "D234" "2" "418" fun f => !f.has .separatePhEquipment,
  n "D234" "3" "418" fun f => f.has .approximatelyDayContinuous && !f.has .sameRecordingClaimed,
  ⟨"notice/D234/paragraph/4", notice "PDF418頁 D234(4)", fun f a =>
    f.c.item != .gastrointestinalPH24Hours || !f.has .multichannelImpedance ||
      a.baseHundredths == 300000⟩]

def checks := sectionChecks ++ ultrasoundChecks ++ imagingChecks ++ monitorChecks ++
  pressureChecks ++ finalChecks

/-- 別算定候補に限る。包括・重複時には旧計算の理由を保持し、候補から除く。 -/
def candidate (f : Facts) (a : Assessment) : Bool :=
  a.included.isNone && (classify f.c).any (fun t => a.baseHundredths == 100 * subtotal f.c t) &&
  (!us f.c.item || a.additionsHundredths == 100 * ultrasoundAdditions f.c)

def calculation : Rule Facts Assessment :=
  ⟨"composition/monitoring",
    ⟨.manualInterpretation, "Sanri", "2026-10-22", "外来一実施の別算定", .transcribed, none⟩,
    fun f a => assessWithBase f.c ((classify f.c).map (subtotal f.c)) = some a ∧ candidate f a⟩

def clauses : List (Rule Facts Assessment) := checks.map Check.rule

def rules := calculation :: clauses

theorem satisfies_iff (f : Facts) (a : Assessment) :
    Satisfies rules f a ↔ (assess f.c = some a ∧ candidate f a) ∧
      checks.all (fun q => q.test f a) = true := by
  rw [rules, satisfies_cons, List.all_eq_true]
  change ((assessWithBase _ _ = some a ∧ _) ∧ _) ↔ _
  rw [scheduled_eq]
  apply and_congr_right
  intro _
  constructor
  · intro h q hq
    exact h q.rule (List.mem_map.mpr ⟨q, hq, rfl⟩)
  · intro h r hr
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hr
    exact h q hq

theorem base_satisfied {f : Facts} {a : Assessment} (h : Satisfies rules f a) (t : Tariff) :
    (baseRule t).holds f a := by
  have hc := ((satisfies_iff f a).mp h).1.2
  simp only [candidate, Bool.and_eq_true] at hc
  have hs := hc.1.2
  change (classify f.c != some t || a.baseHundredths == 100 * subtotal f.c t) = true
  cases e : classify f.c with
  | none => simp
  | some u => by_cases eq : u = t <;> simp_all [Option.any]

inductive Decision where
  | rejected
  | accepted (a : Assessment)
  deriving DecidableEq, Repr

def evaluate (f : Facts) : Decision :=
  match assess f.c with
  | none => .rejected
  | some a => if candidate f a && checks.all (fun q => q.test f a) then .accepted a else .rejected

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

/-- 不足資料、未選択の主検査、D217の期間解釈で結果が分かれる場合を保留。 -/
def confirmed (f : Facts) : Bool :=
  (!(f.c.item == .fetalEcho || f.c.item == .headUpTilt || code f.c.item == 231) ||
    f.registration.isSome) &&
  (f.c.item != .transcutaneousBloodGas || !f.has .inpatientNppvAssessment) &&
  (!f.c.bothCerebralDopplerPerformed || f.c.cerebralPrincipal.isSome) &&
  (!f.has .separateStiffnessWithinThreeMonths || !f.c.liverStiffnessClaimedForPatient ||
    !exceptionDocumented f || !(f.c.item == .elastography || f.c.item == .attenuation)) &&
  (!f.has .separateElastographyWithinThreeMonths || !f.c.elastographyClaimedForPatient ||
    !exceptionDocumented f || f.c.item != .attenuation) &&
  (!isBone f.c.item || boneWindow f f.c.withinOneYearOfOsteoporosisTreatmentStart ==
    boneWindow f (extendedBoneWindow f))

/-- 一実施の単価計算へ渡す履歴と加算対象。実施の有無と加算対象を区別する。 -/
def prepare (f : Facts) : Facts :=
  let c := f.c
  let contrast := f.has .injectedContrast && (isTomography c.item ||
    (isCardiacEcho c.item && f.has .ischemiaDiagnosis &&
      (!f.has .monthlyScintigraphy || f.has .contrastPrincipal)))
  { f with c := { c with
      priorExecutionsThisMonth := prior f
      contrastUsed := contrast
      pulsedDopplerPerformed := f.has .pulseApplied && f.has .vascularFlowPurpose
      fetalEchoDiagnosisPerformed := f.has .fetalDiagnosis
      hitsMesDetected := f.has .microemboliDetected
      boneClaimsInYear := (f.boneMonthGaps.filter (· < 12)).length
      boneClaimsInFourMonthPeriod := (f.boneMonthGaps.filter (· < 4)).length } }

def resolve (input : Option Facts) : Option Decision := do
  let f ← input
  if confirmed f then return evaluate (prepare f) else none

theorem resolve_determines (f : Facts) (a : Assessment)
    (h : resolve (some f) = some (.accepted a)) : DeterminesAt rules (prepare f) := by
  by_cases hc : confirmed f <;> simp [resolve, hc] at h
  exact determines h

end Sanri.MedicalFee.UltrasoundMonitoring.Outpatient
