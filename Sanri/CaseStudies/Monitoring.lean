import Sanri.MonitoringOutpatient

namespace Sanri.CaseStudies.Monitoring
open Sanri.MedicalFee.UltrasoundMonitoring
open Sanri.MedicalFee.UltrasoundMonitoring.Outpatient

/-- 合成患者のみ。列挙しない所見は確認済み陰性、過去の算定なし。 -/
private def sample (c : Context) (yes : List Finding := []) : Facts where
  c := c
  registration := some ⟨.clinic, true, true, true⟩
  has := yes.contains
  regions := []
  listed := []
  separate := []
  monthly := []
  claimsThreeMonths := 0
  claimsCalendarWeek := 0
  claimsCalendarMonth := 0
  boneMonthGaps := []
  yearsInSpecialty := 5
  fetalCases := 20
  birthGrams := 1500
  neonatalDaysClaimed := 0
  daysFromFirst := 1
  daysSinceRemoval := 0
  anorectal := []

private def extra (f : Facts) (x : Finding) : Facts :=
  { f with has := fun y => y == x || f.has y }

private def change (f : Facts) (c : Context → Context) : Facts := { f with c := c f.c }

/-- 同じ候補で必要な事実が未確認なら入口で保留。 -/
private def verify (f : Facts) (points : Nat) (boundary : Facts) : Bool :=
  let submit := fun known => resolve (if known == true then some f else none)
  (submit true).any (fun d => match d with
    | .accepted a => a.totalHundredths == points * 100
    | .rejected => false) &&
  resolve (some boundary) == some .rejected && submit false == none

private def fetal := sample { item := .fetalEcho, facilityStandardNotified := true, fetalEchoDiagnosisPerformed := true } [.chartFindings, .strongFetalSuspicion, .fetalDiagnosis]

example : verify fetal 1500 { fetal with fetalCases := 19 } := by decide
example : resolve (some { fetal with registration := none }) = none := by decide

private def repeatScan : Facts :=
  { sample { item := .tomographyThoracoabdominal, completedYears := 2, siteId := 8 }
      [.chartFindings, .pulseApplied] with
    regions := [.digestive, .urinary]
    listed := [.urinary, .digestive]
    monthly := [(.aMode, 8), (.tomographyOther, 9)] }

-- 同部位別法の再検。血流診断目的のないパルスを加算しない。
example : verify repeatScan 811 { repeatScan with listed := [.digestive] } := by decide
example : (assess (prepare repeatScan).c).map Assessment.unroundedHundredths =
    some 81090 := by decide

private def liver := sample { item := .liverStiffness }
  [.approvedStiffnessDevice, .cirrhosisOrSuspected, .noninvasiveStiffness]
example : verify liver 200 { liver with claimsThreeMonths := 1 } := by decide
private def fibrosis := sample { item := .elastography }
  [.approvedStiffnessDevice, .cirrhosisOrSuspected, .noninvasiveFibrosis]
example : verify fibrosis 200 (extra fibrosis .separateStiffnessWithinThreeMonths) := by decide
private def fat := sample { item := .attenuation }
  [.approvedAttenuationDevice, .fattyLiver, .suspectedChronicHepatitisOrCirrhosis,
   .fatMeasured, .attenuationGuideline]
example : verify fat 200 { fat with claimsThreeMonths := 1 } := by decide
private def thermo := sample { item := .thermography, thermographyLoadPerformed := true }
example : verify thermo 300 { thermo with separate := [.recording] } := by decide
private def urine := sample { item := .residualUrineCatheter, residualUrineClaimsThisMonth := 1 }
  [.overactiveBladder]
example : verify urine 45 (change urine fun c => { c with residualUrineClaimsThisMonth := 2 }) := by decide
private def lymph := sample { item := .fluorescentLymphography }
  [.lymphedema, .limbIcgInjection, .anastomosisFlowEvaluation, .nearInfraredCamera]
example : verify lymph 500 { lymph with has := fun x => x != .nearInfraredCamera && lymph.has x } := by decide
private def bone (gap : Nat) (short : Bool) : Facts :=
  { sample { item := .boneUltrasound, withinOneYearOfOsteoporosisTreatmentStart := short,
             boneClaimsInYear := if gap < 12 then 1 else 0, boneClaimsInFourMonthPeriod := if gap < 4 then 1 else 0 }
      [.osteoporosisEvaluation] with boneMonthGaps := [gap] }
example : verify (bone 4 true) 80 (bone 3 true) := by decide
example : verify (bone 12 false) 80 (bone 11 false) := by decide
example : resolve (some (extra (bone 4 false) .newFracture)) = none := by decide

private def labor := sample { item := .laborMonitoring, durationMinutes := 90, laborMonitoringAssessment := some ⟨true,true,true⟩ }
example : verify labor 700 { labor with separate := [.laborFetalEcg] } := by decide
private def stress := sample { item := .nonStressTest, completedYears := 40 } [.firstBirth]
example : verify stress 210 { stress with claimsCalendarWeek := 1 } := by decide
private def monitor := sample { item := .cardioscope, durationMinutes := 180, monitoringDay := 8, observedEcgCurve := true, observedHeartRate := true }
  [.severeCardiorespiratoryRisk, .ecgAndRateCharted, .startDateListed]
example : verify monitor 130
    (change monitor fun c => { c with mechanicalVentilationElsewhereSameDay := true }) := by decide
private def compartment := sample { item := .compartmentPressure, suspectedAcuteCompartmentSyndrome := true }
example : verify compartment 620
    (change compartment fun c => { c with compartmentDiagnosisAlreadyClaimedAtSameSite := true }) := by decide
private def gas : Facts :=
  { sample { item := .transcutaneousBloodGas, durationMinutes := 300, newborn := true, completedYears := 0 }
      [.circulatoryFailure, .respiratoryFailure, .oxygenRequired] with birthGrams := 1000, neonatalDaysClaimed := 59 }
example : verify gas 500 { gas with neonatalDaysClaimed := 60 } := by decide
private def leg := sample { item := .transcutaneousOxygen }
  [.suspectedSevereLegIschemia, .limbTreatmentDecision]
example : verify leg 100 { leg with claimsThreeMonths := 1 } := by decide
private def saturation := sample { item := .oxygenSaturation } [.postoperative, .oxygenRequired]
example : verify saturation 35 (extra saturation .sameDayL007) := by decide
private def overnight := sample { item := .overnightOxygenSaturation } [.sleepBreathingSuspected]
example : verify overnight 100 (extra overnight .homeOxygenMaterialsOnly) := by decide
private def co2 := sample { item := .endTidalCO2 } [.intubatedOrTracheostomy, .ventilator]
example : verify co2 100 (extra co2 .sameDayL007) := by decide

private def arterial := sample { item := .invasiveArterialPressure, durationMinutes := 61 } [.arterialCatheter]
example : verify arterial 260 { arterial with separate := [.catheterInsertion] } := by decide
private def noninvasive := sample { item := .noninvasiveContinuousBloodPressure } [.anesthesiaTonometry]
example : verify noninvasive 100 (extra noninvasive .bothPressureMethodsSameDay) := by decide
private def abpm := sample { item := .ambulatoryBloodPressure } [.abpmGuideline]
example : verify abpm 200 { abpm with claimsCalendarMonth := 1 } := by decide
private def tilt := sample { item := .headUpTilt, facilityStandardNotified := true }
  [.sustainedTilt, .continuousPressurePulseSymptoms, .physician, .unexplainedSyncope,
   .suspectedNeurallyMediated, .indicatorsCharted]
example : verify tilt 1030 { tilt with registration := some ⟨.clinic,true,true,false⟩ } := by decide
private def central := sample { item := .centralVenousPressure, pressureMeasurementCount := 5 }
example : verify central 240 (extra central .separatePunctureCare) := by decide
private def cranial := sample { item := .intracranialPressure, durationMinutes := 181 }
example : verify cranial 960 (extra cranial .separatePunctureMaterials) := by decide
private def deep := sample { item := .deepBodyTemperature }
example : verify deep 100 (extra deep .rectalOrBladderTemperature) := by decide
private def surface := sample { item := .peripheralCirculationTemperature }
example : verify surface 100 (extra surface .bothTemperaturesSameDay) := by decide
private def pulmonary := sample { item := .pulmonaryArteryPressure, durationMinutes := 121, balloonPulmonaryCatheterInserted := true, catheterInsertionStartDay := true }
  [.continuousWedgePressure, .rightHeartRoute]
example : verify pulmonary 1870 (extra pulmonary .seriesAdditionClaimed) := by decide
private def pancreas := sample { item := .artificialPancreas, facilityStandardNotified := true }
  [.diabetesTreatmentPurpose, .continuousDoubleLumen, .physicianFindsControlDifficult, .nephropathyDialysis]
example : verify pancreas 5000 (extra pancreas .separateSameDayGlucose) := by decide
private def glucose := sample { item := .subcutaneousGlucose, facilityStandardNotified := true, glucoseClaimsInSixMonthPeriod := 1 }
  [.diabetesTreatmentPurpose, .subcutaneousElectrode, .categoryListed, .typeOneProfileNeeded]
example : verify glucose 700
    (change glucose fun c => { c with glucoseClaimsInSixMonthPeriod := 2 }) := by decide
private def esophagus := sample { item := .esophagealPressure }
example : verify esophagus 936 (change esophagus fun c => { c with performed := false }) := by decide
private def rectal : Facts :=
  { sample { item := .anorectalFunction, anorectalItemCount := 2 }
      [.anorectalDisease, .anorectalEquipment] with anorectal := [0,1] }
example : verify rectal 1200 { rectal with anorectal := [0,0] } := by decide
private def reflux := sample { item := .gastrointestinalPH24Hours }
  [.refluxDiagnosisAndTreatmentSelection, .approximatelyDayContinuous, .multichannelImpedance]
example : verify reflux 3000 (extra reflux .sameRecordingClaimed) := by decide

end Sanri.CaseStudies.Monitoring
