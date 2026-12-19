import Sanri.CardiorespiratoryOutpatient

namespace Sanri.MedicalFee.Cardiorespiratory.Outpatient.Examples

/-! 一患者の合成入力。default はテストだけで用いる陰性・既往なしの確認済み記録。 -/
private def walk : Walk :=
  { (default : Walk) with
    oxygenTherapy := true, operator := .physician, minutes := 6, shuttleCourse := true
    saturationMonitored := true, physicianEvaluationAndPlan := true
    chartEvaluation := true, chartMeasurements := true, pastDatesInRemarks := true
    oxygenPlanInRemarks := true }

private def evidence : Evidence :=
  { (default : Evidence) with
    pulmonaryChoice := some .differentDayOrAbsent
    facility := ⟨some true, some true, some true, some true⟩, walk
    curveDrawnRecorded := true, leads := 12, unipolarLimbsAndChest := true
    exerciseOrDrug := true, recordMinutes := [480], portableLongRecording := true
    qualifyingCryptogenicStroke := true, causeInvestigation := true
    implantedContinuous := true, lethalArrhythmiaRisk := true
    ventilationBeforeAfter := true, simultaneousAnalysis := true
    abnormalOnlyRecordingCapable := true, recorderCapacityDays := 2
    includesBeforeSwitch := true, waveKind := .polygraph }

private def sample (i : Item) : Facts :=
  ⟨{ item := i, durationMinutes := 480, asthmaAssessmentOrTreatmentPurpose := true
     simultaneousRecordings := [[.other 1, .other 2, .ecgAsPartOfWaveforms], [.other 3]] }, evidence⟩

private def amount (f : Facts) : Option Nat := do
  let .accepted a ← resolve (some f) | none
  return a.totalHundredths

private def rejected (f : Facts) : Bool := resolve (some f) == some .rejected

private def casesByDivision : List (Item × Nat) :=
  [(.lungVolumes,90), (.oscillationResistance,150), (.tracerWashout,135),
   (.diffusionCapacity,180), (.basalMetabolism,85), (.respiratoryJudgment,140),
   (.rightHeartCatheter,3600), (.bloodFlow,100), (.ecg12Lead,130), (.stressEcg12Lead,380),
   (.holter,1730), (.bodySurfaceEcg,1500), (.implantedEcg,1440), (.tWaveAlternans,1100),
   (.cycleCardiopulmonary,1600), (.asthmaExercise,800), (.timedWalking,200),
   (.shuttleWalking,200), (.realtimeEcg,600), (.portableEventRecorderEcg,500),
   (.phonocardiogram,150), (.waveforms,80), (.electrokymograph,260)]

set_option maxHeartbeats 4000000

example : casesByDivision.all (fun (i,p) => amount (sample i) == some (100*p)) = true := by
  decide +kernel

/-- 各区分とも当該患者の月内履歴が未確認なら入力を構成しない。 -/
private def withHistory (i : Item) (priorItems : Option (List Item)) : Option Decision :=
  resolve (priorItems.map fun xs => { sample i with e := { evidence with earlierOutpatient := xs } })

example : casesByDivision.all (fun (i,_) => (withHistory i none).isNone) = true := by decide

private def atAge (i : Item) (n : Nat) : Facts :=
  { sample i with c := { (sample i).c with completedYears := n } }

example : casesByDivision.all (fun (i,p) => amount (atAge i 6) == some (100*p)) = true := by
  decide +kernel

private def change (i : Item) (e : Evidence) : Facts := ⟨(sample i).c, e⟩

example : rejected (change .flowVolumeCurve { evidence with curveDrawnRecorded := false }) := by decide
example : rejected (change .functionalResidualCapacity
    { evidence with volumesAndWashoutSimultaneous := true }) := by decide
example : rejected (change .compliance { evidence with extras := [.compliancePart] }) := by decide
example : [Item.tracerWashout, .diffusionCapacity].all (fun i => rejected (change i
    { evidence with load := true, priorSamePhase := 1 })) := by decide
example : amount (change .basalMetabolism
    { evidence with gasYen := 201, basalNitrogenOxygenYen := 201 }) = some 8500 := by decide
example : amount (change .respiratoryJudgment { evidence with judgmentInpatient := true }) =
    some 0 := by decide
example : amount (atAge .rightHeartCatheter 3) = some 360000 := by decide
example : rejected (change .flapBloodFlow { evidence with priorPerFlap := 2 }) := by decide
example : [Item.ecg12Lead, .stressEcg12Lead].all (fun i =>
    rejected (change i { evidence with leads := 11 })) := by decide
example : amount (change .holter { evidence with recordMinutes := [239,240], unavoidableInterruption := true }) = some 144000 := by decide
example : amount (change .holter { evidence with recordMinutes := [10080] }) = some 205000 := by decide
example : amount (change .implantedEcg { evidence with recordMinutes := [31] }) = some 18000 := by decide
example : rejected (change .tWaveAlternans { evidence with lethalArrhythmiaRisk := false }) := by decide
example : amount (change .cycleCardiopulmonary
    { evidence with earlierInpatient := [.cycleCardiopulmonary] }) = some 144000 := by decide
example : rejected (change .asthmaExercise { evidence with ventilationBeforeAfter := false }) := by decide
example : [Item.timedWalking, .shuttleWalking].all (fun i => rejected (change i
    { evidence with walk := { walk with timedThisYear := 3, shuttleThisYear := 1 } })) := by decide
example : [Item.implantedEcg, .timedWalking, .shuttleWalking].all (fun i =>
    (resolve (some (change i { evidence with facility :=
      { evidence.facility with validOnServiceDate := none } }))).isNone) := by decide
example : rejected { sample .realtimeEcg with c := { item := .realtimeEcg, durationMinutes := 479 } } :=
    by decide
example : rejected (change .portableEventRecorderEcg { evidence with recorderCapacityDays := 1 }) := by decide
example : rejected (change .phonocardiogram
    { evidence with amylNitrite := true, priorSamePhase := 1, d500Linked := true }) := by decide
example : rejected (change .waveforms { evidence with load := true, priorLoadsBilled := 2, loadLimitBase := some 80 }) := by decide

-- 通知を欠く旧入力だけでは棄却できなかった例。
example : (assess (sample .realtimeEcg).c).isSome = true := by decide
example : (assess { item := .realtimeEcg, durationMinutes := 479 }).isSome = true := by decide
example : amount (change .bodySurfaceEcg { evidence with earlierInpatient := [.bodySurfaceEcg] }) =
    some 135000 := by decide
example : amount (change .electrokymograph { evidence with earlierOutpatient := [.electrokymograph] }) =
    some 23400 := by decide
example : amount (change .externalEcgDiagnosis
    { evidence with otherInstitutionTracing := true, diagnosisOnly := true, visitedForDisease := true
                    earlierOutpatient := [.externalEcgDiagnosis] }) = some 7000 := by decide
example : amount { atAge .ecg12Lead 2 with e := { evidence with earlierInpatient := [.ecg6Lead] } } =
    some 19900 := by decide
example : (assess { item := .ecg12Lead, completedYears := 2, priorExecutionsThisMonth := 1 }).map
    Assessment.unroundedHundredths = some 19890 := by decide
example : catheterExtras { intravascularUltrasound := true, principalAdditionClaimedThisMonth := true } =
    some 0 := by decide
example : resolve (some { sample .rightHeartCatheter with
    c := { item := .rightHeartCatheter, catheter :=
      { intravascularUltrasound := true, flowReserve := .ordinary } } }) = none := by decide
example : rejected (change .timedWalking
    { evidence with facility := { evidence.facility with filed := some false } }) := by decide
example : amount (change .implantedEcg
    { evidence with facility := { evidence.facility with filed := none } }) = some 144000 := by decide
example : amount (change .shuttleWalking
    { evidence with walk := { walk with timedThisYear := 3 } }) = some 20000 := by decide
example : amount (change .waveforms
    { evidence with load := true, priorLoadPoints := 80, loadLimitBase := some 80 }) = some 8000 := by decide
example : rejected (change .waveforms
    { evidence with load := true, priorLoadPoints := 81, loadLimitBase := some 80 }) := by decide

example : amount (change .rightHeartCatheter
    { evidence with pulmonaryChoice := some .rightPrincipal }) = some 360000 := by decide
example : rejected (change .rightHeartCatheter
    { evidence with pulmonaryChoice := some .pressurePrincipal }) := by decide
example : resolve (some (change .rightHeartCatheter
    { evidence with pulmonaryChoice := none })) = none := by decide
example : amount (change .leftHeartCatheter
    { evidence with pulmonaryChoice := none }) = some 400000 := by decide

private def nearInfrared (guideline : Bool) (branches : Nat) : Facts :=
  ⟨{ item := .rightHeartCatheter, catheter := { nearInfraredSpectroscopy := true } },
    { evidence with coronary :=
      { (default : Coronary) with
        acute := true, vesselCount := branches
        tvcNirsGuideline := guideline, guidelineFollowed := true } }⟩

example : amount (nearInfrared true 2) = some 400000 := by decide
example : rejected (nearInfrared false 2) := by decide
example : rejected (nearInfrared true 1) := by decide
example : amount (change .bloodFlow { evidence with electromagneticBloodFlow := true }) =
    some 10000 := by decide
example : amount (change .treadmillCardiopulmonary
    { evidence with cardiopulmonaryForRespiratoryDisease := true }) = some 160000 := by decide
example : rejected (change .lungVolumes { evidence with partOfExercise := true }) := by decide
example : amount { sample .lungVolumes with
    c := { item := .lungVolumes, sameDayCardiopulmonaryExercise := true } } = some 0 := by decide

end Sanri.MedicalFee.Cardiorespiratory.Outpatient.Examples
