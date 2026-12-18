import Sanri.EegOutpatient

namespace Sanri.MedicalFee.Eeg.Examples

private def sample (t : Tariff) (es : List Evidence) : Facts :=
  ⟨t, es, 40, .sixOrOlder, some ⟨.clinic, true, true, true⟩, some ⟨.clinic, true, true, true⟩,
    8, false, 0, 1, 10, 0, 0, 0, 0, 0, 0, 1, 480, 8, 4, some ⟨none, some .first⟩⟩

private def eeg := sample .eeg [.sleepActivation, .drugActivation]
private def intra := { sample .intracranial [.refractory, .subduralOrDeep] with prior := 13 }
private def video := { sample .video1 [.refractory, .seizureTyping] with prior := 4 }
private def auditory := { sample .auditory [.stimulatedRecording, .analyzed, .mainWithinThree]
  with auditoryKinds := 2 }
private def optical := { sample .emergency [.approvedHemoglobinDevice, .depressiveSymptoms,
    .inHouseDesignatedDoctor, .organicExcludedByInHouseSpecialist, .treatedDepressionNeedsDifferential,
    .reasonRecorded, .rotatingOrPartner] with annualOutpatients := 10, fullRate := some ⟨.clinic, true, false, true⟩ }
private def magnetic := sample .otherMagnetic [.specifiedDifferential, .reasonRecorded, .resultSummaryRecorded]
private def sleep := sample .otherSleep [.strongSuspicionAll, .apneaDiagnosis, .sleepSignals,
  .airflow, .chestAndAbdomen, .continuousOxygen]
private def latency := sample .latency [.roughlyTwoHours, .suspectedNarcolepsyOrIdiopathic,
  .diagnosticAid, .guideline]
private def wake := sample .wake [.roughlyTwoHours, .hypersomnolenceSeverityOrEffect, .guideline]

private def test (f boundary : Facts) (points : Nat) : Bool :=
  (resolve (some f)).any (fun a => a.any (·.total == points)) &&
  resolve (some boundary) == some none && resolve none == none

example : test eeg { eeg with leads := 7 } 970 := by decide
example : shortRecording 7 = some 220 ∧ shortRecording 8 = none := by decide
example : test intra { intra with prior := 14 } 500 := by decide
example : test video { video with prior := 5 } 3500 := by decide
example : test auditory { auditory with evidence := .bothThreeFour :: auditory.evidence } 850 := by decide
example : test optical { optical with channels := 9 } 320 := by decide
example : test magnetic { magnetic with prior := 1 } 5100 := by decide
example : test sleep { sleep with continuousSleepMinutes := 479 } 2000 := by decide
example : test latency { latency with trials := 3 } 5000 := by decide
example : test wake { wake with priorMonthClaims := 1 } 5000 := by decide
example : resolve (some { intra with registration := none }) = none := by decide
example : resolve (some { video with registration := none }) = none := by decide
example : resolve (some { optical with fullRate := none }) = none := by decide
example : resolve (some { magnetic with registration := none }) = none := by decide
example : resolve (some { sleep with item := .managed, registration := none }) = none := by decide
example : resolve (some { sample .outside [.recordedElsewhere] with age := .newborn, years := 0 }) =
    some (some ⟨70, 0, 70, 70⟩) := by decide

private def judgment : EegJudgment.Facts :=
  ⟨[], .second, 0, 0, true, 0, false, false, none, none, none, false, false, false, false⟩
example : withJudgment (some eeg) judgment = some (some ⟨180, 1150⟩) := by decide
example : withJudgment (some eeg) { judgment with priorInpatient := 1 } = some none := by decide

private def pair : List Confirmed :=
  [⟨eeg, ⟨720,250,970,970⟩, by decide⟩, ⟨wake, ⟨5000,0,5000,5000⟩, by decide⟩]

example : combinedDay pair judgment = some (some ⟨180,6150⟩) := by decide
example : combinedDay [] judgment = some none := by decide
example : combinedDay pair { judgment with choice := .remoteFirst } = some none := by decide

end Sanri.MedicalFee.Eeg.Examples
