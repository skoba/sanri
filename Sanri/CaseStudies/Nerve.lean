import Sanri.NerveJudgment

namespace Sanri.MedicalFee.Nerve.Examples

private def sample (t : Tariff) (es : List Evidence) : Facts :=
  ⟨t, .sixOrOlder, es, some ⟨.clinic, true, true, true⟩, [], [], [], 0, 10, 0, 0, []⟩

private def muscle := { sample .muscle [] with
  sites := [.face .left, .face .right, .trunk .left false, .trunk .right true] }
private def induced := { sample .induced [] with
  nerves := [⟨1, .left, .motor⟩, ⟨1, .right, .motor⟩, ⟨1, .left, .sensory⟩, ⟨1, .left, .motor⟩] }
private def threshold := sample .threshold [.peripheralSeverityAndEffect, .stimulatedThreshold]
private def neurological := sample .neurological [.comprehensiveExamAndDiagnosis, .chart19,
  .dedicatedNeurologist, .doctorFiledAndCurrent, .explainedPatientAndFamily]
private def sweat := { sample .sweat [.sweatIndication, .iodineOrCapsule, .wholeBodyMapped,
  .effectAssessment, .directDoctor] with priorDiagnosis := 1 }
private def sensory := sample .sensory [.nerveInjuryRepairOrEntrapment, .trained,
  .quantitativeMonofilament, .followsManual]
private def pupil := sample .pupil [.hornerOrAdie]
private def bladder := { sample .bladder [.pressureFlow, .detrusorWithRectal] with additional := [.flow] }

private def test (f boundary : Facts) (points : Nat) : Bool :=
  (resolve (some f)).any (fun a => a.any (·.totalTenths == points * 10)) &&
  resolve (some boundary) == some none && resolve none == none

example : test muscle { muscle with sites := [] } 768 := by decide
example : test induced { induced with evidence := [.phrenicIndication] } 500 := by decide
example : extra { induced with nerves := (List.range 9).map (⟨·, .left, .motor⟩) } = 1050 := by decide
example : test threshold { threshold with priorSeries := 1 } 200 := by decide
example : test neurological { neurological with yearsDedicated := 9 } 500 := by decide
example : resolve (some { neurological with registration := none }) = none := by decide
example : test sweat { sweat with priorEffect := 1 } 600 := by decide
example : test sensory { sensory with evidence := sensory.evidence.erase .trained } 280 := by decide
example : test pupil { pupil with priorSeries := 1 } 130 := by decide
example : test bladder { bladder with additional := [.bladder] } 1317 := by decide
example : withJudgment (some ⟨threshold, true, [], []⟩) = some (some ⟨.emg, 180, 3800⟩) := by decide
example : withJudgment (some ⟨threshold, false, [], []⟩) = some (some ⟨.other, 180, 3800⟩) := by decide
example : withJudgment (some ⟨muscle, false, [.other], []⟩) = some none := by decide
example : withJudgment (some ⟨bladder, false, [], []⟩) = some none := by decide
example : withJudgment none = none := by decide

end Sanri.MedicalFee.Nerve.Examples
