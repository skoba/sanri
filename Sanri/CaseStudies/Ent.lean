import Sanri.EntOutpatient

namespace Sanri.MedicalFee.Ent.Examples

private def sample (t : Tariff) (es : List Evidence) : Facts :=
  ⟨t, .sixOrOlder, es, some ⟨.clinic, true, true, true⟩, [250,500,1000,2000,4000,8000],
    [], 30, 5, 0, 0, 4, [], [], []⟩

private def test (f boundary : Facts) (points : Nat) : Bool :=
  (resolve (some f)).any (fun a => a.any (·.totalTenths == points * 10)) &&
  resolve (some boundary) == some none && resolve none == none

private def air := sample .air [.soundproof, .jisDiagnostic]
private def aid := { sample .later [.aidSelected, .realEarSoundField, .postImplantOrExchange] with
  priorFittings := 2, priorMonth := 1 }
private def platform := { sample .platform [.swayDeviceAndDiagnosis, .allTrajectoryMetrics,
    .neededAfterStandard, .vector, .allVectorMetrics, .posturalLoads] with
  platform := [.sway, .leg], loadKinds := [1, 1, 2] }

example : test air { air with noisePhon := 31 } 110 := by decide
example : test aid { aid with priorMonth := 2 } 700 := by decide
example : resolve (some { aid with registration := none }) = none := by decide
example : resolve (some { aid with priorFittings := 0, priorMonth := 0 }) =
    some (some ⟨700,0,7000⟩) := by decide
example : test (sample .nasal [.withinThreeCalendarMonths, .operationNameDateOrPlan])
    (sample .nasal [.operationNameDateOrPlan]) 300 := by decide
example : test (sample .reflectance [.otoscopyAndMobility, .recorderInChart])
    (sample .reflectance [.otoscopyAndMobility]) 100 := by decide
example : test (sample .spontaneous []) (sample .spontaneous [.otherOaeInMonth]) 100 := by decide
example : test (sample .tube [.pressureTube, .airflowTube]) (sample .tube []) 450 := by decide
example : test (sample .cochlear []) (sample .cochlear [.splitSides]) 750 := by decide
example : test platform { platform with evidence := platform.evidence.erase .allVectorMetrics } 940 := by decide
example : resolve (some { sample .special [] with special := [.tracking, .tracking] }) = none := by decide
example : test (sample .dish [.dishElectrode]) { sample .dish [.dishElectrode] with leads := 3 } 400 := by decide
example : test (sample .acoustic [.speechDisorder, .pattern, .spectrum])
    (sample .acoustic [.speechDisorder]) 450 := by decide
example : test (sample .tonsil [.chronicTonsillitisProvocation]) (sample .tonsil []) 40 := by decide
example : test (sample .odor [.tt]) { sample .odor [.tt] with kinds := 4 } 450 := by decide
example : test (sample .taste [.filterDisc]) (sample .taste [.filterDisc, .priorSeries]) 300 := by decide

end Sanri.MedicalFee.Ent.Examples
