import Sanri.EyeOutpatient

namespace Sanri.MedicalFee.Eye.Examples

private def sample (t : Tariff) (es : List Evidence) : Facts :=
  ⟨t, .left, 42, .sixOrOlder, es, some ⟨.clinic, true, true, true⟩,
    some 1, 1, 2, 0, 0, 0, 0, 1, 1, .unused, 200, some ⟨none, some .first⟩⟩

private def test (f boundary : Facts) (points : Nat) : Bool :=
  (resolve (some f)).any (fun a => a.any (·.totalHundredths == points * 100)) &&
  resolve (some boundary) == some none && resolve none == none

private def without (t : Tariff) (e : Evidence) (points : Nat) :=
  test (sample t [e]) (sample t []) points
private def blocked (t : Tariff) (e : Evidence) (points : Nat) :=
  test (sample t []) (sample t [e]) points

private def vitreous := sample .vitreous [.vitreousIndication, .dilated, .slitSpecialLensAndAllRegions]
private def photo := { sample .fluorescence [.wide, .vascularIndication] with film := .instant 200 }
private def slit := sample .slitBoth [.dilated, .anteriorMediaRetina]
private def multi := sample .multifocal [.ergInsufficient, .retinalSurgery]
private def macular := sample .macular [.ergInsufficient, .dystrophyDiagnosis, .layerAnalysis]
private def child := { sample .childRefraction [.subjectiveOrObjective, .correctedPerformed,
  .diagnosed, .drugBeforeAfter, .bothCorrected] with years := 5, age := .threeToUnderSix }
private def low := sample .lowVision [.statutoryImpairment, .residualVisionAidAndGuidance,
  .trainedDoctorExamAndJudgment]
private def leak := sample .leakage [.afterFiltration, .lessThanYear, .strongLeakSuspicion, .experiencedDoctor]
private def pl := { sample .preferential [.chartSummary, .plDevice] with years := 3, age := .threeToUnderSix }
private def lens := sample .contact1 [.contactPurpose]

example : without .fundus .ophthalmoscope 56 := by decide
example : test vitreous { vitreous with priorMonth := 1 } 150 := by decide
example : test photo { photo with evidence := [.wide] } 516 := by decide
example : blocked .retina3d .ordinaryCameraCharged 190 := by decide
example : blocked .angiography .cameraCharged 400 := by decide
example : test slit { slit with evidence := .withOtherSlit :: slit.evidence } 110 := by decide
example : without .erg .opaqueNoFundus 230 := by decide
example : test multi { multi with priorPhase := 1 } 600 := by decide
example : test macular { macular with priorYear := 1 } 800 := by decide
example : resolve (some { macular with registration := none }) = none := by decide
example : resolve (some { macular with priorYear := 1, evidence := .repeatReason :: macular.evidence }) =
    none := by decide
example : without .perimeter .centralOrPeripheral 38 := by decide
example : test { sample .kinetic [] with eyes := .both } (sample .kinetic [.extraRegionCharge]) 390 := by decide
example : resolve (some { child with periodRecord := none }) = none := by decide
example : resolve (some { child with periodRecord := some ⟨none, none⟩ }) = some none := by decide
example : test child { child with years := 6, age := .sixOrOlder } 208 := by decide
example : test (sample .accommodation [.accommodationMeasured, .loadBeforeAfter])
    (sample .accommodation [.loadBeforeAfter]) 140 := by decide
example : blocked .corrected .glasses 69 := by decide
example : without .contrast .mtfCataractK282 207 := by decide
example : test (sample .pressure [.tonometry, .pressureLoad, .aqueousDynamics])
    (sample .pressure [.pressureLoad]) 137 := by decide
example : blocked .curvature .shapeSameMonth 84 := by decide
example : test (sample .shape [.cataractSurgery])
    { sample .shape [.cataractSurgery] with astigmatismHundredths := 199 } 105 := by decide
example : without .light .adaptometer 42 := by decide
example : blocked .color .screeningOnly 48 := by decide
example : without .muscles .specifiedMotility 48 := by decide
example : blocked .protrusion .splitSides 38 := by decide
example : without .axis .noncontact 150 := by decide
example : test low { low with priorMonth := 1 } 250 := by decide
example : resolve (some { low with registration := none }) = none := by decide
example : blocked .sensitivity .contactPurpose 38 := by decide
example : without .binocular .singleVision 48 := by decide
example : without .slitFront .anteriorMedia 48 := by decide
example : without .angle .gonioscopeIndication 38 := by decide
example : without .front3d .frontIndication 265 := by decide
example : blocked .compression .contactPurpose 76 := by decide
example : test leak { leak with evidence := leak.evidence.erase .lessThanYear } 149 := by decide
example : without .tears .schirmerOrEquivalent 38 := by decide
example : blocked .duct .sameDayK202 640 := by decide
example : blocked .eog .withEng 280 := by decide
example : without .endothelium .keratoconusOrBullous 160 := by decide
example : without .laser .inflammationLaserProteinAndCells 160 := by decide
example : without .pupil .pupilIndication 160 := by decide
example : without .flicker .opticNerveDiagnosis 38 := by decide
example : test pl { pl with years := 4 } 100 := by decide
example : test lens { lens with evidence := [.contactPurpose, .nightFee] } 200 := by decide
example : resolve (some { lens with registeredClass := none }) = none := by decide
example : resolve (some { lens with evidence := [.contactPurpose, .planoTreatment] }) = none := by decide
private def myopia := { sample .fundus [.myopiaDrug, .startRecorded, .ophthalmoscope] with
  priorMyopiaVisits := 1, visitKinds := 2, simultaneousKinds := 2 }
example : test myopia { myopia with priorMyopiaVisits := 2 } 56 := by decide
example : resolve (some { myopia with visitKinds := 3 }) = none := by decide
example : resolve (some { sample .analog [] with film := .regular 21 2 }) =
    some (some ⟨54,0,23,5630⟩) := by decide

end Sanri.MedicalFee.Eye.Examples
