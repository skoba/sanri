import Sanri.EndoscopyOutpatient

namespace Sanri.MedicalFee.Endoscopy.Examples

private def sample (t : Tariff) (es : List Evidence := []) (xs : List Extra := []) : Facts :=
  ⟨t,.sixOrOlder,40,.disinfected :: es, if unilateral t then [.left] else [],
    [],[],0,0,xs,.ordinary,0,0,0,0,some ⟨5,true,true,true⟩,160,false,false,false⟩

private def test (f bad : Facts) (p : Nat) : Bool :=
  (resolve (some f)).any (fun x => x.any (·.totalTenths == p * 10)) &&
    resolve (some bad) == some none && resolve none == none

private def ordinary (t : Tariff) (p : Nat) :=
  test (sample t) (sample t [.simultaneousProcedure]) p

example : test { sample .joint with sides := [.left,.right] }
    { sample .joint with sides := [.left,.left] } 1824 := by decide
example : ordinary .direct 190 := by decide
example : test (sample .nasal) (sample .nasal [.withD298]) 220 := by decide

private def flu := { sample .influenza [.approvedFluAnalysis,.fluDiagnosis,.emergency,
    .physicianUrgent,.a000Time] [.emergency] with onsetMinutes := 2880, years := 6 }
example : test flu { flu with onsetMinutes := 2881 } 505 := by decide
example : resolve (some { flu with evidence := .covidAnalysisFee :: flu.evidence }) = some none := by decide
example : test (sample .olfactory [.wholeRegion]) (sample .olfactory [.wholeRegion,.priorSeries]) 600 := by decide
example : test (sample .swallow [.swallowImpaired,.coloredWaterDirect,.threeIndicators])
    (sample .swallow [.swallowImpaired,.coloredWaterDirect]) 720 := by decide
example : test (sample .larynx) (sample .larynx [.multipleEnt]) 600 := by decide
example : ordinary .ear 240 := by decide
example : test (sample .jaw) { sample .jaw with sides := [] } 1000 := by decide
example : test (sample .bronchus [.simultaneousLavage,.diagnosticFluid] [.lavage])
    (sample .bronchus [.simultaneousLavage] [.lavage]) 2700 := by decide
example : test (sample .lavage [.catheterNoScope,.ventilator,.bilateralDiffuse,.pneumoniaCulture])
    (sample .lavage [.ventilator,.bilateralDiffuse,.pneumoniaCulture]) 320 := by decide
example : ordinary .thorax 7200 := by decide
example : test (sample .mediastinum [.thoracicIndication]) (sample .mediastinum) 7000 := by decide
example : test (sample .esophagus [.iodine,.superficialCancer] [.ink])
    (sample .esophagus [.iodine,.superficialCancer,.dyeFee] [.ink]) 860 := by decide

private def timedScope := { sample .stomach [.emergency,.a000Time,.promptAfterEssentialTests,
    .qualifyingStart,.magnifying,.narrow,.ultrasound,.photo] [.narrow] with
    years := 4, age := .threeToUnderSix, priorIn := [.stomach],
    elapsedMinutes := 480, window := .afterHours, filmYen := 37 }
example : resolve (some timedScope) = some (some ⟨12060,4820,4820,3000,37⟩) := by decide
example : resolve (some { timedScope with elapsedMinutes := 481 }) = some none := by decide
example : resolve none = none := by decide
example : ordinary .biliary 4800 := by decide
example : test (sample .spiral [.poweredFin,.multipleSmall,.capsuleThenConfirmOrTreat])
    (sample .spiral [.poweredFin,.multipleSmall]) 6800 := by decide
private def capsule := sample .smallCapsule [.approvedIndication,.symptoms,.insertionAid,
  .cannotSwallowOrRetained,.approvedOrCertified,.oralDuodenal,.placementGuide] [.placement]
example : test capsule { capsule with team := some ⟨4,true,true,true⟩ } 1960 := by decide
example : resolve (some { capsule with team := none }) = none := by decide
example : test (sample .patency [.stenosis,.matchingContrastBeforeCapsule])
    (sample .patency [.stenosis,.matchingContrastBeforeCapsule,.priorSeries]) 720 := by decide
example : test (sample .rectum [.brushSmear,.n004]) (sample .rectum [.anusOnly]) 300 := by decide
example : test (sample .anus) (sample .anus [.simultaneousRectal]) 200 := by decide
example : test (sample .rectalFiber [.dye] [.ink]) (sample .rectalFiber [.dye,.dyeFee] [.ink]) 610 := by decide
example : ordinary .pouch 550 := by decide
private def colon := sample .colonCapsule [.needed,.physicalDifficulty,.hypertension3,.difficultyReason,.symptoms]
example : test colon { colon with systolic := 159 } 1550 := by decide
example : resolve (some { sample .ascending [.balloon,.needed,.failedCecum,.symptoms] [.balloon]
    with priorOut := [.sigmoid] }) = some (some ⟨18000,0,0,0,0⟩) := by decide
example : test (sample .abdomen) (sample .abdomen [.insufflationFee]) 2724 := by decide
example : test (sample .abdominalFiber) (sample .abdominalFiber [.simultaneousAbdominal]) 2160 := by decide
example : ordinary .culdo 400 := by decide
example : test (sample .flexible [.soft,.narrow,.cis,.treatmentPlan] [.narrow])
    (sample .flexible [.soft,.narrow,.cis] [.narrow]) 1150 := by decide
example : test (sample .rigid [.hard]) (sample .rigid [.hard,.onlyOneOrgan]) 890 := by decide
example : test (sample .ureter [.fiberSearch]) (sample .ureter [.fiberSearch,.splitSides]) 1200 := by decide
example : test (sample .pelvis) (sample .pelvis [.splitToPelvis]) 2160 := by decide
example : test (sample .uterus) (sample .uterus [.bleedingPerfusion,.infusionFee]) 620 := by decide
example : ordinary .colpo 210 := by decide
example : ordinary .uterineFiber 800 := by decide
example : ordinary .breast 960 := by decide
example : test (sample .vessel) { sample .vessel with priorVesselClaims := 1 } 2040 := by decide
private def baby := { sample .catheter [] [.newborn] with age := .newborn, years := 0 }
example : test baby { baby with extras := [] } 14400 := by decide
example : resolve (some { sample .catheter with age := .threeToUnderSix, years := 3 }) =
    some (some ⟨36000,14400,0,0,0⟩) := by decide

example : diagnose (some ⟨true,true,true,false⟩) = some (some 70) := by decide
example : diagnose (some ⟨false,true,true,false⟩) = some none := by decide
example : diagnose none = none := by decide

-- 通則2の列挙外の枝。親番号のみを渡すと加算対象が広がる。
private def child (t : Tariff) := { sample t with years := 5, age := .threeToUnderSix }
example : ageRate (child .pouch) = 0 ∧
    PhysiologicalExaminations.additionRate .threeToUnderSix 312 .ordinary = 4 := by decide
example : ageRate (child .patency) = 0 ∧ ageRate (child .rigid) = 0 := by decide
example : resolve (some { timedScope with window := .holiday }) =
    some (some ⟨12060,4820,9650,3000,37⟩) := by decide
example : resolve (some { timedScope with window := .midnight, evidence := .convenience :: timedScope.evidence }) = some none := by decide
example : resolve (some { timedScope with window := .special, evidence := .specialFacilityAndTime :: timedScope.evidence }) =
    some (some ⟨12060,4820,4820,3000,37⟩) := by decide
example : resolve (some (sample .smallBalloon [.dye])) = none := by decide
example : resolve (some { colon with evidence := .failedCecum :: colon.evidence }) = none := by decide
example : resolve (some (sample .ear [.splitSides])) = some none := by decide
example : resolve (some (sample .stomach [.contrast,.duct] [.contrast,.duct])) =
    some (some ⟨51000,0,0,0,0⟩) := by decide

end Sanri.MedicalFee.Endoscopy.Examples
