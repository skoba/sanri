import Sanri.ClinicalOutpatient

namespace Sanri.MedicalFee.Clinical.Examples

private def sample (t : Tariff) (e : List Evidence := []) : Facts :=
  ⟨t, .sixOrOlder, e, [], 90, 0, 1, 0, 0, 15, 0, some ⟨.clinic,true,true,true⟩, some ⟨none,some .first⟩⟩

private def test (f bad : Facts) (p : Nat) : Bool :=
  (resolve (some f)).any (fun x => x.any (·.totalTenths == 10*p)) &&
    resolve (some bad) == some none && resolve none == none

private def prior (m : Nat) : Option PhysiologicalExaminations.PeriodRecord := do
  let d ← Sanri.History.Date.ofParts 2026 m 1
  return ⟨some d, some (.previous d)⟩

private def derm := { sample .derm [.pigmented,.diagnosis,.newOther,.necessary,.reason] with gaps := [3], periodRecord := prior 7 }
example : original.test derm = false := by decide
example : test derm { derm with gaps := [0], periodRecord := prior 10 } 72 := by decide

private def psychSample (t : Tariff) (es : List Evidence) :=
  sample t ([.standardized,.established,.onsite,.physician,.analyzed,.recorded,.listedForItem,.approx40] ++ es)
example : test (psychSample .development [.shortWais,.similarities,.symbolSearch])
    (psychSample .development [.shortWais,.similarities]) 80 := by decide
private def advanced := psychSample .personalityAdvanced []
example : test advanced { advanced with minutes := 89 } 450 := by decide
private def simple := psychSample .screening [.earlyDetection]
example : test { simple with gaps := [3], periodRecord := prior 7 } { simple with gaps := [2], periodRecord := prior 8 } 80 := by decide
example : test (psychSample .otherEasy [.coghealth,.examEligible])
    (psychSample .otherEasy [.coghealth]) 80 := by decide

example : test (sample .clearance [.liver,.icgEtc,.serialAfterLoad])
    (sample .clearance [.renal,.serialAfterLoad]) 150 := by decide
example : test { sample .inulin with gaps := [6], periodRecord := prior 4 } { sample .inulin with gaps := [5], periodRecord := prior 5 } 1280 := by decide
private def gh := { sample .gh [.applicableLoad] with gaps := [0], priorEndocrinePoints := 2800 }
example : test gh { gh with gaps := [0,0] } 800 := by decide
example : test (sample .detailed [.usual,.peptideBoth]) (sample .detailed [.usual]) 900 := by decide
example : test (sample .bile [.probePapilla,.bileStimulus,.fractions])
    (sample .bile [.probePapilla,.fractions]) 700 := by decide
example : test (sample .tubal) (sample .tubal [.splitSides]) 100 := by decide
private def pad := sample .pad [.incontinent,.motionPad,.quantified]
example : test pad { pad with gaps := [0], periodRecord := prior 10 } 100 := by decide
example : test { sample .late with sites := 22 } { sample .late with sites := 21 } 348 := by decide
example : test { sample .early with sites := 21 } { sample .early with sites := 0 } 336 := by decide
private def food := sample .food [.strongSuspicion,.tolerance,.writtenExplained,.delivered,.chartCopy,.guide2017]
example : test food { food with years := 16 } 1000 := by decide
example : resolve (some { food with gaps := [1,2,11] }) = none := by decide
example : resolve (some { food with registration := none }) = none := by decide
private def drug := sample .drug [.writtenExplained,.delivered,.chartCopy]
example : resolve (some drug) = some none := by decide
example : resolve (some { drug with gaps := [1] }) = some none := by decide
example : resolve (some { drug with registration := none }) = none := by decide

example : test (sample .volume) (sample .volume [.sameTracerMultiple]) 590 := by decide
example : test (sample .uptake [.judgmentThisMonth]) (sample .uptake [.priorSeries]) 365 := by decide
example : test (sample .judgment [.eligibleIsotopeExam]) (sample .judgment [.eligibleIsotopeExam,.judgmentThisMonth]) 110 := by decide
example : resolve (some { sample .volume with age := .newborn }) =
    some (some ⟨480,110,10700⟩) := by decide

example : nuclearItem (sample .volume) ⟨480,110,10700⟩ = some (.d292 960) := by rfl
private def uptake := { sample .uptake with age := .underThreeNonNewborn }
example : resolve (some uptake) = some (some ⟨365,110,7305⟩) := by decide
example : nuclearItem uptake ⟨365,110,7305⟩ = none := by rfl
example : resolve (some { derm with periodRecord := none }) = none := by decide
example : resolve (some { gh with priorEndocrinePoints := 3600 }) = some none := by decide

end Sanri.MedicalFee.Clinical.Examples
