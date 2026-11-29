import Sanri.SpecimenJudgmentRouting
import Sanri.GlycemicTests

namespace Sanri.MedicalFee.SpecimenRapidDesignation

/-- 令和8年告示第71号、PDF267〜271頁。D000とD002は区分単位。
同じ告示項の異種検査を区別するため、区分番号・項番だけからは判定しない。 -/
def morphology : List BloodMorphology.Item := [.esr, .completeBloodCount, .hemoglobinA1c]
def coagulation : List D006.Item := [.prothrombinTime, .fdpQual, .fdpSemi, .fdpQuant, .dDimer]
def chemistry : List BloodChemistry.Item :=
  [.totalBilirubin, .totalProtein, .albumin, .bun, .creatinine, .uricAcid,
    .alp, .cholinesterase, .gammaGT, .triglycerides, .sodium, .potassium, .calcium,
    .glucose, .ld, .ck, .hdlCholesterol, .totalCholesterol, .ast, .alt, .ldlCholesterol]
def endocrine : List D008.Item := [.tsh, .ft4, .ft3]
def marker : List D009.Item := [⟨1, 0⟩, ⟨2, 0⟩, ⟨8, 0⟩, ⟨8, 1⟩]

def fecal (i : UrineFecalTests.Fecal) : Option Bool :=
  if i == .hemoglobinQualitative then none else some (i == .hemoglobin)

def protein (i : D015.Item) : Option Bool :=
  if i == .crpQual then none else some (i == .crp)

def microscopy (i : D017.Item) : Bool := i == .otherMicroscopy

def glycemic : GlycemicTests.Item → Bool
  | .a1c | .glycatedAlbumin _ => true
  | .anhydroglucitol => false

/-- 別表に区分自体がない場合に限り、項目の枝を使わずに指定外とする。 -/
def listedDivision (major suffix : Nat) : Bool :=
  suffix == 0 && [0, 2, 3, 5, 6, 7, 8, 9, 15, 17].contains major

/-- 別表の各指定に対応する型。表の十号を区分順に保持する。
D007のグリコアルブミンは区分側の型まで対応し、日次点数経路は未接続。 -/
inductive Entry where
  | urine | sediment
  | fecal (item : UrineFecalTests.Fecal)
  | morphology (item : BloodMorphology.Item)
  | coagulation (item : D006.Item)
  | chemistry (item : BloodChemistry.Item)
  | glycatedAlbumin
  | endocrine (item : D008.Item)
  | marker (item : D009.Item)
  | protein (item : D015.Item)
  | microscopy (item : D017.Item)
  deriving DecidableEq

def table : List (List Entry) :=
  [[.urine], [.sediment], [.fecal .hemoglobin],
   morphology.map .morphology, coagulation.map .coagulation,
   chemistry.map .chemistry ++ [.glycatedAlbumin],
   endocrine.map .endocrine, marker.map .marker, [.protein .crp], [.microscopy .otherMicroscopy]]

def Entry.listed : Entry → Option Bool
  | .urine | .sediment => some true
  | .fecal i => SpecimenRapidDesignation.fecal i
  | .morphology i => some (SpecimenRapidDesignation.morphology.contains i)
  | .coagulation i => some (SpecimenRapidDesignation.coagulation.contains i)
  | .chemistry i => some (SpecimenRapidDesignation.chemistry.contains i.billingItem)
  | .glycatedAlbumin => some (glycemic (.glycatedAlbumin none))
  | .endocrine i => some (SpecimenRapidDesignation.endocrine.contains i)
  | .marker i => some (SpecimenRapidDesignation.marker.contains i)
  | .protein i => SpecimenRapidDesignation.protein i
  | .microscopy i => some (SpecimenRapidDesignation.microscopy i)

example : table.map List.length = [1, 1, 1, 3, 5, 22, 3, 4, 1, 1] ∧
    table.flatten.Nodup ∧ table.flatten.all (fun e => e.listed == some true) = true := by decide

example (method : Option GlycemicTests.AlbuminMethod) :
    glycemic (.glycatedAlbumin method) = true := rfl

example : fecal .hemoglobinQualitative = none ∧ protein .crpQual = none := by decide

end Sanri.MedicalFee.SpecimenRapidDesignation
