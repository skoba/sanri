import Sanri.SpecimenSelectionInventory
import Lean

open Lean Sanri.MedicalFee.SpecimenGeneral8Connections
open Sanri.SpecimenNoticeGeneral8

private def modes {family : Family} (methods : List family.Method) : List Nat :=
  let group : ConfirmedGroup family := ⟨0, methods.zipIdx.map fun (method, id) => (id, method)⟩
  group.tests.map fun test => match test.mode with
    | .qualitative => 0
    | .semiquantitative => 1
    | .quantitative => 2

#eval IO.println (toJson [
  (Family.fecalHemoglobin.division, modes (family := .fecalHemoglobin) [.qualitative, .quantitative]),
  (Family.urineHcg.division, modes (family := .urineHcg) [.qualitative, .semiquantitative, .quantitative])
]).compress
