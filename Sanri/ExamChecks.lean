import Sanri.Logic

namespace Sanri.MedicalFee
open Sanri.Logic

structure ExamCheck (F : Type) where
  id : String
  source : SourceRef
  test : F → Bool

namespace ExamCheck
variable {F A : Type}

def rule (c : ExamCheck F) : Rule F A :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

theorem all_iff (cs : List (ExamCheck F)) (f : F) (a : A) :
    Satisfies (cs.map rule) f a ↔ cs.all (·.test f) = true := by
  rw [List.all_eq_true]
  constructor
  · intro ha c hc
    exact ha c.rule (List.mem_map.mpr ⟨c, hc, rfl⟩)
  · intro ha r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact ha c hc

end ExamCheck
end Sanri.MedicalFee
