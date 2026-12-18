import Sanri.SpecimenExaminationGeneral

namespace Sanri.MedicalFee.PhysiologicalExaminations
open Sanri.History SpecimenExaminationGeneral

/-- 部通知15。履歴の確認後に限り previous = none を初回と読む。 -/
structure PeriodRecord where
  previous : Option Date
  entry : Option Remarks

def PeriodRecord.correct (r : PeriodRecord) : Bool :=
  match r.entry with
  | none => false
  | some .first => r.previous.isNone
  | some (.previous d) => r.previous == some d

theorem correct_iff (prior : Option Date) (entry : Remarks) :
    PeriodRecord.correct ⟨prior, some entry⟩ = true ↔ previousDate.holds (prior, true) entry := by
  cases entry <;> simp [PeriodRecord.correct, previousDate]

end Sanri.MedicalFee.PhysiologicalExaminations
