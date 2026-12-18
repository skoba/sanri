import Sanri.NerveOutpatient

namespace Sanri.MedicalFee.Nerve
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)

/-- D241を今回加える候補。既算定後の実施料は単独で検査する。 -/
structure Month where
  exam : Facts
  otherEmgThisMonth : Bool
  inpatient : List Judgment
  outpatient : List Judgment

structure Combined where
  choice : Judgment
  judgment : Nat
  totalTenths : Nat
  deriving DecidableEq

def emg (m : Month) := m.exam.item.rate.division == "D239"
def covered (m : Month) := m.exam.item.rate.division != "D242"
def chosen (m : Month) : Judgment :=
  if emg m || m.otherEmgThisMonth then .emg else .other

def general1 : Rule Month Combined :=
  ⟨"primary/ch2-part3-section3-subsection5/general/1", primary "PDF201頁 神経・筋通則1",
    fun m a => emg m → a.choice = .emg ∧
      a.totalTenths = (amount m.exam).totalTenths + 10 * a.judgment⟩

def general2 : Rule Month Combined :=
  ⟨"primary/ch2-part3-section3-subsection5/general/2", primary "PDF201頁 神経・筋通則2",
    fun m a => covered m ∧ (emg m = false →
      (m.otherEmgThisMonth = false → a.choice = .other) ∧
      a.totalTenths = (amount m.exam).totalTenths + 10 * a.judgment)⟩

def mixed : Rule Month Combined :=
  ⟨"notice/D241/paragraph/unnumbered", notice "PDF425頁 D241",
    fun m a => emg m = false → m.otherEmgThisMonth → a.choice = .emg⟩

def monthly : Rule Month Combined :=
  ⟨"primary/D241/note/unnumbered/1", primary "PDF202頁 D241注",
    fun m a => a.choice ∉ m.outpatient⟩

def exclusive : Rule Month Combined :=
  ⟨"primary/D241/note/unnumbered/1", primary "PDF202頁 D241注ただし書",
    fun m a => (∀ j ∈ m.outpatient, j = a.choice) ∧ (∀ j ∈ m.inpatient, j = a.choice)⟩

def across : Rule Month Combined :=
  ⟨"notice/ch2-part3-section3/general/1", notice "PDF404頁 第3節1",
    fun m a => a.choice ∉ m.inpatient⟩

def price (j : Judgment) : Rule Month Combined :=
  let path := "D241/item/" ++ (if j == .emg then "1" else "2")
  ⟨"primary/" ++ path, primary ("PDF201頁 " ++ path),
    fun _ a => a.choice = j → a.judgment = j.points⟩

def judgmentRules := [general1, general2, mixed, monthly, exclusive, across, price .emg, price .other]

def combined (m : Month) : Combined :=
  ⟨chosen m, (chosen m).points, (amount m.exam).totalTenths + 10 * (chosen m).points⟩

theorem iff_combined (m : Month) (a : Combined) :
    Satisfies judgmentRules m a ↔ covered m ∧ m.outpatient = [] ∧ m.inpatient = [] ∧
      a = combined m := by
  simp only [judgmentRules, satisfies_cons, general1, general2, mixed, monthly, exclusive,
    across, price]
  cases a
  simp [Satisfies, combined, chosen]
  cases ho : m.outpatient <;> cases hi : m.inpatient <;> simp
  · cases he : emg m <;> cases hm : m.otherEmgThisMonth <;> simp <;> grind
  all_goals grind

theorem determinesCombined {m : Month} {x : Amount} (h : evaluate m.exam = some x)
    (hc : covered m) (ho : m.outpatient = []) (hi : m.inpatient = []) :
    DeterminesAt (rules m.exam.item) m.exam ∧ DeterminesAt judgmentRules m ∧
      (combined m).totalTenths = x.totalTenths + 10 * (chosen m).points := by
  have hx : amount m.exam = x := by unfold evaluate at h; split at h <;> simp_all
  refine ⟨determines h, ⟨⟨combined m, (iff_combined _ _).mpr ⟨hc, ho, hi, rfl⟩⟩, ?_⟩, ?_⟩
  · intro a b ha hb
    exact ((iff_combined _ _).mp ha).2.2.2.trans ((iff_combined _ _).mp hb).2.2.2.symm
  · simp [combined, hx]

def withJudgment (input : Option Month) : Option (Option Combined) := do
  let m ← input
  let a ← resolve (some m.exam)
  if a.isSome && covered m && m.outpatient.isEmpty && m.inpatient.isEmpty then
    return some (combined m)
  return none

end Sanri.MedicalFee.Nerve
