import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.EegJudgment
open Sanri.Logic
open Cardiorespiratory.Outpatient (primary notice)
open UltrasoundMonitoring.Outpatient (Registration)

/-- 第3節脳波検査等。実施料は個別規則を別に確認した当日の検査分。 -/
inductive Exam where
  | eeg | intracranial | video | evoked | optical | magnetic | sleep | latency | wakefulness
  deriving DecidableEq

inductive Choice where
  | first | second | remoteFirst
  deriving DecidableEq

def points : Choice → Nat
  | .first | .remoteFirst => 350
  | .second => 180

structure Facts where
  exams : List (Exam × Nat)
  choice : Choice
  priorInpatient : Nat
  priorOutpatient : Nat
  firstDiagnosisDay : Bool
  yearsDiagnosing : Nat
  writtenToTreatingDoctor : Bool
  outsourced : Bool
  /-- 判断料1について、通常は自院、遠隔時は受信施設。 -/
  firstRegistration : Option Registration
  senderRemote : Option Registration
  receiverRemote : Option Registration
  receiverFullTime : Bool
  attached : Bool
  atSender : Bool
  receiverCostAddedToClaim : Bool

private def valid (r : Option Registration) :=
  r.any fun x => x.conforms && x.filed && x.validOnServiceDate

structure Amount where
  judgment : Nat
  total : Nat
  deriving DecidableEq

private def sum (f : Facts) := (f.exams.map Prod.snd).sum

structure Check where
  id : String
  source : SourceRef
  test : Facts → Bool

def Check.rule (c : Check) : Rule Facts Amount :=
  ⟨c.id, c.source, fun f _ => c.test f⟩

def checks : List Check := [
  ⟨"primary/D238/note/1", primary "PDF201頁 D238注1", fun f =>
    f.priorInpatient + f.priorOutpatient == 0⟩,
  ⟨"primary/D238/note/2", primary "PDF201頁 D238注2", fun f =>
    f.choice == .second || valid f.firstRegistration⟩,
  ⟨"primary/D238/note/3", primary "PDF201頁 D238注3", fun f =>
    f.choice != .remoteFirst || (valid f.senderRemote && valid f.receiverRemote &&
      valid f.firstRegistration && f.receiverFullTime && f.writtenToTreatingDoctor)⟩,
  ⟨"notice/ch2-part3-section3/general/1", notice "PDF404頁 第3節1", fun f =>
    f.priorInpatient == 0 && f.priorOutpatient == 0⟩,
  ⟨"notice/D238/paragraph/1", notice "PDF423頁 D238(1)", fun f =>
    f.choice == .second || (f.yearsDiagnosing >= 5 && f.writtenToTreatingDoctor &&
      f.firstDiagnosisDay && (!f.outsourced || f.choice == .remoteFirst))⟩,
  ⟨"notice/D238/paragraph/2", notice "PDF423頁 D238(2)", fun f =>
    f.choice != .remoteFirst || (f.yearsDiagnosing >= 5 && f.writtenToTreatingDoctor &&
      f.firstDiagnosisDay && f.attached)⟩,
  ⟨"notice/D238/paragraph/3", notice "PDF423–424頁 D238(3)", fun f =>
    f.choice != .remoteFirst || (f.atSender && f.exams.map Prod.fst == [.eeg] &&
      !f.receiverCostAddedToClaim)⟩]

def first : Rule Facts Amount :=
  ⟨"primary/D238/item/1", primary "PDF201頁 D238項1",
    fun f a => f.choice ≠ .second → a.judgment = 350⟩

def second : Rule Facts Amount :=
  ⟨"primary/D238/item/2", primary "PDF201頁 D238項2",
    fun f a => f.choice = .second → a.judgment = 180⟩

def general : Rule Facts Amount :=
  ⟨"primary/ch2-part3-section3-subsection4/general/unnumbered", primary "PDF200頁 脳波検査等通則",
    fun f a => f.exams ≠ [] ∧ a.total = sum f + a.judgment⟩

def rules := first :: second :: general :: checks.map Check.rule

def evaluate (f : Facts) : Option Amount :=
  if f.exams.isEmpty || !checks.all (fun c => c.test f) then none
  else some ⟨points f.choice, sum f + points f.choice⟩

theorem iff_evaluate (f : Facts) (a : Amount) :
    Satisfies rules f a ↔ evaluate f = some a := by
  have h : Satisfies (checks.map Check.rule) f a ↔ checks.all (fun c => c.test f) = true := by
    rw [List.all_eq_true]
    constructor
    · intro ha c hc
      exact ha c.rule (List.mem_map.mpr ⟨c, hc, rfl⟩)
    · intro ha r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact ha c hc
  rw [rules, satisfies_cons, satisfies_cons, satisfies_cons, h]
  cases a
  cases e : f.choice <;> simp [first, second, general, evaluate, e, points] <;>
    grind

theorem determines {f : Facts} {a : Amount} (h : evaluate f = some a) :
    DeterminesAt rules f := by
  exact ⟨⟨a, (iff_evaluate f a).mpr h⟩, fun x y hx hy =>
    Option.some.inj (((iff_evaluate f x).mp hx).symm.trans ((iff_evaluate f y).mp hy))⟩

/-- 外側の none は未確認、内側の none は判断料を含む候補の不成立。 -/
def resolve (input : Option Facts) : Option (Option Amount) := do
  let f ← input
  if (f.choice != .second && f.firstRegistration.isNone) ||
      (f.choice == .remoteFirst && (f.senderRemote.isNone || f.receiverRemote.isNone)) then none
  else some (evaluate f)

private def exampleRemote : Facts :=
  let r : Option Registration := some ⟨.clinic, true, true, true⟩
  ⟨[(.eeg, 123)], .remoteFirst, 0, 0, true, 5, true, true, r, r, r, true, true, true, false⟩

example : resolve (some exampleRemote) = some (some ⟨350, 473⟩) := by decide
example : resolve (some { exampleRemote with priorInpatient := 1 }) = some none := by decide
example : resolve (some { exampleRemote with receiverRemote := none }) = none := by decide
example : evaluate { exampleRemote with choice := .second, outsourced := false } =
    some ⟨180, 303⟩ := by decide

end Sanri.MedicalFee.EegJudgment
