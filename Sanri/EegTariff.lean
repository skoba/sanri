import Sanri.EegJudgment

namespace Sanri.MedicalFee.Eeg
open EegJudgment (Exam)

inductive Tariff where
  | eeg | outside | intracranial | video1 | video2
  | somatic | visual | auditory | steady
  | preop | emergency | depression | spontaneous | otherMagnetic
  | portable | pressure | managed | attended | otherSleep | latency | wake
  deriving DecidableEq, Repr

structure Rate where
  division : String
  number : Nat
  branch : Nat
  points : Nat
  exam : Exam

def Tariff.rate : Tariff → Rate
  | .eeg => ⟨"D235", 0, 0, 720, .eeg⟩
  | .outside => ⟨"D235", 2, 0, 70, .eeg⟩
  | .intracranial => ⟨"D235-2", 0, 0, 500, .intracranial⟩
  | .video1 => ⟨"D235-3", 1, 0, 3500, .video⟩
  | .video2 => ⟨"D235-3", 2, 0, 900, .video⟩
  | .somatic => ⟨"D236", 1, 0, 850, .evoked⟩
  | .visual => ⟨"D236", 2, 0, 850, .evoked⟩
  | .auditory => ⟨"D236", 3, 0, 850, .evoked⟩
  | .steady => ⟨"D236", 4, 0, 1010, .evoked⟩
  | .preop => ⟨"D236-2", 1, 0, 670, .optical⟩
  | .emergency => ⟨"D236-2", 2, 1, 400, .optical⟩
  | .depression => ⟨"D236-2", 2, 2, 200, .optical⟩
  | .spontaneous => ⟨"D236-3", 1, 0, 17100, .magnetic⟩
  | .otherMagnetic => ⟨"D236-3", 2, 0, 5100, .magnetic⟩
  | .portable => ⟨"D237", 1, 0, 720, .sleep⟩
  | .pressure => ⟨"D237", 2, 0, 250, .sleep⟩
  | .managed => ⟨"D237", 3, 1, 4760, .sleep⟩
  | .attended => ⟨"D237", 3, 2, 3570, .sleep⟩
  | .otherSleep => ⟨"D237", 3, 3, 2000, .sleep⟩
  | .latency => ⟨"D237-2", 0, 0, 5000, .latency⟩
  | .wake => ⟨"D237-3", 0, 0, 5000, .wakefulness⟩

def activationPoints := 250

/-- D235通知(2)(3)の参照先の所定点数。判断料の対象には自動で加えない。 -/
def shortRecording (simultaneousLeads : Nat) :=
  if simultaneousLeads < 8 then Cardiorespiratory.waveformPoints simultaneousLeads else none

end Sanri.MedicalFee.Eeg
