import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.Nerve

inductive Tariff where
  | muscle | induced | magnetic | singleFiber
  | threshold | neurological | sweat | sensory
  | tensilon | pupil | ischemia
  | bladder | urethra | flow | sphincter
  deriving DecidableEq, Repr

structure Rate where
  division : String
  number : Nat
  points : Nat

def Tariff.rate : Tariff → Rate
  | .muscle => ⟨"D239", 1, 384⟩
  | .induced => ⟨"D239", 2, 200⟩
  | .magnetic => ⟨"D239", 3, 800⟩
  | .singleFiber => ⟨"D239", 4, 1500⟩
  | .threshold => ⟨"D239-2", 0, 200⟩
  | .neurological => ⟨"D239-3", 0, 500⟩
  | .sweat => ⟨"D239-4", 0, 600⟩
  | .sensory => ⟨"D239-5", 0, 280⟩
  | .tensilon => ⟨"D240", 1, 130⟩
  | .pupil => ⟨"D240", 2, 130⟩
  | .ischemia => ⟨"D240", 3, 200⟩
  | .bladder => ⟨"D242", 1, 312⟩
  | .urethra => ⟨"D242", 2, 260⟩
  | .flow => ⟨"D242", 3, 205⟩
  | .sphincter => ⟨"D242", 4, 310⟩

inductive Judgment where
  | emg | other
  deriving DecidableEq, Repr

def Judgment.points : Judgment → Nat
  | .emg => 180
  | .other => 180

def extraNerve := 150

end Sanri.MedicalFee.Nerve
