import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.Ent

inductive Tariff where
  | pure | automatic | speech | listening | air | simple | retro | inner | tinnitus | middle
  | first | later | nasal | reflectance | impedance | tympanometry | reflex | play | spontaneous
  | evoked | tube | cochlear | standard | special | infrared | frenzel | dish | otherEng
  | platform | headImpulse | strobe | acoustic | voice | tonsil | odor | intravenous | taste
  deriving DecidableEq, Repr

structure Rate where
  division : String
  number : Nat
  branch : Nat
  points : Nat

def Tariff.rate : Tariff → Rate
  | .pure | .automatic => ⟨"D244", 1, 0, 350⟩
  | .speech | .listening => ⟨"D244", 2, 0, 350⟩
  | .air => ⟨"D244", 3, 1, 110⟩
  | .simple => ⟨"D244", 3, 2, 40⟩
  | .retro => ⟨"D244", 4, 0, 400⟩
  | .inner | .tinnitus => ⟨"D244", 5, 0, 400⟩
  | .middle => ⟨"D244", 6, 0, 150⟩
  | .first => ⟨"D244-2", 1, 0, 1300⟩
  | .later => ⟨"D244-2", 2, 0, 700⟩
  | .nasal => ⟨"D245", 0, 0, 300⟩
  | .reflectance => ⟨"D246", 0, 0, 100⟩
  | .impedance => ⟨"D247", 1, 0, 290⟩
  | .tympanometry => ⟨"D247", 2, 0, 340⟩
  | .reflex => ⟨"D247", 3, 0, 450⟩
  | .play => ⟨"D247", 4, 0, 500⟩
  | .spontaneous => ⟨"D247", 5, 1, 100⟩
  | .evoked => ⟨"D247", 5, 2, 300⟩
  | .tube => ⟨"D248", 0, 0, 450⟩
  | .cochlear => ⟨"D249", 0, 0, 750⟩
  | .standard => ⟨"D250", 1, 0, 20⟩
  | .special => ⟨"D250", 2, 0, 120⟩
  | .infrared => ⟨"D250", 3, 1, 300⟩
  | .frenzel => ⟨"D250", 3, 2, 140⟩
  | .dish => ⟨"D250", 4, 1, 400⟩
  | .otherEng => ⟨"D250", 4, 2, 260⟩
  | .platform => ⟨"D250", 5, 0, 250⟩
  | .headImpulse => ⟨"D250", 6, 0, 300⟩
  | .strobe => ⟨"D251", 1, 0, 450⟩
  | .acoustic => ⟨"D251", 2, 0, 450⟩
  | .voice => ⟨"D251", 3, 0, 450⟩
  | .tonsil => ⟨"D252", 0, 0, 40⟩
  | .odor => ⟨"D253", 1, 0, 450⟩
  | .intravenous => ⟨"D253", 2, 0, 45⟩
  | .taste => ⟨"D254", 0, 0, 300⟩

def vectorPoints := 200
def loadPoints := 120

end Sanri.MedicalFee.Ent
