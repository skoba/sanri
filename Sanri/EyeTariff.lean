import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.Eye

inductive Tariff where
  | fundus | vitreous | analog | digital | fluorescence | autoFluorescence | retina3d | angiography
  | slitBoth | erg | multifocal | macular | fullField | perimeter | kinetic | staticField
  | childRefraction | refraction | accommodation | prescription | corrected | contrast | pressure
  | curvature | shape | light | anomaly | color | muscles | protrusion | axis | lowVision
  | sensitivity | binocular | slitFront | angle | front3d | compression | leakage
  | tears | duct | eog | endothelium | laser | pupil | flicker | preferential | card
  | contact1 | contact2 | contact3 | contact4
  deriving DecidableEq, Repr

structure Rate where
  division : String
  number : Nat
  branch : Nat
  points : Nat

def Tariff.rate : Tariff → Rate
  | .fundus => ⟨"D255", 0, 0, 56⟩
  | .vitreous => ⟨"D255-2", 0, 0, 150⟩
  | .analog => ⟨"D256", 1, 1, 54⟩
  | .digital => ⟨"D256", 1, 2, 58⟩
  | .fluorescence => ⟨"D256", 2, 0, 400⟩
  | .autoFluorescence => ⟨"D256", 3, 0, 510⟩
  | .retina3d => ⟨"D256-2", 0, 0, 190⟩
  | .angiography => ⟨"D256-3", 0, 0, 400⟩
  | .slitBoth => ⟨"D257", 0, 0, 110⟩
  | .erg => ⟨"D258", 0, 0, 230⟩
  | .multifocal => ⟨"D258-2", 0, 0, 600⟩
  | .macular | .fullField => ⟨"D258-3", 0, 0, 800⟩
  | .perimeter => ⟨"D259", 0, 0, 38⟩
  | .kinetic => ⟨"D260", 1, 0, 195⟩
  | .staticField => ⟨"D260", 2, 0, 290⟩
  | .childRefraction => ⟨"D261", 1, 0, 69⟩
  | .refraction => ⟨"D261", 2, 0, 69⟩
  | .accommodation => ⟨"D262", 0, 0, 70⟩
  | .prescription => ⟨"D263", 1, 0, 69⟩
  | .corrected => ⟨"D263", 2, 0, 69⟩
  | .contrast => ⟨"D263-2", 0, 0, 207⟩
  | .pressure => ⟨"D264", 0, 0, 82⟩
  | .curvature => ⟨"D265", 0, 0, 84⟩
  | .shape => ⟨"D265-2", 0, 0, 105⟩
  | .light => ⟨"D266", 0, 0, 42⟩
  | .anomaly => ⟨"D267", 1, 0, 70⟩
  | .color => ⟨"D267", 2, 0, 48⟩
  | .muscles => ⟨"D268", 0, 0, 48⟩
  | .protrusion => ⟨"D269", 0, 0, 38⟩
  | .axis => ⟨"D269-2", 0, 0, 150⟩
  | .lowVision => ⟨"D270-2", 0, 0, 250⟩
  | .sensitivity => ⟨"D271", 0, 0, 38⟩
  | .binocular => ⟨"D272", 0, 0, 48⟩
  | .slitFront => ⟨"D273", 0, 0, 48⟩
  | .angle => ⟨"D274", 0, 0, 38⟩
  | .front3d => ⟨"D274-2", 0, 0, 265⟩
  | .compression => ⟨"D275", 0, 0, 76⟩
  | .leakage => ⟨"D275-2", 0, 0, 149⟩
  | .tears => ⟨"D277", 0, 0, 38⟩
  | .duct => ⟨"D277-2", 0, 0, 640⟩
  | .eog => ⟨"D278", 0, 0, 280⟩
  | .endothelium => ⟨"D279", 0, 0, 160⟩
  | .laser => ⟨"D280", 0, 0, 160⟩
  | .pupil => ⟨"D281", 0, 0, 160⟩
  | .flicker => ⟨"D282", 0, 0, 38⟩
  | .preferential => ⟨"D282-2", 1, 0, 100⟩
  | .card => ⟨"D282-2", 2, 0, 60⟩
  | .contact1 => ⟨"D282-3", 1, 0, 200⟩
  | .contact2 => ⟨"D282-3", 2, 0, 180⟩
  | .contact3 => ⟨"D282-3", 3, 0, 56⟩
  | .contact4 => ⟨"D282-3", 4, 0, 50⟩

def widePoints := 100
def childPoints := 35
def loadPoints := 55

end Sanri.MedicalFee.Eye
