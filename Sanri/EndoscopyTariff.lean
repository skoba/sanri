import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.Endoscopy

inductive Tariff where
  | joint
  | direct
  | nasal
  | influenza
  | olfactory
  | swallow
  | larynx
  | ear
  | jaw
  | bronchus
  | lavage
  | thorax
  | mediastinum
  | esophagus
  | stomach
  | biliary
  | smallBalloon | spiral | smallCapsule | smallOther
  | patency
  | rectum
  | anus
  | rectalFiber
  | pouch
  | sigmoid | transverse | ascending | colonCapsule
  | abdomen
  | abdominalFiber
  | culdo
  | flexible
  | rigid
  | ureter
  | pelvis
  | uterus
  | colpo
  | uterineFiber
  | breast
  | vessel
  | catheter
  deriving DecidableEq, Repr

structure Rate where
  division : String
  code : Nat
  number : Nat
  branch : Nat
  points : Nat
  page : String

def Tariff.rate : Tariff → Rate
  | .joint => ⟨"D295", 295, 0, 0, 912, "208"⟩
  | .direct => ⟨"D296", 296, 0, 0, 190, "208"⟩
  | .nasal => ⟨"D296-2", 296, 0, 0, 220, "208"⟩
  | .influenza => ⟨"D296-3", 296, 0, 0, 305, "208"⟩
  | .olfactory => ⟨"D298", 298, 0, 0, 600, "208"⟩
  | .swallow => ⟨"D298-2", 298, 0, 0, 720, "208"⟩
  | .larynx => ⟨"D299", 299, 0, 0, 600, "208"⟩
  | .ear => ⟨"D300", 300, 0, 0, 240, "208"⟩
  | .jaw => ⟨"D300-2", 300, 0, 0, 1000, "208"⟩
  | .bronchus => ⟨"D302", 302, 0, 0, 2500, "208"⟩
  | .lavage => ⟨"D302-2", 302, 0, 0, 320, "208"⟩
  | .thorax => ⟨"D303", 303, 0, 0, 7200, "208"⟩
  | .mediastinum => ⟨"D304", 304, 0, 0, 7000, "208"⟩
  | .esophagus => ⟨"D306", 306, 0, 0, 800, "208"⟩
  | .stomach => ⟨"D308", 308, 0, 0, 1140, "208"⟩
  | .biliary => ⟨"D309", 309, 0, 0, 4800, "208"⟩
  | .smallBalloon => ⟨"D310", 310, 1, 0, 6800, "208–209"⟩
  | .spiral => ⟨"D310", 310, 2, 0, 6800, "208–209"⟩
  | .smallCapsule => ⟨"D310", 310, 3, 0, 1700, "208–209"⟩
  | .smallOther => ⟨"D310", 310, 4, 0, 1700, "208–209"⟩
  | .patency => ⟨"D310-2", 310, 0, 0, 720, "209"⟩
  | .rectum => ⟨"D311", 311, 0, 0, 300, "209"⟩
  | .anus => ⟨"D311-2", 311, 0, 0, 200, "209"⟩
  | .rectalFiber => ⟨"D312", 312, 0, 0, 550, "209"⟩
  | .pouch => ⟨"D312-2", 312, 0, 0, 550, "209"⟩
  | .sigmoid => ⟨"D313", 313, 1, 1, 900, "209"⟩
  | .transverse => ⟨"D313", 313, 1, 2, 1350, "209"⟩
  | .ascending => ⟨"D313", 313, 1, 3, 1550, "209"⟩
  | .colonCapsule => ⟨"D313", 313, 2, 0, 1550, "209"⟩
  | .abdomen => ⟨"D314", 314, 0, 0, 2724, "209"⟩
  | .abdominalFiber => ⟨"D315", 315, 0, 0, 2160, "209"⟩
  | .culdo => ⟨"D316", 316, 0, 0, 400, "209"⟩
  | .flexible => ⟨"D317", 317, 0, 0, 950, "209"⟩
  | .rigid => ⟨"D317-2", 317, 0, 0, 890, "209"⟩
  | .ureter => ⟨"D318", 318, 0, 0, 1200, "209"⟩
  | .pelvis => ⟨"D319", 319, 0, 0, 2160, "209"⟩
  | .uterus => ⟨"D320", 320, 0, 0, 620, "209"⟩
  | .colpo => ⟨"D321", 321, 0, 0, 210, "209"⟩
  | .uterineFiber => ⟨"D322", 322, 0, 0, 800, "209"⟩
  | .breast => ⟨"D323", 323, 0, 0, 960, "209"⟩
  | .vessel => ⟨"D324", 324, 0, 0, 2040, "209"⟩
  | .catheter => ⟨"D325", 325, 0, 0, 3600, "209"⟩

end Sanri.MedicalFee.Endoscopy

namespace Sanri.MedicalFee.Endoscopy

inductive Extra where
  | emergency | lavage | ink | narrow | contrast | duct | placement | balloon | newborn | infant
  deriving DecidableEq, Repr

def Extra.points : Extra → Nat
  | .emergency | .lavage | .narrow => 200
  | .ink => 60
  | .contrast => 600
  | .duct => 3360
  | .placement => 260
  | .balloon => 450
  | .newborn => 10800
  | .infant => 3600

def ultrasound := 300
def outside := 70

end Sanri.MedicalFee.Endoscopy
