import Sanri.MonitoringOutpatient

namespace Sanri.MedicalFee.Clinical

inductive Tariff where
  | derm
  | development | developmentComplex | developmentAdvanced
  | personality | personalityComplex | personalityAdvanced
  | screening | otherEasy | cognitiveComplex | cognitiveAdvanced
  | clearance
  | inulin
  | gh | gonado | tsh | prl | acth | posterior | thyroid | parathyroid | mineral | glucocorticoid | gonad
  | glucose | detailed | glucagon
  | pfd | liverEtc | bile | gastric | secretin
  | tubal
  | pad
  | early | late
  | food
  | drug
  | volume | cells | absorption | hematopoiesis
  | uptake | renogram
  | judgment
  deriving DecidableEq, Repr

structure Rate where
  division : String
  code : Nat
  number : Nat
  branch : Nat
  points : Nat
  page : String

def Tariff.rate : Tariff → Rate
  | .derm => ⟨"D282-4", 282, 0, 0, 72, "205"⟩
  | .development => ⟨"D283", 283, 1, 0, 80, "205"⟩
  | .developmentComplex => ⟨"D283", 283, 2, 0, 280, "205"⟩
  | .developmentAdvanced => ⟨"D283", 283, 3, 0, 450, "205"⟩
  | .personality => ⟨"D284", 284, 1, 0, 80, "205"⟩
  | .personalityComplex => ⟨"D284", 284, 2, 0, 280, "205"⟩
  | .personalityAdvanced => ⟨"D284", 284, 3, 0, 450, "205"⟩
  | .screening => ⟨"D285", 285, 1, 1, 80, "205–206"⟩
  | .otherEasy => ⟨"D285", 285, 1, 2, 80, "205–206"⟩
  | .cognitiveComplex => ⟨"D285", 285, 2, 0, 280, "205–206"⟩
  | .cognitiveAdvanced => ⟨"D285", 285, 3, 0, 450, "205–206"⟩
  | .clearance => ⟨"D286", 286, 0, 0, 150, "206"⟩
  | .inulin => ⟨"D286-2", 286, 0, 0, 1280, "206"⟩
  | .gh => ⟨"D287", 287, 1, 1, 1200, "206"⟩
  | .gonado => ⟨"D287", 287, 1, 2, 1600, "206"⟩
  | .tsh => ⟨"D287", 287, 1, 3, 1200, "206"⟩
  | .prl => ⟨"D287", 287, 1, 4, 1200, "206"⟩
  | .acth => ⟨"D287", 287, 1, 5, 1200, "206"⟩
  | .posterior => ⟨"D287", 287, 2, 0, 1200, "206"⟩
  | .thyroid => ⟨"D287", 287, 3, 0, 1200, "206"⟩
  | .parathyroid => ⟨"D287", 287, 4, 0, 1200, "206"⟩
  | .mineral => ⟨"D287", 287, 5, 1, 1200, "206"⟩
  | .glucocorticoid => ⟨"D287", 287, 5, 2, 1200, "206"⟩
  | .gonad => ⟨"D287", 287, 6, 0, 1200, "206"⟩
  | .glucose => ⟨"D288", 288, 1, 0, 200, "206"⟩
  | .detailed => ⟨"D288", 288, 2, 0, 900, "206"⟩
  | .glucagon => ⟨"D288", 288, 2, 0, 900, "206"⟩
  | .pfd => ⟨"D289", 289, 1, 0, 100, "206"⟩
  | .liverEtc => ⟨"D289", 289, 2, 0, 100, "206"⟩
  | .bile => ⟨"D289", 289, 3, 0, 700, "206"⟩
  | .gastric => ⟨"D289", 289, 3, 0, 700, "206"⟩
  | .secretin => ⟨"D289", 289, 4, 0, 3000, "206"⟩
  | .tubal => ⟨"D290", 290, 0, 0, 100, "206"⟩
  | .pad => ⟨"D290-2", 290, 0, 0, 100, "206"⟩
  | .early => ⟨"D291", 291, 1, 0, 16, "207"⟩
  | .late => ⟨"D291", 291, 2, 0, 12, "207"⟩
  | .food => ⟨"D291-2", 291, 0, 0, 1000, "207"⟩
  | .drug => ⟨"D291-3", 291, 0, 0, 1000, "207"⟩
  | .volume => ⟨"D292", 292, 1, 0, 480, "207"⟩
  | .cells => ⟨"D292", 292, 2, 0, 800, "207"⟩
  | .absorption => ⟨"D292", 292, 3, 0, 1550, "207"⟩
  | .hematopoiesis => ⟨"D292", 292, 4, 0, 2600, "207"⟩
  | .uptake => ⟨"D293", 293, 1, 0, 365, "207"⟩
  | .renogram => ⟨"D293", 293, 2, 0, 575, "207"⟩
  | .judgment => ⟨"D294", 294, 0, 0, 110, "207"⟩

end Sanri.MedicalFee.Clinical
