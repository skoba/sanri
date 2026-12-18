import Sanri.UltrasoundMonitoring

namespace Sanri.MedicalFee.UltrasoundMonitoring.Outpatient

/-- 本文197〜200頁。時間制は単位点数。枝は項内のモデル上の順番。 -/
structure Rate where
  division : String
  number : Nat
  branch : Nat
  points : Nat

inductive Tariff where
  | aMode
  | tomographyHomeVisit
  | tomographyThoracoabdominal
  | tomographyLegVessels
  | tomographyOther
  | transthoracicEcho
  | mMode
  | transesophagealEcho
  | fetalEcho
  | stressEcho
  | fetalDoppler
  | peripheralDoppler
  | continuousCerebralDoppler
  | mappingCerebralDoppler
  | intravascularUltrasound
  | liverStiffness
  | elastography
  | attenuation
  | thermography
  | residualUrineUltrasound
  | residualUrineCatheter
  | fluorescentLymphography
  | dexaLumbar
  | remsLumbar
  | mdSexa
  | boneUltrasound
  | laborShort
  | laborMiddle
  | laborLong
  | nonStressTest
  | monitorHour
  | monitorFirst
  | monitorSecond
  | monitorLater
  | compartmentPressure
  | gasHour
  | gasDay
  | transcutaneousOxygen
  | oxygenSaturation
  | overnightOxygenSaturation
  | endTidalCO2
  | arterialShort
  | arterialDay
  | noninvasiveContinuousBloodPressure
  | ambulatoryBloodPressure
  | headUpTilt
  | venousFew
  | venousMany
  | cranialHour
  | cranialDay
  | deepBodyTemperature
  | peripheralCirculationTemperature
  | pulmonaryHour
  | pulmonaryDay
  | artificialPancreas
  | subcutaneousGlucose
  | esophagealPressure
  | anorectalOne
  | anorectalMany
  | gastrointestinalPH24Hours
  deriving DecidableEq, Repr

def Tariff.rate : Tariff → Rate
  | .aMode => ⟨"D215", 1, 0, 150⟩
  | .tomographyHomeVisit => ⟨"D215", 2, 1, 400⟩
  | .tomographyThoracoabdominal => ⟨"D215", 2, 2, 530⟩
  | .tomographyLegVessels => ⟨"D215", 2, 3, 450⟩
  | .tomographyOther => ⟨"D215", 2, 4, 350⟩
  | .transthoracicEcho => ⟨"D215", 3, 1, 880⟩
  | .mMode => ⟨"D215", 3, 2, 500⟩
  | .transesophagealEcho => ⟨"D215", 3, 3, 1800⟩
  | .fetalEcho => ⟨"D215", 3, 4, 300⟩
  | .stressEcho => ⟨"D215", 3, 5, 2010⟩
  | .fetalDoppler => ⟨"D215", 4, 1, 20⟩
  | .peripheralDoppler => ⟨"D215", 4, 2, 20⟩
  | .continuousCerebralDoppler => ⟨"D215", 4, 3, 150⟩
  | .mappingCerebralDoppler => ⟨"D215", 4, 4, 400⟩
  | .intravascularUltrasound => ⟨"D215", 5, 0, 4290⟩
  | .liverStiffness => ⟨"D215-2", 0, 0, 200⟩
  | .elastography => ⟨"D215-3", 0, 0, 200⟩
  | .attenuation => ⟨"D215-4", 0, 0, 200⟩
  | .thermography => ⟨"D216", 0, 0, 200⟩
  | .residualUrineUltrasound => ⟨"D216-2", 1, 0, 55⟩
  | .residualUrineCatheter => ⟨"D216-2", 2, 0, 45⟩
  | .fluorescentLymphography => ⟨"D216-3", 0, 0, 500⟩
  | .dexaLumbar => ⟨"D217", 1, 0, 360⟩
  | .remsLumbar => ⟨"D217", 2, 0, 140⟩
  | .mdSexa => ⟨"D217", 3, 0, 140⟩
  | .boneUltrasound => ⟨"D217", 4, 0, 80⟩
  | .laborShort => ⟨"D218", 1, 0, 510⟩
  | .laborMiddle => ⟨"D218", 2, 0, 700⟩
  | .laborLong => ⟨"D218", 3, 0, 890⟩
  | .nonStressTest => ⟨"D219", 0, 0, 210⟩
  | .monitorHour => ⟨"D220", 1, 0, 50⟩
  | .monitorFirst => ⟨"D220", 2, 1, 150⟩
  | .monitorSecond => ⟨"D220", 2, 2, 130⟩
  | .monitorLater => ⟨"D220", 2, 3, 50⟩
  | .compartmentPressure => ⟨"D221-2", 0, 0, 620⟩
  | .gasHour => ⟨"D222", 1, 0, 100⟩
  | .gasDay => ⟨"D222", 2, 0, 630⟩
  | .transcutaneousOxygen => ⟨"D222-2", 0, 0, 100⟩
  | .oxygenSaturation => ⟨"D223", 0, 0, 35⟩
  | .overnightOxygenSaturation => ⟨"D223-2", 0, 0, 100⟩
  | .endTidalCO2 => ⟨"D224", 0, 0, 100⟩
  | .arterialShort => ⟨"D225", 1, 0, 130⟩
  | .arterialDay => ⟨"D225", 2, 0, 260⟩
  | .noninvasiveContinuousBloodPressure => ⟨"D225-2", 0, 0, 100⟩
  | .ambulatoryBloodPressure => ⟨"D225-3", 0, 0, 200⟩
  | .headUpTilt => ⟨"D225-4", 0, 0, 1030⟩
  | .venousFew => ⟨"D226", 1, 0, 120⟩
  | .venousMany => ⟨"D226", 2, 0, 240⟩
  | .cranialHour => ⟨"D227", 1, 0, 200⟩
  | .cranialDay => ⟨"D227", 2, 0, 960⟩
  | .deepBodyTemperature => ⟨"D228", 0, 0, 100⟩
  | .peripheralCirculationTemperature => ⟨"D229", 0, 0, 100⟩
  | .pulmonaryHour => ⟨"D230", 1, 0, 180⟩
  | .pulmonaryDay => ⟨"D230", 2, 0, 570⟩
  | .artificialPancreas => ⟨"D231", 0, 0, 5000⟩
  | .subcutaneousGlucose => ⟨"D231-2", 0, 0, 700⟩
  | .esophagealPressure => ⟨"D232", 0, 0, 936⟩
  | .anorectalOne => ⟨"D233", 1, 0, 800⟩
  | .anorectalMany => ⟨"D233", 2, 0, 1200⟩
  | .gastrointestinalPH24Hours => ⟨"D234", 0, 0, 3000⟩

def classify (c : Context) : Option Tariff :=
  match c.item with
  | .aMode => some .aMode
  | .tomographyHomeVisit => some .tomographyHomeVisit
  | .tomographyThoracoabdominal => some .tomographyThoracoabdominal
  | .tomographyLegVessels => some .tomographyLegVessels
  | .tomographyOther => some .tomographyOther
  | .transthoracicEcho => some .transthoracicEcho
  | .mMode => some .mMode
  | .transesophagealEcho => some .transesophagealEcho
  | .fetalEcho => some .fetalEcho
  | .stressEcho => some .stressEcho
  | .fetalDoppler => some .fetalDoppler
  | .peripheralDoppler => some .peripheralDoppler
  | .continuousCerebralDoppler => some .continuousCerebralDoppler
  | .mappingCerebralDoppler => some .mappingCerebralDoppler
  | .intravascularUltrasound => some .intravascularUltrasound
  | .liverStiffness => some .liverStiffness
  | .elastography => some .elastography
  | .attenuation => some .attenuation
  | .thermography => some .thermography
  | .residualUrineUltrasound => some .residualUrineUltrasound
  | .residualUrineCatheter => some .residualUrineCatheter
  | .fluorescentLymphography => some .fluorescentLymphography
  | .dexaLumbar => some .dexaLumbar
  | .remsLumbar => some .remsLumbar
  | .mdSexa => some .mdSexa
  | .boneUltrasound => some .boneUltrasound
  | .laborMonitoring => some (if c.durationMinutes ≤ 60 then .laborShort
      else if c.durationMinutes ≤ 90 then .laborMiddle else .laborLong)
  | .nonStressTest => some .nonStressTest
  | .cardiorespiratoryMonitoring | .neonatalMonitoring | .cardioscope | .cardiotachoscope =>
    some (if c.durationMinutes ≤ 180 then .monitorHour else if c.monitoringDay ≤ 7 then .monitorFirst
      else if c.monitoringDay ≤ 14 then .monitorSecond else .monitorLater)
  | .compartmentPressure => some .compartmentPressure
  | .transcutaneousBloodGas | .continuousBloodGas => some (if c.durationMinutes ≤ 300 then .gasHour else .gasDay)
  | .transcutaneousOxygen => some .transcutaneousOxygen
  | .oxygenSaturation => some .oxygenSaturation
  | .overnightOxygenSaturation => some .overnightOxygenSaturation
  | .endTidalCO2 => some .endTidalCO2
  | .invasiveArterialPressure => some (if c.durationMinutes ≤ 60 then .arterialShort else .arterialDay)
  | .noninvasiveContinuousBloodPressure => some .noninvasiveContinuousBloodPressure
  | .ambulatoryBloodPressure => some .ambulatoryBloodPressure
  | .headUpTilt => some .headUpTilt
  | .centralVenousPressure => if c.pressureMeasurementCount = 0 then none
    else some (if c.pressureMeasurementCount ≤ 4 then .venousFew else .venousMany)
  | .intracranialPressure => some (if c.durationMinutes ≤ 180 then .cranialHour else .cranialDay)
  | .deepBodyTemperature => some .deepBodyTemperature
  | .peripheralCirculationTemperature => some .peripheralCirculationTemperature
  | .pulmonaryArteryPressure => some (if c.durationMinutes ≤ 120 then .pulmonaryHour else .pulmonaryDay)
  | .artificialPancreas => some .artificialPancreas
  | .subcutaneousGlucose => some .subcutaneousGlucose
  | .esophagealPressure => some .esophagealPressure
  | .anorectalFunction => if c.anorectalItemCount = 0 then none
    else some (if c.anorectalItemCount = 1 then .anorectalOne else .anorectalMany)
  | .gastrointestinalPH24Hours => some .gastrointestinalPH24Hours

def subtotal (c : Context) (t : Tariff) : Nat :=
  let p := t.rate.points
  match t with
  | .monitorHour =>
    let charge := p * hourlyUnits c.durationMinutes
    if c.monitoringDay ≤ 7 then charge
    else min charge (if c.monitoringDay ≤ 14 then 130 else 50)
  | .gasHour | .cranialHour | .pulmonaryHour => p * hourlyUnits c.durationMinutes
  | _ => p

set_option maxHeartbeats 1600000 in
theorem scheduled_eq (c : Context) : (classify c).map (subtotal c) = basePoints c := by
  cases h : c.item <;> simp only [classify, basePoints, h] <;>
    first | rfl | (split <;> repeat' first | rfl | split)

end Sanri.MedicalFee.UltrasoundMonitoring.Outpatient
