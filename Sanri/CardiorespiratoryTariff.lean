import Sanri.Cardiorespiratory
import Sanri.Logic

namespace Sanri.MedicalFee.Cardiorespiratory.Outpatient
open Sanri.Logic

def primary (loc : String) : SourceRef :=
  ⟨.primaryText, "令和8年厚生労働省告示第69号・別表第一", "令和8年度・2026-10-22取得版",
    loc, .checkedAgainstSource, some "https://www.mhlw.go.jp/content/12400000/001686842.pdf"⟩

def notice (loc : String) : SourceRef :=
  ⟨.notification, "保医発0305第6号・別添1", "2026-10-07訂正後・2026-10-22適用分",
    loc, .checkedAgainstSource, some "https://www.mhlw.go.jp/content/12400000/001757385.pdf"⟩

/-- 単価の位置。時間・同時記録数の区分を検査種類と区別する。 -/
inductive Tariff where
  | lungVolumes | flowVolumeCurve | functionalResidualCapacity | respiratoryGasAnalysis
  | separateLungFunction | oscillationResistance | otherRespiratoryResistance | compliance
  | airwayResistance | pulmonaryViscousResistance | singleBreathDistribution | tracerWashout
  | closingVolume | diffusionCapacity | deadSpace | pulmonaryShunt
  | basalMetabolism | respiratoryJudgment | rightHeartCatheter | leftHeartCatheter
  | bodyFluidVolume | extracellularFluidVolume | bloodFlow | skinPerfusionPressure
  | flapBloodFlow | dyeCirculatingFlow | indicatorSkinTemperature | cardiacOutput
  | circulationTime | circulatingBloodVolume | dyeCerebralCirculation | endothelialFunction
  | nitrousOxideCerebralCirculation | ecg12Lead | vectorEcg | surfaceHisEcg
  | portableEventMemoryEcg | latePotential | ecg6Lead | externalEcgDiagnosis
  | stressEcg12Lead | stressEcg6Lead | externalStressEcgDiagnosis | shortHolter
  | longHolter | bodySurfaceEcg | epicardialExcitationMap | implantedEcg
  | tWaveAlternans | treadmillCardiopulmonary | cycleCardiopulmonary | asthmaExercise
  | timedWalking | shuttleWalking | realtimeEcg | portableEventRecorderEcg
  | phonocardiogram | wave1 | wave2 | wave34
  | wave56 | wave7 | vascularDistensibility | electrokymograph
  deriving DecidableEq, Repr

structure Rate where
  division : String
  number : Nat
  branch : Nat
  isNote : Bool
  points : Nat

def Tariff.rate : Tariff → Rate
  | .lungVolumes => ⟨"D200", 1, 0, false, 90⟩
  | .flowVolumeCurve => ⟨"D200", 2, 0, false, 100⟩
  | .functionalResidualCapacity => ⟨"D200", 3, 0, false, 140⟩
  | .respiratoryGasAnalysis => ⟨"D200", 4, 0, false, 145⟩
  | .separateLungFunction => ⟨"D200", 5, 0, false, 1010⟩
  | .oscillationResistance => ⟨"D201", 1, 1, false, 150⟩
  | .otherRespiratoryResistance => ⟨"D201", 1, 2, false, 60⟩
  | .compliance => ⟨"D201", 2, 0, false, 135⟩
  | .airwayResistance => ⟨"D201", 2, 0, false, 135⟩
  | .pulmonaryViscousResistance => ⟨"D201", 2, 0, false, 135⟩
  | .singleBreathDistribution => ⟨"D201", 2, 0, false, 135⟩
  | .tracerWashout => ⟨"D202", 1, 0, false, 135⟩
  | .closingVolume => ⟨"D202", 2, 0, false, 135⟩
  | .diffusionCapacity => ⟨"D203", 1, 0, false, 180⟩
  | .deadSpace => ⟨"D203", 2, 0, false, 135⟩
  | .pulmonaryShunt => ⟨"D203", 2, 0, false, 135⟩
  | .basalMetabolism => ⟨"D204", 0, 0, false, 85⟩
  | .respiratoryJudgment => ⟨"D205", 0, 0, false, 140⟩
  | .rightHeartCatheter => ⟨"D206", 1, 0, false, 3600⟩
  | .leftHeartCatheter => ⟨"D206", 2, 0, false, 4000⟩
  | .bodyFluidVolume => ⟨"D207", 1, 0, false, 60⟩
  | .extracellularFluidVolume => ⟨"D207", 1, 0, false, 60⟩
  | .bloodFlow => ⟨"D207", 2, 0, false, 100⟩
  | .skinPerfusionPressure => ⟨"D207", 2, 0, false, 100⟩
  | .flapBloodFlow => ⟨"D207", 2, 0, false, 100⟩
  | .dyeCirculatingFlow => ⟨"D207", 2, 0, false, 100⟩
  | .indicatorSkinTemperature => ⟨"D207", 2, 0, false, 100⟩
  | .cardiacOutput => ⟨"D207", 3, 0, false, 150⟩
  | .circulationTime => ⟨"D207", 3, 0, false, 150⟩
  | .circulatingBloodVolume => ⟨"D207", 3, 0, false, 150⟩
  | .dyeCerebralCirculation => ⟨"D207", 3, 0, false, 150⟩
  | .endothelialFunction => ⟨"D207", 4, 0, false, 200⟩
  | .nitrousOxideCerebralCirculation => ⟨"D207", 5, 0, false, 1350⟩
  | .ecg12Lead => ⟨"D208", 1, 0, false, 130⟩
  | .vectorEcg => ⟨"D208", 2, 0, false, 150⟩
  | .surfaceHisEcg => ⟨"D208", 2, 0, false, 150⟩
  | .portableEventMemoryEcg => ⟨"D208", 3, 0, false, 150⟩
  | .latePotential => ⟨"D208", 4, 0, false, 200⟩
  | .ecg6Lead => ⟨"D208", 5, 0, false, 90⟩
  | .externalEcgDiagnosis => ⟨"D208", 0, 0, true, 70⟩
  | .stressEcg12Lead => ⟨"D209", 1, 0, false, 380⟩
  | .stressEcg6Lead => ⟨"D209", 2, 0, false, 190⟩
  | .externalStressEcgDiagnosis => ⟨"D209", 1, 0, true, 70⟩
  | .shortHolter => ⟨"D210", 1, 0, false, 90⟩
  | .longHolter => ⟨"D210", 2, 0, false, 1730⟩
  | .bodySurfaceEcg => ⟨"D210-2", 0, 0, false, 1500⟩
  | .epicardialExcitationMap => ⟨"D210-2", 0, 0, false, 1500⟩
  | .implantedEcg => ⟨"D210-3", 0, 0, false, 90⟩
  | .tWaveAlternans => ⟨"D210-4", 0, 0, false, 1100⟩
  | .treadmillCardiopulmonary => ⟨"D211", 0, 0, false, 1600⟩
  | .cycleCardiopulmonary => ⟨"D211", 0, 0, false, 1600⟩
  | .asthmaExercise => ⟨"D211-2", 0, 0, false, 800⟩
  | .timedWalking => ⟨"D211-3", 0, 0, false, 200⟩
  | .shuttleWalking => ⟨"D211-4", 0, 0, false, 200⟩
  | .realtimeEcg => ⟨"D212", 0, 0, false, 600⟩
  | .portableEventRecorderEcg => ⟨"D212-2", 0, 0, false, 500⟩
  | .phonocardiogram => ⟨"D213", 0, 0, false, 150⟩
  | .wave1 => ⟨"D214", 1, 0, false, 60⟩
  | .wave2 => ⟨"D214", 2, 0, false, 80⟩
  | .wave34 => ⟨"D214", 3, 0, false, 130⟩
  | .wave56 => ⟨"D214", 4, 0, false, 180⟩
  | .wave7 => ⟨"D214", 5, 0, false, 220⟩
  | .vascularDistensibility => ⟨"D214", 6, 0, false, 100⟩
  | .electrokymograph => ⟨"D214-2", 0, 0, false, 260⟩

def classify (c : Context) : Option Tariff :=
  match c.item with
  | .lungVolumes => some .lungVolumes
  | .flowVolumeCurve => some .flowVolumeCurve
  | .functionalResidualCapacity => some .functionalResidualCapacity
  | .respiratoryGasAnalysis => some .respiratoryGasAnalysis
  | .separateLungFunction => some .separateLungFunction
  | .oscillationResistance => some .oscillationResistance
  | .otherRespiratoryResistance => some .otherRespiratoryResistance
  | .compliance => some .compliance
  | .airwayResistance => some .airwayResistance
  | .pulmonaryViscousResistance => some .pulmonaryViscousResistance
  | .singleBreathDistribution => some .singleBreathDistribution
  | .tracerWashout => some .tracerWashout
  | .closingVolume => some .closingVolume
  | .diffusionCapacity => some .diffusionCapacity
  | .deadSpace => some .deadSpace
  | .pulmonaryShunt => some .pulmonaryShunt
  | .basalMetabolism => some .basalMetabolism
  | .respiratoryJudgment => some .respiratoryJudgment
  | .rightHeartCatheter => some .rightHeartCatheter
  | .leftHeartCatheter => some .leftHeartCatheter
  | .bodyFluidVolume => some .bodyFluidVolume
  | .extracellularFluidVolume => some .extracellularFluidVolume
  | .bloodFlow => some .bloodFlow
  | .skinPerfusionPressure => some .skinPerfusionPressure
  | .flapBloodFlow => some .flapBloodFlow
  | .dyeCirculatingFlow => some .dyeCirculatingFlow
  | .indicatorSkinTemperature => some .indicatorSkinTemperature
  | .cardiacOutput => some .cardiacOutput
  | .circulationTime => some .circulationTime
  | .circulatingBloodVolume => some .circulatingBloodVolume
  | .dyeCerebralCirculation => some .dyeCerebralCirculation
  | .endothelialFunction => some .endothelialFunction
  | .nitrousOxideCerebralCirculation => some .nitrousOxideCerebralCirculation
  | .ecg12Lead => some .ecg12Lead
  | .vectorEcg => some .vectorEcg
  | .surfaceHisEcg => some .surfaceHisEcg
  | .portableEventMemoryEcg => some .portableEventMemoryEcg
  | .latePotential => some .latePotential
  | .ecg6Lead => some .ecg6Lead
  | .externalEcgDiagnosis => some .externalEcgDiagnosis
  | .stressEcg12Lead => some .stressEcg12Lead
  | .stressEcg6Lead => some .stressEcg6Lead
  | .externalStressEcgDiagnosis => some .externalStressEcgDiagnosis
  | .holter => if c.durationMinutes = 0 then none
      else if c.durationMinutes ≥ 480 then some .longHolter else some .shortHolter
  | .bodySurfaceEcg => some .bodySurfaceEcg
  | .epicardialExcitationMap => some .epicardialExcitationMap
  | .implantedEcg => if c.durationMinutes = 0 then none else some .implantedEcg
  | .tWaveAlternans => some .tWaveAlternans
  | .treadmillCardiopulmonary => some .treadmillCardiopulmonary
  | .cycleCardiopulmonary => some .cycleCardiopulmonary
  | .asthmaExercise => some .asthmaExercise
  | .timedWalking => some .timedWalking
  | .shuttleWalking => some .shuttleWalking
  | .realtimeEcg => some .realtimeEcg
  | .portableEventRecorderEcg => some .portableEventRecorderEcg
  | .phonocardiogram => some .phonocardiogram
  | .waveforms =>
    let n := maxSimultaneousCount c.simultaneousRecordings
    if n = 0 then none else if n = 1 then some .wave1 else if n = 2 then some .wave2
    else if n ≤ 4 then some .wave34 else if n ≤ 6 then some .wave56 else some .wave7
  | .vascularDistensibility => some .vascularDistensibility
  | .electrokymograph => some .electrokymograph

def subtotal (c : Context) (t : Tariff) : Nat :=
  match t with
  | .shortHolter | .implantedEcg => t.rate.points * halfHourUnits c.durationMinutes
  | _ => t.rate.points

def Rate.path (r : Rate) : String :=
  r.division ++ (if r.isNote then
    if r.number = 0 then "/note/unnumbered/1" else "/note/" ++ toString r.number
  else if r.number = 0 then "/heading" else "/item/" ++ toString r.number)

def Rate.page (r : Rate) : String :=
  if r.division ≤ "D206" then "194" else if r.division < "D210" then "195" else "196"

def itemRule (t : Tariff) : Rule Context Nat :=
  let r := t.rate
  ⟨"primary/" ++ r.path, primary ("PDF" ++ r.page ++ "頁 " ++ r.path ++
    (if r.branch = 1 then " イ" else if r.branch = 2 then " ロ" else "")),
    fun c p => classify c = some t → p = subtotal c t⟩

theorem scheduled_eq (c : Context) : (classify c).map (subtotal c) = basePoints c := by
  cases h : c.item <;> simp only [classify, basePoints, h, waveformPoints] <;>
    first | rfl | (repeat' first | rfl | split)

theorem item_determines {c : Context} {t : Tariff} (h : classify c = some t) :
    DeterminesAt [itemRule t] c := by
  simp only [DeterminesAt, SatisfiableAt, UniqueAt, satisfies_cons, satisfies_nil,
    itemRule, h, true_implies, and_true]
  exact ⟨⟨_, rfl⟩, fun _ _ a b => a.trans b.symm⟩

end Sanri.MedicalFee.Cardiorespiratory.Outpatient
