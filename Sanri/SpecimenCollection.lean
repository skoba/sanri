import Sanri.Logic
import Sanri.Examinations

namespace Sanri.MedicalFee.SpecimenCollection

/-! 第４節通則１・２、Ｄ４００〜Ｄ４１９－２。
片側・臓器・日次・一連の実施と履歴は同一患者について呼出元が管理する。
第３節の率による年齢加算は使わず、この節の各注の固定点数を用いる。 -/

inductive Item where
  | venousBlood | otherBlood | ventricularPuncture | suboccipitalPuncture
  | lumbarPuncture | thoracicPuncture | cervicalPuncture
  | sternalMarrowPuncture | otherMarrowPuncture | marrowBiopsy
  | jointPuncture | maxillarySinusPuncture | peritonsillarTrialPuncture | renalCystHydronephrosisPuncture
  | douglasPuncture | lymphNodeNeedleBiopsy | sentinelCombined | sentinelSingle
  | breastBiopsyNeedle | breastOther | thyroidNeedleBiopsy | percutaneousNeedleBiopsy
  | percutaneousRenalBiopsy | transjugularLiverBiopsy | prostateMriUltrasoundFusion | prostateOther
  | endoscopicBiopsy | eusFna | transbronchialLungBiopsy | ebusTbna | navigatedLungBiopsy
  | virtualBronchoscopyBiopsy | transbronchialCryobiopsy | parietalPleuralCryobiopsy
  | thoracotomyTissue | laparotomyTissue
  | skinTissue | muscleTissue | bonePelvisSpineTissue | posteriorEyeTissue | otherEyeTissue
  | earTissue | nasalSinusTissue | oralTissue | pharyngolaryngealTissue | thyroidTissue
  | breastTissue | rectalTissue | testisEpididymisTissue | peripheralNerveTissue | myocardiumTissue
  | cervicalMucus | vaginalCervicalTissue | endometrialTissue
  | gastricDuodenalFluid | pleuralAsciticFluid | arterialBlood | anteriorChamberFluid
  | adrenalVenousSampling | nasalPharyngealSwab | intraocularFluidExamination
  deriving DecidableEq, Repr

def basePoints : Item → Nat
  | .venousBlood => 40
  | .otherBlood => 6
  | .ventricularPuncture => 600
  | .suboccipitalPuncture => 300
  | .lumbarPuncture | .thoracicPuncture | .cervicalPuncture => 312
  | .sternalMarrowPuncture => 260
  | .otherMarrowPuncture => 300
  | .marrowBiopsy => 730
  | .jointPuncture => 100
  | .maxillarySinusPuncture => 60
  | .peritonsillarTrialPuncture => 180
  | .renalCystHydronephrosisPuncture | .douglasPuncture | .lymphNodeNeedleBiopsy => 240
  | .sentinelCombined => 5000
  | .sentinelSingle => 3000
  | .breastBiopsyNeedle => 690
  | .breastOther => 200
  | .thyroidNeedleBiopsy => 150
  | .percutaneousNeedleBiopsy => 1920
  | .percutaneousRenalBiopsy => 2400
  | .transjugularLiverBiopsy => 13000
  | .prostateMriUltrasoundFusion => 8210
  | .prostateOther => 1848
  | .endoscopicBiopsy => 310
  | .eusFna => 5760
  | .transbronchialLungBiopsy => 4800
  | .ebusTbna | .navigatedLungBiopsy | .transbronchialCryobiopsy => 5500
  | .virtualBronchoscopyBiopsy => 5000
  | .parietalPleuralCryobiopsy => 15800
  | .thoracotomyTissue => 9070
  | .laparotomyTissue => 5550
  | .skinTissue => 500
  | .muscleTissue => 1500
  | .bonePelvisSpineTissue => 4600
  | .posteriorEyeTissue | .pharyngolaryngealTissue | .thyroidTissue | .breastTissue => 650
  | .otherEyeTissue => 350
  | .earTissue | .nasalSinusTissue | .oralTissue | .testisEpididymisTissue => 400
  | .rectalTissue => 780
  | .peripheralNerveTissue => 1620
  | .myocardiumTissue => 6000
  | .cervicalMucus => 40
  | .vaginalCervicalTissue => 200
  | .endometrialTissue => 370
  | .gastricDuodenalFluid => 210
  | .pleuralAsciticFluid => 220
  | .arterialBlood => 60
  | .anteriorChamberFluid => 504
  | .adrenalVenousSampling => 4800
  | .nasalPharyngealSwab => 25
  | .intraocularFluidExamination => 1000

def isD400 (i : Item) : Bool := decide (i = .venousBlood ∨ i = .otherBlood)
def isDaily (i : Item) : Bool := isD400 i || decide (i = .arterialBlood)
def isSeries (i : Item) : Bool := decide (i = .gastricDuodenalFluid ∨ i = .adrenalVenousSampling)
def isUnilateral (i : Item) : Bool := decide (i ∈
  [.jointPuncture, .maxillarySinusPuncture, .peritonsillarTrialPuncture,
   .sentinelCombined, .sentinelSingle, .breastBiopsyNeedle, .breastOther])
def isD417 (i : Item) : Bool := decide (i ∈
  [.skinTissue, .muscleTissue, .bonePelvisSpineTissue, .posteriorEyeTissue, .otherEyeTissue,
   .earTissue, .nasalSinusTissue, .oralTissue, .pharyngolaryngealTissue, .thyroidTissue,
   .breastTissue, .rectalTissue, .testisEpididymisTissue, .peripheralNerveTissue, .myocardiumTissue])

def infantPoints (i : Item) (ageYears : Nat) : Nat :=
  if i = .jointPuncture then if ageYears < 3 then 100 else 0
  else if ageYears ≥ 6 then 0
  else if isD400 i || decide (i = .arterialBlood) then 35
  else if isD417 i || decide (i ∈ [.ventricularPuncture, .suboccipitalPuncture,
      .lumbarPuncture, .thoracicPuncture, .cervicalPuncture, .sternalMarrowPuncture,
      .otherMarrowPuncture, .marrowBiopsy, .renalCystHydronephrosisPuncture]) then 100
  else match i with
    | .thoracotomyTissue | .laparotomyTissue => 2000
    | .pleuralAsciticFluid => 60
    | .anteriorChamberFluid => 90
    | .adrenalVenousSampling => 1000
    | _ => 0

inductive Sides where
  | one | both
  deriving DecidableEq, Repr

structure Context where
  item : Item
  insuranceMedicalInstitution : Bool := true
  performed : Bool := true
  ageYears : Nat := 20
  inpatient : Bool := false
  duringSurgery : Bool := false
  /-- 処置の部にもある共通項目で、同一日にその処置を算定するか。 -/
  commonProcedureClaimedSameDay : Bool := false
  dailyAlreadyClaimed : Bool := false
  seriesAlreadyClaimed : Bool := false
  seriesId : Nat := 0
  bloodCircuitSampling : Bool := false
  sides : Sides := .one
  /-- Ｄ４１４の実際に採取した臓器の識別子。同じ臓器を重複して数えない。 -/
  organs : List Nat := [0]
  facilityStandardNotified : Bool := false
  breastCancerPatient : Bool := false
  radioisotopeUsed : Bool := false
  dyeUsed : Bool := false
  designatedProstatePatient : Bool := false
  guideSheathUltrasoundPerformed : Bool := false
  ctFluoroscopicBronchoscopy : Bool := false
  ctFluoroscopyStandardNotified : Bool := false
  probeConfocalEndomicroscopy : Bool := false
  /-- Ｄ４１９の５：Ｅ４００の規定で解決した、使用フィルムの点数。 -/
  filmPoints : Nat := 0
  deriving DecidableEq, Repr

inductive NotSeparateReason where
  | duringSurgery | commonProcedureSameDay | inpatientBloodCollection | bloodCircuit
  | dailyAlreadyClaimed | seriesAlreadyClaimed
  deriving DecidableEq, Repr

def notSeparateReason (c : Context) : Option NotSeparateReason :=
  if c.duringSurgery then some .duringSurgery
  else if c.commonProcedureClaimedSameDay then some .commonProcedureSameDay
  else if isD400 c.item && c.inpatient then some .inpatientBloodCollection
  else if (isD400 c.item || decide (c.item = .arterialBlood)) && c.bloodCircuitSampling then some .bloodCircuit
  else if isDaily c.item && c.dailyAlreadyClaimed then some .dailyAlreadyClaimed
  else if isSeries c.item && c.seriesAlreadyClaimed then some .seriesAlreadyClaimed
  else none

def eligible (c : Context) : Bool :=
  c.insuranceMedicalInstitution && c.performed &&
  (decide (c.item ∉ [.transjugularLiverBiopsy, .transbronchialCryobiopsy, .parietalPleuralCryobiopsy]) ||
    c.facilityStandardNotified) &&
  (decide (c.item ≠ .prostateMriUltrasoundFusion) || (c.facilityStandardNotified && c.designatedProstatePatient)) &&
  (decide (c.item ≠ .sentinelCombined) ||
    (c.facilityStandardNotified && c.breastCancerPatient && c.radioisotopeUsed && c.dyeUsed)) &&
  (decide (c.item ≠ .sentinelSingle) ||
    (c.facilityStandardNotified && c.breastCancerPatient &&
      ((c.radioisotopeUsed && !c.dyeUsed) || (!c.radioisotopeUsed && c.dyeUsed)))) &&
  (decide (c.item ≠ .endoscopicBiopsy) || !c.organs.isEmpty) &&
  (decide (c.item ≠ .transbronchialLungBiopsy) ||
    !c.ctFluoroscopicBronchoscopy || c.ctFluoroscopyStandardNotified)

structure Assessment where
  notSeparate : Option NotSeparateReason
  units : Nat := 0
  base : Nat := 0
  infant : Nat := 0
  guideSheath : Nat := 0
  ctFluoroscopy : Nat := 0
  endomicroscopy : Nat := 0
  film : Nat := 0
  deriving DecidableEq, Repr

def Assessment.total (a : Assessment) : Nat :=
  a.base + a.infant + a.guideSheath + a.ctFluoroscopy + a.endomicroscopy + a.film

def assess (c : Context) : Option Assessment :=
  if !c.insuranceMedicalInstitution || !c.performed then none else
    match notSeparateReason c with
    | some reason => some { notSeparate := some reason }
    | none =>
      if !eligible c then none else
        let units := if c.item = .endoscopicBiopsy then c.organs.eraseDups.length
          else if isUnilateral c.item && decide (c.sides = .both) then 2 else 1
        let isD415 := decide (c.item = .transbronchialLungBiopsy)
        let micro := isD415 && c.probeConfocalEndomicroscopy
        some {
          notSeparate := none
          units := units
          base := units * basePoints c.item
          infant := units * infantPoints c.item c.ageYears
          guideSheath := if c.guideSheathUltrasoundPerformed &&
            ((isD415 && !micro) || decide (c.item = .virtualBronchoscopyBiopsy)) then 500 else 0
          ctFluoroscopy := if isD415 && c.ctFluoroscopicBronchoscopy then 1000 else 0
          endomicroscopy := if micro then 1500 else 0
          film := if c.item = .adrenalVenousSampling then c.filmPoints else 0 }

def points (c : Context) : Option Nat := (assess c).map Assessment.total

def mixedD400 (contexts : List Context) : Bool :=
  (contexts.any fun c => c.item == .venousBlood) &&
    (contexts.any fun c => c.item == .otherBlood)

def sameLimitedFrame (a b : Context) : Bool :=
  a.item == b.item && (isDaily a.item || (isSeries a.item && a.seriesId == b.seriesId))

private def conflictingCharge (a b : Context) : Bool :=
  sameLimitedFrame a b &&
    match assess a, assess b with
    | some x, some y => x.notSeparate.isNone && y.notSeparate.isNone && x != y
    | _, _ => false

def conflictingLimitedCharges (contexts : List Context) : Bool :=
  contexts.any fun a => contexts.any (conflictingCharge a)

private def dayStep (state : List Context × List Assessment) (original : Context) :
    Option (List Context × List Assessment) := do
  let c := { original with
    dailyAlreadyClaimed := original.dailyAlreadyClaimed || state.1.any (fun x =>
      decide (x.item = original.item))
    seriesAlreadyClaimed := original.seriesAlreadyClaimed || state.1.any (fun x =>
      decide (x.item = original.item ∧ x.seriesId = original.seriesId)) }
  let a ← assess c
  let charged := if a.notSeparate.isNone then state.1 ++ [c] else state.1
  some (charged, state.2 ++ [a])

inductive D400Method where
  | venous | other
  deriving DecidableEq, Repr

def D400Method.item : D400Method → Item
  | .venous => .venousBlood
  | .other => .otherBlood

inductive D400Reading where
  | perItem
  | perDivision (selected : D400Method)
  deriving DecidableEq, Repr

def d400Readings : List D400Reading :=
  [.perItem, .perDivision .venous, .perDivision .other]

/-- 混在日の比較は、加算年齢外で各実施が単独で別算定できる場合に限る。 -/
private def mixedBaseOnly (c : Context) : Bool :=
  !isD400 c.item || (decide (6 ≤ c.ageYears) &&
    ((assess c).map fun a => a.notSeparate.isNone) == some true)

private def keepForD400 (method : D400Method) (c : Context) : Bool :=
  !isD400 c.item || c.item == method.item

private def dayContexts (contexts : List Context) (reading : Option D400Reading) :
    Option (List Context) :=
  if mixedD400 contexts then
    match reading with
    | none => none
    | some reading =>
      if contexts.all mixedBaseOnly then
        match reading with
        | .perItem => some contexts
        | .perDivision method => some (contexts.filter (keepForD400 method))
      else none
  else some contexts

private def assessDayCore (contexts : List Context) : Option (List Assessment) := do
  if conflictingLimitedCharges contexts then none else
    let result ← contexts.foldlM dayStep ([], [])
    some result.2

/-- 同一日・同一患者の採取内訳。区分単位の読みでは採用方式も確認入力とする。 -/
def assessDay (contexts : List Context) (reading : Option D400Reading := none) :
    Option (List Assessment) :=
  (dayContexts contexts reading).bind assessDayCore

/-- 見出しと二つの項から得た日次枠の候補。採用方式の優先順位は規定しない。 -/
def d400ReadingRule (reading : D400Reading) : Sanri.Logic.Rule (List Context) (List Assessment) :=
  ⟨(match reading with
    | .perItem => "reading/D400/per-item"
    | .perDivision _ => "reading/D400/per-division"),
    ⟨.manualInterpretation, "令和8年厚生労働省告示第69号・別表第一", "2026-06-01適用",
      "PDF210頁 D400見出し・項1・2", .unchecked,
      some "https://www.mhlw.go.jp/content/12400000/001686842.pdf#page=210"⟩,
    fun contexts result =>
      match reading with
      | .perItem =>
        (mixedD400 contexts = true → contexts.all mixedBaseOnly = true) ∧
          assessDayCore contexts = some result
      | .perDivision method =>
        (mixedD400 contexts = true → contexts.all mixedBaseOnly = true) ∧
          assessDayCore (if mixedD400 contexts then contexts.filter (keepForD400 method)
            else contexts) = some result⟩

theorem d400_reading_iff (contexts : List Context) (reading : D400Reading)
    (result : List Assessment) :
    (d400ReadingRule reading).holds contexts result ↔
      assessDay contexts (some reading) = some result := by
  cases reading <;> cases hm : mixedD400 contexts <;>
    cases hb : contexts.all mixedBaseOnly <;>
    simp [-List.all_eq_true, d400ReadingRule, assessDay, dayContexts, hm, hb]

theorem d400_reading_determines {contexts : List Context} {reading : D400Reading}
    {assessments : List Assessment} (resolved : assessDay contexts (some reading) = some assessments) :
    Sanri.Logic.DeterminesAt [d400ReadingRule reading] contexts := by
  refine ⟨⟨assessments, ?_⟩, ?_⟩
  · intro rule member
    simp only [List.mem_singleton] at member
    subst rule
    exact (d400_reading_iff _ _ _).mpr resolved
  · intro a b ha hb
    have ea := (d400_reading_iff contexts reading a).mp (ha _ (by simp))
    have eb := (d400_reading_iff contexts reading b).mp (hb _ (by simp))
    exact Option.some.inj (ea.symm.trans eb)

/-- 各読みで確定した本体点数を有限リストに列挙する。対象外の採取も本体の合計に含む。 -/
def dayBasePointAlternatives (contexts : List Context) : List Nat :=
  d400Readings.filterMap fun reading =>
    (assessDay contexts (some reading)).map fun rows => (rows.map Assessment.base).sum

theorem day_base_points_iff (contexts : List Context) (points : Nat) :
    points ∈ dayBasePointAlternatives contexts ↔
      ∃ reading : D400Reading, (assessDay contexts (some reading)).map
        (fun rows => (rows.map Assessment.base).sum) = some points := by
  simp only [dayBasePointAlternatives, List.mem_filterMap]
  constructor
  · rintro ⟨reading, _, result⟩
    exact ⟨reading, result⟩
  · rintro ⟨reading, result⟩
    refine ⟨reading, ?_, result⟩
    cases reading with
    | perItem => decide
    | perDivision method => cases method <;> decide

theorem assessDay_single_method {contexts : List Context} (reading : Option D400Reading)
    (single : mixedD400 contexts = false) : assessDay contexts reading = assessDay contexts := by
  simp [assessDay, dayContexts, single]

theorem mixedD400_perm {xs ys : List Context} (h : xs.Perm ys) :
    mixedD400 xs = mixedD400 ys := by
  unfold mixedD400
  rw [h.any_eq, h.any_eq]

theorem assessDay_mixed_perm {xs ys : List Context} (h : xs.Perm ys)
    (mixed : mixedD400 xs = true) : assessDay xs = none ∧ assessDay ys = none := by
  have mixed' : mixedD400 ys = true := (mixedD400_perm h).symm.trans mixed
  simp [assessDay, dayContexts, mixed, mixed']

private theorem conflictingLimitedCharges_perm {xs ys : List Context} (h : xs.Perm ys) :
    conflictingLimitedCharges xs = conflictingLimitedCharges ys := by
  unfold conflictingLimitedCharges
  have inner (a : Context) := h.any_eq (f := conflictingCharge a)
  simp only [inner]
  exact h.any_eq


theorem assessDay_conflicting_perm {xs ys : List Context} (h : xs.Perm ys)
    (conflict : conflictingLimitedCharges xs = true) :
    assessDay xs = none ∧ assessDay ys = none := by
  have conflict' : conflictingLimitedCharges ys = true :=
    (conflictingLimitedCharges_perm h).symm.trans conflict
  simp [assessDay, dayContexts, assessDayCore, conflict, conflict']

/-- 前の実施が日次・一連の枠を共有しない場合、単独評価と等しい。 -/
private theorem assess_with_unrelated_charges (charged : List Context) (original : Context)
    (separate : ∀ x ∈ charged, sameLimitedFrame x original = false) :
    assess { original with
      dailyAlreadyClaimed := original.dailyAlreadyClaimed || charged.any (fun x =>
        decide (x.item = original.item))
      seriesAlreadyClaimed := original.seriesAlreadyClaimed || charged.any (fun x =>
        decide (x.item = original.item ∧ x.seriesId = original.seriesId)) } = assess original := by
  have daily : isDaily original.item = true →
      charged.any (fun x => decide (x.item = original.item)) = false := by
    intro hd
    apply List.any_eq_false.mpr
    intro x hx same
    have eq := of_decide_eq_true same
    simpa [sameLimitedFrame, eq, hd] using separate x hx
  have series : isSeries original.item = true →
      charged.any (fun x => decide (x.item = original.item ∧ x.seriesId = original.seriesId)) = false := by
    intro hs
    apply List.any_eq_false.mpr
    intro x hx same
    obtain ⟨item, id⟩ := of_decide_eq_true same
    simpa [sameLimitedFrame, item, id, hs] using separate x hx
  cases hd : isDaily original.item <;> cases hs : isSeries original.item
  all_goals try rw [daily hd]
  all_goals try rw [series hs]
  all_goals simp [assess, notSeparateReason, eligible, hd, hs]

private theorem sameLimitedFrame_flags (x a : Context) (daily series : Bool) :
    sameLimitedFrame { x with dailyAlreadyClaimed := daily, seriesAlreadyClaimed := series } a =
      sameLimitedFrame x a := rfl

private theorem fold_distinct_frames (remaining : List Context) (charged : List Context)
    (entries : List Assessment)
    (separate : remaining.Pairwise (fun a b => sameLimitedFrame a b = false))
    (prior : ∀ a ∈ charged, ∀ b ∈ remaining, sameLimitedFrame a b = false) :
    (remaining.foldlM dayStep (charged, entries)).map Prod.snd =
      (remaining.mapM assess).map (entries ++ ·) := by
  induction remaining generalizing charged entries with
  | nil => simp
  | cons a rest ih =>
    rw [List.pairwise_cons] at separate
    have unmodified := assess_with_unrelated_charges charged a
      (fun x hx => prior x hx a (by simp))
    rw [List.foldlM_cons, List.mapM_cons]
    let updated := { a with
      dailyAlreadyClaimed := a.dailyAlreadyClaimed || charged.any (fun x => decide (x.item = a.item))
      seriesAlreadyClaimed := a.seriesAlreadyClaimed || charged.any (fun x =>
        decide (x.item = a.item ∧ x.seriesId = a.seriesId)) }
    have step : dayStep (charged, entries) a = (assess a).map
        (fun assessment => (if assessment.notSeparate.isNone then charged ++ [updated] else charged,
          entries ++ [assessment])) := by
      change (assess updated).bind _ = _
      have hu : assess updated = assess a := unmodified
      rw [hu]
      cases assess a <;> rfl
    rw [step]
    cases price : assess a with
    | none => rfl
    | some assessment =>
      by_cases chargedNow : assessment.notSeparate.isNone = true
      · simp only [Option.map_some, chargedNow, ite_true, bind, Option.bind]
        rw [ih _ _ separate.2]
        · cases rest.mapM assess <;> simp [List.append_assoc]
        · intro x hx y hy
          rcases List.mem_append.mp hx with hx | hx
          · exact prior x hx y (by simp [hy])
          · obtain rfl := List.mem_singleton.mp hx
            exact separate.1 y hy
      · simp only [Option.map_some, chargedNow, Bool.false_eq_true, ite_false, bind, Option.bind]
        rw [ih _ _ separate.2 (fun x hx y hy => prior x hx y (by simp [hy]))]
        cases rest.mapM assess <;> simp [List.append_assoc]

private theorem mapM_assess_perm {xs ys : List Context} {assessments : List Assessment}
    (h : xs.Perm ys) (ok : xs.mapM assess = some assessments) :
    ∃ other, ys.mapM assess = some other ∧ assessments.Perm other := by
  induction h generalizing assessments with
  | nil => exact ⟨assessments, ok, .refl _⟩
  | @cons x left right _ ih =>
    cases hx : assess x with
    | none => simp [List.mapM_cons, hx] at ok
    | some a =>
      cases ht : left.mapM assess with
      | none => simp [List.mapM_cons, hx, ht] at ok
      | some tail =>
        have eq : a :: tail = assessments := by
          simpa [List.mapM_cons, hx, ht] using ok
        subst assessments
        obtain ⟨other, out, perm⟩ := ih ht
        exact ⟨a :: other, by simp [List.mapM_cons, hx, out], perm.cons a⟩
  | swap x y tail =>
    cases hx : assess x <;> cases hy : assess y <;> cases ht : tail.mapM assess <;>
      simp_all [List.mapM_cons]
    rw [← ok]
    exact .swap ..
  | trans _ _ ih₁ ih₂ =>
    obtain ⟨mid, eq, hmid⟩ := ih₁ ok
    obtain ⟨out, eq', hout⟩ := ih₂ eq
    exact ⟨out, eq', hmid.trans hout⟩

/-- 異方式D400の保留判定を維持し、日次・一連の枠を共有しない採取の内訳を並べ替えられる。 -/
theorem assessDay_perm_of_distinct_frames {xs ys : List Context} {assessments : List Assessment}
    (h : xs.Perm ys)
    (separate : xs.Pairwise (fun a b => sameLimitedFrame a b = false))
    (ok : assessDay xs = some assessments) :
    ∃ other, assessDay ys = some other ∧ assessments.Perm other := by
  have symmetric : ∀ {a b : Context}, sameLimitedFrame a b = false → sameLimitedFrame b a = false := by
    intro a b neq
    by_cases item : a.item = b.item
    · by_cases series : a.seriesId = b.seriesId <;>
        simpa [sameLimitedFrame, item, series, Ne.symm] using neq
    · simp [sameLimitedFrame, Ne.symm item]
  have sepY := (h.pairwise_iff symmetric).mp separate
  have mixed : mixedD400 xs = false := by
    cases eh : mixedD400 xs <;> simp_all [assessDay, dayContexts, assessDayCore]
  have conflict : conflictingLimitedCharges xs = false := by
    cases eh : conflictingLimitedCharges xs <;> simp_all [assessDay, dayContexts, assessDayCore]
  have evaluation (rows : List Context) (distinct : rows.Pairwise (fun a b => sameLimitedFrame a b = false))
      (m : mixedD400 rows = false) (c : conflictingLimitedCharges rows = false) :
      assessDay rows = rows.mapM assess := by
    have fold := fold_distinct_frames rows [] [] distinct (by simp)
    cases hf : rows.foldlM dayStep ([], []) <;> cases hm : rows.mapM assess <;>
      simp_all [assessDay, dayContexts, assessDayCore]
  rw [evaluation xs separate mixed conflict] at ok
  rw [evaluation ys sepY ((mixedD400_perm h).symm.trans mixed)
    ((conflictingLimitedCharges_perm h).symm.trans conflict)]
  exact mapM_assess_perm h ok

private def repeatAssessment (c : Context) : Assessment :=
  { notSeparate := some (if isDaily c.item then .dailyAlreadyClaimed else .seriesAlreadyClaimed) }

private theorem assess_already_charged (a b : Context) (result : Assessment)
    (frame : sameLimitedFrame a b = true)
    (solo : assess b = some result) (billable : result.notSeparate = none) :
    assess { b with
      dailyAlreadyClaimed := b.dailyAlreadyClaimed || decide (a.item = b.item)
      seriesAlreadyClaimed := b.seriesAlreadyClaimed ||
        decide (a.item = b.item ∧ a.seriesId = b.seriesId) } = some (repeatAssessment b) := by
  have performed : (!b.insuranceMedicalInstitution || !b.performed) = false := by
    cases h : (!b.insuranceMedicalInstitution || !b.performed) <;> simp_all [assess]
  have reason : notSeparateReason b = none := by
    cases h : notSeparateReason b <;> simp_all [assess] <;> subst result <;> simp_all
  have item : a.item = b.item := by
    by_cases eq : a.item = b.item
    · exact eq
    · simp [sameLimitedFrame, eq] at frame
  have surgery : b.duringSurgery = false := by
    cases h : b.duringSurgery <;> simp_all [notSeparateReason]
  have procedure : b.commonProcedureClaimedSameDay = false := by
    cases h : b.commonProcedureClaimedSameDay <;> simp_all [notSeparateReason]
  have inpatient : (isD400 b.item && b.inpatient) = false := by
    cases h : (isD400 b.item && b.inpatient) <;> simp_all [notSeparateReason]
  have circuit : ((isD400 b.item || decide (b.item = .arterialBlood)) && b.bloodCircuitSampling) =
      false := by
    cases h : ((isD400 b.item || decide (b.item = .arterialBlood)) && b.bloodCircuitSampling) <;>
      simp_all [notSeparateReason]
  by_cases daily : isDaily b.item = true
  · simp [assess, notSeparateReason, repeatAssessment, performed, surgery, procedure,
      inpatient, circuit, item, daily]
  · have series : isSeries b.item = true ∧ a.seriesId = b.seriesId := by
      simpa [sameLimitedFrame, item, daily] using frame
    simp [assess, notSeparateReason, repeatAssessment, performed, surgery, procedure,
      inpatient, circuit, item, daily, series.1, series.2]

private theorem repeat_tail (anchor : Context) (rest : List Context) (entries : List Assessment)
    (result : Assessment) (billable : result.notSeparate = none)
    (matching : ∀ b ∈ rest, sameLimitedFrame anchor b = true ∧ assess b = some result) :
    rest.foldlM dayStep ([anchor], entries) =
      some ([anchor], entries ++ rest.map repeatAssessment) := by
  induction rest generalizing entries with
  | nil => simp
  | cons b rest ih =>
    have hb := matching b (by simp)
    have h := assess_already_charged anchor b result hb.1 hb.2 billable
    have step : dayStep ([anchor], entries) b = some ([anchor], entries ++ [repeatAssessment b]) := by
      unfold dayStep
      simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [h]
      simp [repeatAssessment]
    rw [List.foldlM_cons, step]
    change rest.foldlM dayStep ([anchor], entries ++ [repeatAssessment b]) = _
    rw [ih _ (fun c hc => matching c (by simp [hc]))]
    simp [List.append_assoc]

private theorem repeat_result {rows : List Context} (result : Assessment)
    (mixed : mixedD400 rows = false) (conflicts : conflictingLimitedCharges rows = false)
    (solo : ∀ b ∈ rows, assess b = some result) (billable : result.notSeparate = none)
    (frame : ∀ a ∈ rows, ∀ b ∈ rows, sameLimitedFrame a b = true) :
    assessDay rows =
      some (if rows.isEmpty then [] else result :: (rows.drop 1).map repeatAssessment) := by
  cases rows with
  | nil => rfl
  | cons a rest =>
    have ha := solo a (by simp)
    have step : dayStep ([], []) a = some ([a], [result]) := by
      unfold dayStep
      simp [ha, billable]
    unfold assessDay dayContexts assessDayCore
    simp only [mixed, Bool.false_eq_true, ↓reduceIte]
    simp only [bind, Option.bind]
    simp only [conflicts, Bool.false_eq_true, ↓reduceIte, List.foldlM_cons, step]
    change (do let out ← rest.foldlM dayStep ([a], [result]); some out.2) = _
    rw [repeat_tail a rest [result] result billable
      (fun b hb => ⟨frame a (by simp) b (by simp [hb]), solo b (by simp [hb])⟩)]
    rfl

/-- 日次又は一連の同一枠だけを反復し、同じ単独の別算定内訳が確認できた場合。
最初の一件がその内訳となり、残りの全件は同じ日次又は一連の理由で包括される。 -/
theorem assessDay_perm_of_repeated_frame {xs ys : List Context} {assessments : List Assessment}
    (perm : xs.Perm ys) (ok : assessDay xs = some assessments)
    (solo : ∃ result, result.notSeparate = none ∧ ∀ b ∈ xs, assess b = some result)
    (frame : ∀ a ∈ xs, ∀ b ∈ xs, sameLimitedFrame a b = true) :
    assessDay ys = some assessments := by
  obtain ⟨result, billable, solo⟩ := solo
  have mixed : mixedD400 xs = false := by
    cases eh : mixedD400 xs <;> simp_all [assessDay, dayContexts, assessDayCore]
  have conflict : conflictingLimitedCharges xs = false := by
    cases eh : conflictingLimitedCharges xs <;> simp_all [assessDay, dayContexts, assessDayCore]
  rw [repeat_result result mixed conflict solo billable frame] at ok
  rw [repeat_result result ((mixedD400_perm perm).symm.trans mixed)
    ((conflictingLimitedCharges_perm perm).symm.trans conflict)
    (fun b hb => solo b (perm.mem_iff.mpr hb)) billable
    (fun a ha b hb => frame a (perm.mem_iff.mpr ha) b (perm.mem_iff.mpr hb))]
  cases xs with
  | nil => have eq := List.perm_nil.mp perm.symm; subst ys; exact ok
  | cons a left =>
    cases ys with
    | nil => simp at perm
    | cons b right =>
      have hitem : ∀ c ∈ a :: left, c.item = a.item := by
        intro c hc
        have hf := frame a (by simp) c hc
        by_cases h : c.item = a.item
        · exact h
        · simp [sameLimitedFrame, Ne.symm h] at hf
      have output (c : Context) (hc : c ∈ a :: left) : repeatAssessment c = repeatAssessment a := by
        simp [repeatAssessment, hitem c hc]
      have mappedLeft : left.map repeatAssessment = List.replicate left.length (repeatAssessment a) :=
        List.map_eq_replicate_iff.mpr (fun c hc => output c (by simp [hc]))
      have mappedRight : right.map repeatAssessment = List.replicate right.length (repeatAssessment a) :=
        List.map_eq_replicate_iff.mpr (fun c hc => output c (perm.mem_iff.mpr (by simp [hc])))
      have length : left.length = right.length := by simpa using perm.length_eq
      simpa [mappedLeft, mappedRight, length] using ok

private def seenFrame (charged : List Context) (c : Context) : Bool :=
  charged.any (fun a => sameLimitedFrame a c)

private def dayAssessment (seen : Bool) (c : Context) : Option Assessment :=
  (assess c).map fun result =>
    if seen && result.notSeparate.isNone then repeatAssessment c else result

private theorem daily_not_series (i : Item) (hd : isDaily i = true) : isSeries i = false := by
  cases i <;> first | decide | contradiction

private theorem day_assessment_eq (charged : List Context) (c : Context) :
    assess { c with
      dailyAlreadyClaimed := c.dailyAlreadyClaimed || charged.any (fun x => decide (x.item = c.item))
      seriesAlreadyClaimed := c.seriesAlreadyClaimed || charged.any (fun x =>
        decide (x.item = c.item ∧ x.seriesId = c.seriesId)) } =
      dayAssessment (seenFrame charged c) c := by
  cases h : seenFrame charged c with
  | false =>
    have separate := List.any_eq_false.mp h
    rw [assess_with_unrelated_charges charged c (fun x hx => Bool.eq_false_iff.mpr (separate x hx))]
    simp [dayAssessment]
  | true =>
    obtain ⟨a, ha, frame⟩ := List.any_eq_true.mp h
    have item : a.item = c.item := by
      by_cases eq : a.item = c.item
      · exact eq
      · simp [sameLimitedFrame, eq] at frame
    have dailyAny : charged.any (fun x => decide (x.item = c.item)) = true :=
      List.any_eq_true.mpr ⟨a, ha, by simp [item]⟩
    have eval (daily series : Bool)
        (hd : isDaily c.item = true → daily = true)
        (hs : isSeries c.item = true → series = true)
        (limited : isDaily c.item = true ∨ isSeries c.item = true) :
        assess { c with dailyAlreadyClaimed := c.dailyAlreadyClaimed || daily
                        seriesAlreadyClaimed := c.seriesAlreadyClaimed || series } =
          dayAssessment true c := by
      have elig : c.insuranceMedicalInstitution = true → c.performed = true →
          eligible c = true := by
        intro ins perf
        generalize hitem : c.item = i at limited
        cases i <;> simp [isDaily, isD400, isSeries] at limited <;>
          simp [eligible, hitem, ins, perf]
      cases hi : c.insuranceMedicalInstitution <;> cases hp : c.performed <;>
        try solve | simp [assess, dayAssessment, hi, hp]
      have he := elig hi hp
      cases h1 : c.duringSurgery <;> cases h2 : c.commonProcedureClaimedSameDay <;>
        cases h3 : (isD400 c.item && c.inpatient) <;>
        cases h4 : ((isD400 c.item || decide (c.item = .arterialBlood)) && c.bloodCircuitSampling) <;>
        try solve | simp [assess, dayAssessment, notSeparateReason, hi, hp, h1, h2, h3, h4]
      rcases limited with dailyItem | seriesItem
      · have ns := daily_not_series c.item dailyItem
        have d := hd dailyItem
        cases h5 : c.dailyAlreadyClaimed <;>
          simp [assess, dayAssessment, notSeparateReason, repeatAssessment, hi, hp,
            h1, h2, h3, h4, h5, dailyItem, ns, d, he]
      · have nd : isDaily c.item = false := by
          cases e : isDaily c.item
          · rfl
          · simp [daily_not_series _ e] at seriesItem
        have s := hs seriesItem
        cases h5 : c.seriesAlreadyClaimed <;>
          simp [assess, dayAssessment, notSeparateReason, repeatAssessment, hi, hp,
            h1, h2, h3, h4, h5, nd, seriesItem, s, he]
    apply eval _ _ (fun _ => dailyAny)
    · intro hs
      have nd : isDaily c.item = false := by
        cases e : isDaily c.item
        · rfl
        · simp [daily_not_series _ e] at hs
      have series : a.seriesId = c.seriesId := by simpa [sameLimitedFrame, item, nd, hs] using frame
      exact List.any_eq_true.mpr ⟨a, ha, by simp [item, series]⟩
    · cases hd : isDaily c.item
      · simp [sameLimitedFrame, item, hd] at frame
        exact Or.inr frame.1
      · exact Or.inl rfl

private theorem frame_symm (a b : Context) : sameLimitedFrame a b = sameLimitedFrame b a := by
  by_cases item : a.item = b.item
  · by_cases series : a.seriesId = b.seriesId
    · simp [sameLimitedFrame, item, series]
    · simp only [sameLimitedFrame, item, BEq.rfl, Bool.true_and,
        show (a.seriesId == b.seriesId) = false from by simpa using series,
        show (b.seriesId == a.seriesId) = false from by simpa using Ne.symm series]
  · simp only [sameLimitedFrame,
      show (a.item == b.item) = false from by simpa using item,
      show (b.item == a.item) = false from by simpa using Ne.symm item, Bool.false_and]

private theorem frame_eq (a b : Context) (h : sameLimitedFrame a b = true) :
    (fun x => sameLimitedFrame a x) = (fun x => sameLimitedFrame b x) ∧
      repeatAssessment a = repeatAssessment b := by
  have item : a.item = b.item := by
    by_cases eq : a.item = b.item
    · exact eq
    · simp [sameLimitedFrame, eq] at h
  refine ⟨funext fun x => ?_, by simp [repeatAssessment, item]⟩
  by_cases daily : isDaily b.item = true
  · simp [sameLimitedFrame, item, daily]
  · have series : isSeries b.item = true ∧ a.seriesId = b.seriesId := by
      simpa [sameLimitedFrame, item, daily] using h
    simp [sameLimitedFrame, item, series.2]

private def advance (seen : Context → Bool) (c : Context) (result : Assessment) : Context → Bool :=
  fun x => seen x || (result.notSeparate.isNone && sameLimitedFrame c x)

private def dayAssessments (seen : Context → Bool) : List Context → Option (List Assessment)
  | [] => some []
  | c :: cs => do
    let solo ← assess c
    let rest ← dayAssessments (advance seen c solo) cs
    return (if seen c && solo.notSeparate.isNone then repeatAssessment c else solo) :: rest

private theorem day_fold_projection (rows charged : List Context) (entries : List Assessment) :
    (rows.foldlM dayStep (charged, entries)).map Prod.snd =
      (dayAssessments (seenFrame charged) rows).map (entries ++ ·) := by
  induction rows generalizing charged entries with
  | nil => simp [dayAssessments]
  | cons c rest ih =>
    let updated := { c with
      dailyAlreadyClaimed := c.dailyAlreadyClaimed || charged.any (fun x => decide (x.item = c.item))
      seriesAlreadyClaimed := c.seriesAlreadyClaimed || charged.any
        (fun x => decide (x.item = c.item ∧ x.seriesId = c.seriesId)) }
    have effective : assess updated = dayAssessment (seenFrame charged c) c :=
      day_assessment_eq charged c
    rw [List.foldlM_cons]
    change ((do
      let a ← (do
        let r ← assess updated
        some (if r.notSeparate.isNone then charged ++ [updated] else charged, entries ++ [r]))
      rest.foldlM dayStep a) : Option _).map Prod.snd = _
    rw [effective]
    unfold dayAssessment
    cases hc : assess c with
    | none => simp [dayAssessments, hc]
    | some solo =>
      let emitted := if seenFrame charged c && solo.notSeparate.isNone then repeatAssessment c else solo
      let charged' := if emitted.notSeparate.isNone then charged ++ [updated] else charged
      change (rest.foldlM dayStep (charged', entries ++ [emitted])).map Prod.snd =
        (dayAssessments (seenFrame charged) (c :: rest)).map (entries ++ ·)
      rw [ih]
      have next : seenFrame charged' = advance (seenFrame charged) c solo := by
        funext x
        by_cases billable : solo.notSeparate.isNone = true
        · cases seen : seenFrame charged c with
          | false =>
            have eq : emitted = solo := by simp [emitted, seen]
            have nextCharged : charged' = charged ++ [updated] := by simp [charged', eq, billable]
            rw [nextCharged]
            simp [advance, seenFrame, billable, List.any_append, updated,
              sameLimitedFrame_flags]
          | true =>
            have covered : sameLimitedFrame c x = true → seenFrame charged x = true := by
              intro hx
              obtain ⟨prior, hp, hf⟩ := List.any_eq_true.mp seen
              exact List.any_eq_true.mpr ⟨prior, hp, congrFun (frame_eq prior c hf).1 x |>.trans hx⟩
            cases frame : sameLimitedFrame c x <;>
              simp [charged', emitted, seen, billable, advance, repeatAssessment, frame, covered]
        · have hn : solo.notSeparate.isNone = false := Bool.eq_false_iff.mpr billable
          simp [charged', emitted, hn, advance]
      rw [next]
      cases ht : dayAssessments (advance (seenFrame charged) c solo) rest <;>
        simp [dayAssessments, hc, ht, emitted, List.append_assoc]

private def respectsFrames (seen : Context → Bool) : Prop :=
  ∀ a b, sameLimitedFrame a b = true → seen a = seen b

private theorem advance_respects (seen : Context → Bool) (h : respectsFrames seen)
    (c : Context) (r : Assessment) : respectsFrames (advance seen c r) := by
  intro a b frame
  have eq := congrFun (frame_eq a b frame).1 c
  rw [frame_symm a c, frame_symm b c] at eq
  simp [advance, h a b frame, eq]

private theorem advance_comm (seen : Context → Bool) (a b : Context) (x y : Assessment) :
    advance (advance seen a x) b y = advance (advance seen b y) a x := by
  funext c
  simp only [advance]
  rw [Bool.or_assoc, Bool.or_assoc, Bool.or_comm (x.notSeparate.isNone && sameLimitedFrame a c)]

private def compatibleCharges (rows : List Context) : Prop :=
  ∀ a ∈ rows, ∀ b ∈ rows, conflictingCharge a b = false

private theorem dayAssessments_perm {xs ys : List Context} (p : xs.Perm ys)
    (compatible : compatibleCharges xs) (seen : Context → Bool) (hseen : respectsFrames seen)
    {out : List Assessment} (ok : dayAssessments seen xs = some out) :
    ∃ other, dayAssessments seen ys = some other ∧ out.Perm other := by
  induction p generalizing seen out with
  | nil => exact ⟨out, ok, .refl _⟩
  | @cons a xs ys _ ih =>
    cases hx : assess a with
    | none => simp [dayAssessments, hx] at ok
    | some x =>
      cases ht : dayAssessments (advance seen a x) xs with
      | none => simp [dayAssessments, hx, ht] at ok
      | some tail =>
        let emitted := if seen a && x.notSeparate.isNone then repeatAssessment a else x
        have eq : emitted :: tail = out := by simpa [dayAssessments, hx, ht, emitted] using ok
        subst out
        have comp : compatibleCharges xs := fun a ha b hb =>
          compatible a (by simp [ha]) b (by simp [hb])
        obtain ⟨other, result, perm⟩ := ih comp _ (advance_respects seen hseen a x) ht
        exact ⟨emitted :: other, by simp [dayAssessments, hx, result, emitted], perm.cons _⟩
  | swap a b tail =>
    cases ha : assess a with
    | none =>
      cases hb : assess b <;> simp [dayAssessments, ha, hb] at ok
    | some x =>
      cases hb : assess b with
      | none => simp [dayAssessments, ha, hb] at ok
      | some y =>
        rw [show dayAssessments seen (b :: a :: tail) = _ from rfl] at ok
        cases ht : dayAssessments (advance (advance seen b y) a x) tail with
        | none => simp [dayAssessments, ha, hb, ht] at ok
        | some rest =>
          have ht' : dayAssessments (advance (advance seen a x) b y) tail = some rest := by
            rwa [advance_comm]
          simp only [dayAssessments, ha, hb, ht, bind, Option.bind] at ok
          simp only [dayAssessments, ha, hb, ht', bind, Option.bind]
          refine ⟨_, rfl, ?_⟩
          rw [← Option.some.inj ok]
          have hf := frame_symm a b
          cases frame : sameLimitedFrame a b
          · have rev : sameLimitedFrame b a = false := hf.symm.trans frame
            simpa [advance, frame, rev] using
              (List.Perm.swap
                (if seen a && x.notSeparate.isNone then repeatAssessment a else x)
                (if seen b && y.notSeparate.isNone then repeatAssessment b else y) rest)
          · have rev : sameLimitedFrame b a = true := hf.symm.trans frame
            cases bx : x.notSeparate.isNone <;> cases by' : y.notSeparate.isNone
            · simp [advance, bx, by', List.Perm.swap]
            · simpa [advance, bx, by'] using
                (List.Perm.swap x (if seen b then repeatAssessment b else y) rest)
            · simpa [advance, bx, by'] using
                (List.Perm.swap (if seen a then repeatAssessment a else x) y rest)
            · have charge := compatible a (by simp) b (by simp)
              have eq : x = y := by simpa [conflictingCharge, frame, ha, hb, bx, by'] using charge
              have repeatEq := (frame_eq a b frame).2
              have seenEq := hseen a b frame
              simp [advance, frame, rev, by', eq, repeatEq, seenEq]
  | trans p q ih₁ ih₂ =>
    obtain ⟨mid, result, hmid⟩ := ih₁ compatible seen hseen ok
    have comp : compatibleCharges _ := fun a ha b hb =>
      compatible a (p.mem_iff.mpr ha) b (p.mem_iff.mpr hb)
    obtain ⟨other, result', hout⟩ := ih₂ comp seen hseen result
    exact ⟨other, result', hmid.trans hout⟩

private theorem assessDayCore_perm {xs ys : List Context} {out : List Assessment}
    (p : xs.Perm ys) (ok : assessDayCore xs = some out) :
    ∃ other, assessDayCore ys = some other ∧ out.Perm other := by
  have conflict : conflictingLimitedCharges xs = false := by
    cases h : conflictingLimitedCharges xs <;> simp_all [assessDayCore]
  have comp : compatibleCharges xs := by
    intro a ha b hb
    exact Bool.eq_false_iff.mpr (List.any_eq_false.mp
      (Bool.eq_false_iff.mpr (List.any_eq_false.mp conflict a ha)) b hb)
  have eval (rows : List Context) (c : conflictingLimitedCharges rows = false) :
      assessDayCore rows = dayAssessments (fun _ => false) rows := by
    have proj := day_fold_projection rows [] []
    have empty : seenFrame [] = fun _ => false := rfl
    rw [empty] at proj
    cases hf : rows.foldlM dayStep ([], []) <;>
      cases ht : dayAssessments (fun _ => false) rows <;>
      simp_all [assessDayCore]
  rw [eval xs conflict] at ok
  rw [eval ys ((conflictingLimitedCharges_perm p).symm.trans conflict)]
  exact dayAssessments_perm p comp _ (fun _ _ _ => rfl) ok

private theorem dayContexts_perm {xs ys accepted : List Context} (p : xs.Perm ys)
    (reading : Option D400Reading) (ok : dayContexts xs reading = some accepted) :
    ∃ other, dayContexts ys reading = some other ∧ accepted.Perm other := by
  have mixed := mixedD400_perm p
  have base := p.all_eq (f := mixedBaseOnly)
  cases hx : mixedD400 xs
  · have hy := mixed.symm.trans hx
    simp [dayContexts, hx] at ok
    subst accepted
    exact ⟨ys, by simp [dayContexts, hy], p⟩
  · have hy := mixed.symm.trans hx
    cases reading with
    | none => simp [dayContexts, hx] at ok
    | some reading =>
      cases hbase : xs.all mixedBaseOnly
      · simp [dayContexts, hx, hbase] at ok
      · have hbase' := base.symm.trans hbase
        cases reading with
        | perItem =>
          simp [dayContexts, hx, hbase] at ok
          subst accepted
          exact ⟨ys, by simp [dayContexts, hy, hbase'], p⟩
        | perDivision method =>
          simp [dayContexts, hx, hbase] at ok
          subst accepted
          exact ⟨_, by simp [dayContexts, hy, hbase'], p.filter _⟩

/-- 成功する採取日では、読みを固定して並べ替えても内訳の多重集合が等しい。 -/
theorem assessDay_perm {xs ys : List Context} {out : List Assessment}
    {reading : Option D400Reading} (p : xs.Perm ys) (ok : assessDay xs reading = some out) :
    ∃ other, assessDay ys reading = some other ∧ out.Perm other := by
  obtain ⟨rows, accepted, result⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨otherRows, accepted', perm⟩ := dayContexts_perm p reading accepted
  obtain ⟨other, assessed, outPerm⟩ := assessDayCore_perm perm result
  exact ⟨other, by simp [assessDay, accepted', assessed], outPerm⟩

/-- 採取の内訳の多重集合が等しいので、合計点も等しい。 -/
theorem assessDay_total_perm {xs ys : List Context} {reading : Option D400Reading} (p : xs.Perm ys) :
    (assessDay xs reading).map (fun rows => (rows.map Assessment.total).sum) =
      (assessDay ys reading).map (fun rows => (rows.map Assessment.total).sum) := by
  cases hx : assessDay xs reading with
  | none =>
    cases hy : assessDay ys reading with
    | none => rfl
    | some other =>
      obtain ⟨_, eq, _⟩ := assessDay_perm p.symm hy
      simp [hx] at eq
  | some out =>
    obtain ⟨other, eq, perm⟩ := assessDay_perm p hx
    simp only [eq, Option.map_some, Option.some.injEq]
    have sums : ∀ {a b : List Nat}, a.Perm b → a.sum = b.sum := by
      intro a b h
      induction h with
      | nil => rfl
      | cons _ _ ih => simp [ih]
      | swap => simp [Nat.add_left_comm]
      | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact sums (perm.map Assessment.total)

/-- 検査通則の第４節に引き渡す。別算定しない採取を種類数に含めない。
Ｅ４００のフィルムは第４節の置換対象に混ぜず、呼出元で別に合算する。 -/
def Assessment.toCollection (a : Assessment) (kind : Nat) : Option Examinations.TestCharge :=
  if a.notSeparate.isSome then none else some { kind := kind, scheduledPoints := a.total - a.film }

inductive IncludedService where
  | cerebrospinalPressure | fluoroscopy | ecg | ultrasound | simpleFluidTest
  | contrastInjection | contrastImaging | xrayDiagnosis | sentinelDye
  deriving DecidableEq, Repr

/-- 包括範囲。false だけでは当該費用の別算定可否を決定しない。 -/
def serviceIncluded (c : Context) (s : IncludedService) : Bool :=
  match s with
  | .cerebrospinalPressure => decide (c.item ∈ [.lumbarPuncture, .thoracicPuncture, .cervicalPuncture])
  | .fluoroscopy => decide (c.item = .percutaneousNeedleBiopsy ∨ c.item = .adrenalVenousSampling)
  | .ecg | .ultrasound => decide (c.item = .percutaneousNeedleBiopsy)
  | .simpleFluidTest => decide (c.item = .pleuralAsciticFluid)
  | .contrastInjection | .contrastImaging | .xrayDiagnosis => decide (c.item = .adrenalVenousSampling)
  | .sentinelDye => decide (c.item = .sentinelCombined ∨ c.item = .sentinelSingle)

private def req (item : Item) : Context := { item := item }
example : points (req .venousBlood) = some 40 := by decide
example : points { req .venousBlood with ageYears := 5 } = some 75 := by decide
example : points { req .venousBlood with ageYears := 6 } = some 40 := by decide
example : points { req .otherBlood with ageYears := 5 } = some 41 := by decide
example : points { req .venousBlood with inpatient := true } = some 0 := by decide
example : points { req .arterialBlood with bloodCircuitSampling := true } = some 0 := by decide
example : points { req .lymphNodeNeedleBiopsy with duringSurgery := true } = some 0 := by decide
example : points { req .jointPuncture with commonProcedureClaimedSameDay := true } = some 0 := by decide
example : points { req .jointPuncture with ageYears := 2 } = some 200 := by decide
example : points { req .jointPuncture with ageYears := 3 } = some 100 := by decide
example : points { req .jointPuncture with sides := .both, ageYears := 2 } = some 400 := by decide
example : points { req .ventricularPuncture with ageYears := 5 } = some 700 := by decide
example : points { req .lumbarPuncture with ageYears := 5 } = some 412 := by decide
example : points { req .marrowBiopsy with ageYears := 5 } = some 830 := by decide
example : points (req .sentinelCombined) = none := by decide
example : points { req .sentinelCombined with facilityStandardNotified := true, breastCancerPatient := true, radioisotopeUsed := true, dyeUsed := true } = some 5000 := by decide
example : points { req .sentinelSingle with facilityStandardNotified := true, breastCancerPatient := true, dyeUsed := true } = some 3000 := by decide
example : points { req .sentinelSingle with facilityStandardNotified := true, breastCancerPatient := true, radioisotopeUsed := true, dyeUsed := true } = none := by decide
example : points (req .transjugularLiverBiopsy) = none := by decide
example : points { req .transjugularLiverBiopsy with facilityStandardNotified := true } = some 13000 := by decide
example : points { req .prostateMriUltrasoundFusion with facilityStandardNotified := true } = none := by decide
example : points { req .prostateMriUltrasoundFusion with facilityStandardNotified := true, designatedProstatePatient := true } = some 8210 := by decide
example : points { req .endoscopicBiopsy with organs := [1, 1, 2] } = some 620 := by decide
example : points { req .endoscopicBiopsy with organs := [] } = none := by decide
example : points { req .transbronchialLungBiopsy with guideSheathUltrasoundPerformed := true } = some 5300 := by decide
example : points { req .transbronchialLungBiopsy with guideSheathUltrasoundPerformed := true, probeConfocalEndomicroscopy := true } = some 6300 := by decide
example : points { req .transbronchialLungBiopsy with ctFluoroscopicBronchoscopy := true } = none := by decide
example : points { req .transbronchialLungBiopsy with ctFluoroscopicBronchoscopy := true, ctFluoroscopyStandardNotified := true, probeConfocalEndomicroscopy := true } = some 7300 := by decide
example : points { req .virtualBronchoscopyBiopsy with guideSheathUltrasoundPerformed := true } = some 5500 := by decide
example : points (req .transbronchialCryobiopsy) = none := by decide
example : points { req .parietalPleuralCryobiopsy with facilityStandardNotified := true } = some 15800 := by decide
example : points { req .thoracotomyTissue with ageYears := 5 } = some 11070 := by decide
example : points { req .myocardiumTissue with ageYears := 5 } = some 6100 := by decide
example : points { req .pleuralAsciticFluid with ageYears := 5 } = some 280 := by decide
example : points { req .anteriorChamberFluid with ageYears := 5 } = some 594 := by decide
example : points { req .adrenalVenousSampling with ageYears := 5, filmPoints := 25 } = some 5825 := by decide
example : points { req .gastricDuodenalFluid with seriesAlreadyClaimed := true } = some 0 := by decide
private def adultMixedD400 : List Context := [req .venousBlood, req .otherBlood]

/-- 両方式を一回ずつ実施した最小の合成日における日次本体点数の集合。 -/
theorem adult_mixed_d400_points (points : Nat) :
    (∃ reading : D400Reading, (assessDay adultMixedD400 (some reading)).map
      (fun rows => (rows.map Assessment.base).sum) = some points) ↔
      points = 46 ∨ points = 40 ∨ points = 6 := by
  constructor
  · rintro ⟨reading, h⟩
    cases reading with
    | perItem => exact Or.inl (Option.some.inj h).symm
    | perDivision method =>
      cases method
      · exact Or.inr (Or.inl (Option.some.inj h).symm)
      · exact Or.inr (Or.inr (Option.some.inj h).symm)
  · rintro (rfl | rfl | rfl)
    · exact ⟨.perItem, rfl⟩
    · exact ⟨.perDivision .venous, rfl⟩
    · exact ⟨.perDivision .other, rfl⟩

example (reading : D400Reading) :
    Sanri.Logic.DeterminesAt [d400ReadingRule reading] adultMixedD400 := by
  cases reading with
  | perItem => exact d400_reading_determines rfl
  | perDivision method => cases method <;> exact d400_reading_determines rfl

example (reading : D400Reading) :
    ((assessDay [req .venousBlood] (some reading)).map (fun rows =>
      (rows.map Assessment.total).sum)) = some 40 ∧
    ((assessDay [req .otherBlood] (some reading)).map (fun rows =>
      (rows.map Assessment.total).sum)) = some 6 := by
  rw [assessDay_single_method (contexts := [req .venousBlood]) _ rfl,
    assessDay_single_method (contexts := [req .otherBlood]) _ rfl]
  decide

example : assessDay [{ req .venousBlood with ageYears := 5 },
    { req .otherBlood with ageYears := 5 }] (some .perItem) = none := by decide

example : assessDay [req .venousBlood, req .otherBlood] = none := by decide
example :
    let a := req .arterialBlood
    let b := { a with ageYears := 5 }
    assessDay [a, b] = none ∧ assessDay [b, a] = none := by decide
example :
    let a := req .adrenalVenousSampling
    let b := { a with filmPoints := 25 }
    assessDay [a, b] = none ∧ assessDay [b, a] = none := by decide
/-- 共通の日次枠、別の一連枠、既算定、手術中の採取を混ぜた合成日。 -/
example :
    let daily := req .venousBlood
    let prior := { daily with dailyAlreadyClaimed := true }
    let series := { req .gastricDuodenalFluid with seriesId := 2 }
    let bundled := { req .lumbarPuncture with duringSurgery := true }
    ((assessDay [daily, prior, series, bundled, daily]).bind fun a =>
      (assessDay [bundled, daily, daily, series, prior]).map a.isPerm) = some true := by decide
example : ((assess { req .venousBlood with duringSurgery := true }).bind
    (fun a => a.toCollection 400)) = none := by decide
example : ((assess { req .adrenalVenousSampling with filmPoints := 25 }).bind
    (fun a => a.toCollection 419)).map Examinations.TestCharge.scheduledPoints = some 4800 := by decide
example : serviceIncluded (req .sentinelSingle) .sentinelDye = true := by decide
example : serviceIncluded (req .percutaneousNeedleBiopsy) .ultrasound = true := by decide

end Sanri.MedicalFee.SpecimenCollection
