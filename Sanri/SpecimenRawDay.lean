import Sanri.SpecimenSelectionGeneration
import Sanri.SpecimenRawIndividual

namespace Sanri.MedicalFee.SpecimenRawDay

open Sanri.History Sanri.Logic SpecimenCrossDivision

inductive Item where
  | urine (context : D000.Context)
  | specialUrine (item : UrineFecalTests.UrineSpecial)
  | sediment (method : UrineSediment.Method)
  | fecal (item : UrineFecalTests.Fecal)
  | punctureFluid (item : D004.Item)
  | tumorTissue (item : D004Tumor.Item)
  | morphology (context : BloodMorphology.Context)
  | chemistry (item : BloodChemistry.Item)
  | ketone (item : BloodChemistryFurther.Item)
  | coagulation (item : D006.Item)
  | endocrine (item : D008.Item)
  | geneticDisease (disease : Nat)
  | alpPag
  | tumorMarker (item : D009.Item)
  /-- D011の項3に該当すると確認したRh因子。 -/
  | rhFactor (factor : Nat)
  | hepatitis (item : D013.Item)
  | specificIge (antigen : Option Nat)
  | viralTiter (target : D012.Target)
  | classTiter (target : D012.Target) (antibody : D012.AntibodyClass)
  | autoantibody (item : D014.Item)
  | individual (test : SpecimenJudgment.Test)
  | other (key : SpecimenSelectionInventory.ItemKey)

def Item.supported : Item → Bool
  | .urine _ => true
  | .specialUrine i =>
    match i with
    | .trypsinogen2
    | .prostaglandinEMajorMetabolite | .lFabp | .ngal | .proteinImmunology | .other _ => false
    | _ => true
  | .sediment _ => true
  | .fecal i => decide (i ≠ .calprotectin)
  | .punctureFluid i =>
    match i with
    | .jointFluid | .phosphoTau | .amyloidRatio | .phosphoTauAmyloidRatio
    | .csfImmunology | .csfSmear | .other => false
    | _ => true
  | .tumorTissue _ => true
  | .morphology c => [BloodMorphology.Item.completeBloodCount, .eosinophilCount,
      .automatedDifferential, .microscopicDifferential, .esr].contains c.item
  | .chemistry i => [BloodChemistry.Item.bun, .uricAcid, .glucose, .ast, .alt, .creatinine,
      .totalProtein, .albumin, .gammaGT, .calcium, .ionizedCalcium,
      .uibcColorimetric, .tibcColorimetric, .hdlCholesterol, .ldlCholesterol,
      .totalCholesterol, .proteinFractionation, .totalBilirubin, .alp, .cholinesterase,
      .triglycerides, .ld, .ck, .sodium, .chloride, .potassium].contains i
  | .ketone i => [.ketoneBodies, .ketoneFractions].contains i
  | .coagulation i => [D006.Item.antithrombinActivity, .pic, .dDimer,
      .tat, .prothrombinFragment].contains i
  | .endocrine i => [D008.Item.fsh, .lh, .cortisol, .bap].contains i
  | .alpPag | .geneticDisease _ => true
  | .tumorMarker i => [4, 5, 13].contains i.number && i.variant == 0
  | .rhFactor _ => true
  | .hepatitis i => [D013.Item.hbsAntigen, .hbsAntibody, .hbeAntigen, .hbeAntibody, .hcvAntibody,
      .hbcAntibody, .hbcIgM, .haAntibody, .haIgM].contains i
  | .specificIge _ => true
  | .viralTiter t => [D012.Target.rubella, .measles, .mumps, .cytomegalovirus].contains t
  | .classTiter t a =>
    [D012.Target.rubella, .measles, .mumps, .cytomegalovirus].contains t &&
      [D012.AntibodyClass.igg, .igm].contains a
  | .autoantibody i => [D014.Item.rnpQuant, .smQuant, .ssbQuant].contains i
  | .individual _ => true
  | .other _ => false

/-- 令和8年告示71号・別表第九の二。項や枝を識別できる型だけを使う。
`none` はこの経路で照合できない検査。加算用の同一項目IDは別に保持する。 -/
def Item.rapidListed : Item → Option Bool
  | .urine _ => some true
  | .sediment m => some (m == .microscopy)
  | .fecal i => SpecimenRapidDesignation.fecal i
  | .morphology c => (SpecimenRapidDesignation.Entry.morphology c.item).listed
  | .coagulation i => (SpecimenRapidDesignation.Entry.coagulation i).listed
  -- 別表第九の二の六とD007(1)では単独のクロールも同じ項目。
  | .chemistry i => (SpecimenRapidDesignation.Entry.chemistry i).listed
  | .endocrine i => (SpecimenRapidDesignation.Entry.endocrine i).listed
  | .tumorMarker i => (SpecimenRapidDesignation.Entry.marker i).listed
  | .individual test =>
    if SpecimenRapidDesignation.listedDivision test.major test.suffix then none else some false
  | .other _ => none
  | _ => some false

inductive RapidDayPath where
  | raw | individual | unavailable
  deriving DecidableEq

/-- 指定表の対応項目を日次の実施料経路へ振り分ける。 -/
def rapidDayPath : SpecimenRapidDesignation.Entry → RapidDayPath
  | .urine | .sediment | .fecal _ => .raw
  | .morphology .hemoglobinA1c => .individual
  | .morphology i => if (Item.morphology { item := i }).supported then .raw else .unavailable
  | .chemistry i => if (Item.chemistry i).supported then .raw else .unavailable
  | .coagulation i => if (Item.coagulation i).supported then .raw else .individual
  | .endocrine _ | .marker _ | .protein _ | .microscopy _ | .glycatedAlbumin => .individual

example : SpecimenRapidDesignation.table.flatten.length = 42 ∧
    SpecimenRapidDesignation.table.flatten.all
      (fun e => [RapidDayPath.raw, .individual].contains (rapidDayPath e)) = true := by decide

/-- D007(28)の分析成分か、独立した項1の検査か。 -/
inductive ElectrolyteMeasurement where
  | independent | bloodGasComponent
  deriving DecidableEq, Repr

private def electrolyte (item : BloodChemistry.Item) : Bool :=
  [.sodium, .chloride, .potassium].contains item

/-- D007の併測について試す単位。条項ごとに指定する。 -/
inductive CotestReading where
  | simultaneous | specimen | day
  deriving DecidableEq

def CotestReading.matches (reading : CotestReading) (a b : Performance α) : Option Bool :=
  match reading with
  | .simultaneous => a.simultaneousWith b
  | .specimen => a.sameSpecimen b
  | .day => some (a.site == b.site)

theorem cotest_reading_agrees (a b : Performance α)
    (simultaneous : a.simultaneousWith b = some true)
    (specimen : a.sameSpecimen b = some true) (day : (a.site == b.site) = true)
    (reading : CotestReading) : reading.matches a b = some true := by
  cases reading <;> simp [CotestReading.matches, simultaneous, specimen, day]

theorem cotest_reading_members (anchor : Performance α) (rows : List (Performance α))
    (simultaneous : ∀ row ∈ rows, anchor.simultaneousWith row = some true)
    (specimen : ∀ row ∈ rows, anchor.sameSpecimen row = some true)
    (day : ∀ row ∈ rows, (anchor.site == row.site) = true) (reading : CotestReading) :
    rows.filterM (reading.matches anchor) = some rows := by
  have all : ∀ row ∈ rows, reading.matches anchor row = some true :=
    fun row member => cotest_reading_agrees anchor row
      (simultaneous row member) (specimen row member) (day row member) reading
  have loop (xs acc : List (Performance α))
      (matched : ∀ row ∈ xs, reading.matches anchor row = some true) :
      List.filterAuxM (reading.matches anchor) xs acc = some (xs.reverse ++ acc) := by
    induction xs generalizing acc with
    | nil => rfl
    | cons x xs ih =>
      have hx := matched x (by simp)
      have step := ih (x :: acc) (fun y hy => matched y (by simp [hy]))
      simp [List.filterAuxM, hx, step, List.reverse_cons, List.append_assoc]
  simp [List.filterM, loop rows [] all]

inductive HepatitisCountReading where
  | performed | retained

/-- 方法をまとめる一連の条項。同じ一連でもD016は項ごとに別とする。 -/
private def seriesRule (test : SpecimenJudgment.Test) : Option (BundleRoute × SourceRef) :=
  if test.major == 16 && test.suffix == 0 && [2, 4, 5].contains test.number then
    some (⟨16, test.number, .series⟩, D016.seriesRule.source)
  else if test.major == 17 && test.suffix == 0 then
    some (⟨17, 0, .series⟩, D017.oneExamination.source)
  else if test == D021.judgmentTest then
    some (⟨21, 0, .series⟩, D021.indication.source)
  else none

/-- 検査一覧と、その日を評価するための確認済みの入力。
判断料の対象一覧と加算の検査一覧は実施から組み立てる。採取条件・履歴は別入力。 -/
structure Input where
  judgment : SpecimenJudgment.OutpatientDay
  additions : SpecimenOutpatientDay.AdditionContext
  rows : List (Performance Item)
  collections : List SpecimenCollection.Context
  collectionHistoryConfirmed : Bool
  d400Reading : Option SpecimenCollection.D400Reading := none
  eligible : Nat → Option Bool
  chemistryFacts : Nat → BloodChemistry.Draw
  /-- 実施IDごとの確認。同じ採血・同時実施でも血液ガス分析の構成測定とは限らない。 -/
  electrolyteMeasurement : Nat → Option ElectrolyteMeasurement := fun _ => none
  cholesterolReading : Option CotestReading := none
  proteinReading : Option CotestReading := none
  ketoneReading : Option CotestReading := none
  /-- D013注の件数に併施選択で除外した実施を含めるか。 -/
  hepatitisCountReading : Option HepatitisCountReading := none
  /-- D013(3)の対象治療、治療開始前、再活性化確認という目的の外部確認。 -/
  hepatitisReactivation : Nat → Option Bool := fun _ => none
  /-- 当該実施の同時測定に関係する全記録を rows に収録したことの外部確認。 -/
  hepatitisScreenSurveyConfirmed : Nat → Option Bool := fun _ => none
  /-- 現在評価する候補を含まない、患者通算の算定履歴。 -/
  hepatitisScreenClaims : Option (ClaimHistory D013.Item) := none
  coverage : SpecimenJudgment.Test → SpecimenJudgment.IncludedTest
  excludedJudgmentCandidate : Option Bool
  /-- 当日の実施IDに対応する確認済みの加算条件。none は候補なしを確認済み。 -/
  emergency : Nat → Option SpecimenOutpatientDay.EmergencyTest
  rapid : Nat → Option SpecimenOutpatientDay.RapidTest
  /-- 一覧から指定を導出できない実施の確認入力。some none は確認済み指定外。 -/
  rapidDesignation : Nat → Option (Option Nat) := fun _ => none
  /-- 非採用又は通知(2)に列挙されない包括での項目数の扱い。 -/
  rapidOtherBasis : Nat → Option Bool := fun _ => none
  /-- D012(6)アの治療上の必要性。実施IDごとの外部判断。 -/
  viralTreatmentNecessary : Nat → Option Bool := fun _ => none
  /-- D009の診断期の医学的評価と算定履歴。実施に対応する患者の確認を受ける。 -/
  markerAssessment : Performance D009.Item → Option D009.DiagnosticAssessment := fun _ => none
  markerEpisode : Performance D009.Item → Option D009.DiagnosticEpisode := fun _ => none
  /-- 計画的な治療管理が進行中かの確認。B001-3の算定経路は別途確認する。 -/
  markerPlannedManagement : Performance D009.Item → Option Bool := fun _ => none
  /-- 患者・機関・日・採血IDごとのD006-27注1・2対象検査の全実施一覧。 -/
  plasmaDrawCoverage : Site × Nat → Option (List (Performance D006PlasmaPanel.DrawItem)) :=
    fun _ => none
  /-- D014注1の適用群が当日の入力に収まるとの確認。 -/
  autoantibodyDayConfirmed : Bool := false
  /-- D007のPAG法とD008のBAPが通知D008(16)の併施範囲に入るか。 -/
  alpPaired : Option Bool := none
  /-- D001の通知条件を、同じ原実施に結び付けた既存の区分入力で確認する。 -/
  specialUrineFacts : (p : Performance UrineFecalTests.UrineSpecial) →
    Option { ctx : D001.Context // ctx.performance = p ∧ D001.Eligible ctx } := fun _ => none
  /-- 鏡検とフローの二件が通知の併施範囲に入るか。 -/
  sedimentPaired : Option Bool := none
  sedimentFacts : (p : Performance UrineSediment.Method) → (paired : Bool) →
    Option { ctx : UrineSediment.Context // ctx.performance = p ∧
      ctx.d017 = some .noCombinedPerformance ∧
      ctx.otherSedimentPerformed = some paired ∧ UrineSediment.InScope p.item ctx } :=
    fun _ _ => none
  fecalFacts : (p : Performance UrineFecalTests.Fecal) →
    Option { ctx : D003.Context // ctx.performance = p ∧ D003.Eligible ctx } := fun _ => none
  punctureFluidFacts : (p : Performance D004.Item) →
    Option ({ ctx : D004.Context // ctx.item = p.item ∧ D004.Eligible ctx } ×
      SpecimenJudgment.Category) := fun _ => none
  /-- 疾患分類と検査法を原実施に対応付け、採取単位の主検査を指定する。 -/
  geneticExamination : (p : Performance Nat) →
    Option { e : D006Genetic.Examination // e.performance = p } := fun _ => none
  geneticPrincipal : Nat → Option Nat := fun _ => none
  geneticContext : Nat → Option D006Genetic.Context := fun _ => none
  geneticEligible : (ctx : D006Genetic.Context) →
    Option (PLift (D006Genetic.Eligible ctx)) := fun _ => none
  /-- 同じ採取の原実施を、確認済みの同一がん種・検査種の群に対応付ける。 -/
  tumorTissueGroup : (rows : List (Performance D004Tumor.Item)) →
    Option { g : D004Tumor.Group // g.Valid ∧ g.tests.map (·.test.performance) = rows } :=
    fun _ => none
  /-- 同一採取に複数がん種があるときの、がん種別に確認した分類。 -/
  tumorTissueGroups : (rows : List (Performance D004Tumor.Item)) →
    Option { gs : List D004Tumor.Group //
      (∀ g ∈ gs, g.Valid) ∧ (gs.map (·.cancer)).Nodup ∧
      (gs.flatMap fun g => g.tests.map (·.test.performance)).Perm rows } :=
    fun _ => none
  tumorSensitivityFacts : (p : Performance D004Tumor.Item) →
    Option ({ ctx : D004Tumor.Classified // ctx.test.performance = p ∧ D004Tumor.Eligible ctx } ×
      SpecimenJudgment.Category) := fun _ => none
  /-- 区分別に確認し、原実施の全識別情報と照合できる個別評価。 -/
  individualFacts : Nat → Option Individual := fun _ => none
  /-- 当日の候補を含め、個別料を変更する別の適用群がないことの確認。
  区分別コンテキストで処理済みの条件は、その確認内容を含む。 -/
  individualStandalone : Nat → Option Bool := fun _ => none
  /-- 対象外群の確認。空リストは非発動。発動した各群には当日実施の範囲と採用IDを渡す。 -/
  outsideSelection : String → Option (List (List Nat × List Nat)) := fun _ => none
  /-- 照合済みの当月・当日以前の実施。日次の点数には加えない。 -/
  outsideMonthRows : List SpecimenSelectionGeneration.Row := []
  /-- 単位が未確定の併施群の読み。条項が同時・同一検体を指定する場合はその指定を使う。 -/
  selectionReading : String → Option CotestReading := fun _ => none
  /-- 医学的条件の確認。実施IDを昇順に揃えた群ごとに与える。 -/
  selectionCondition : String → List Nat → Option Bool := fun _ _ => none
  /-- 追加登録した群の共通採否。適用群の実施では未確認を許さない。 -/
  selectionKeep : Nat → Option Bool := fun _ => none
  /-- 通則8の併施単位。some none は同一検体の方式違いと併施していないことの確認。 -/
  general8Cotest : Nat → Option (Option Nat) := fun _ => none
  /-- 一連の院内履歴を確認し、原実施群から今回算定候補を選べることを確認する。 -/
  seriesConfirmed : BundleKey → Bool := fun _ => false
  /-- D019項1〜3の一検査で感受性を調べた菌種の確認済み識別子。 -/
  susceptibilitySpecies : Nat → Option (List Nat) := fun _ => none
  /-- D020の当日の採取群ID。読みは採取群ごとに指定する。 -/
  mycobacterialGroup : Nat → Option Nat := fun _ => none
  mycobacterialReading : Nat → Option D020.CollectionReading := fun _ => none
  /-- D006-24(2)の併施範囲を確認した当日の候補。 -/
  lungPanelTogether : List (D006Targeted.LungPanel.Context ×
    List (Performance D006Targeted.LungPanel.Counterpart)) := []
  /-- 共通採否を反映した区分コンテキストで適格性を再確認する。 -/
  lungPanelEligible : (ctx : D006Targeted.LungPanel.Context) →
    Option (PLift (D006Targeted.LungPanel.Eligible ctx)) := fun _ => none
  /-- 検体検査に伴うことを確認した採取。右辺は対応する検査の実施ID。 -/
  collectionRows : List (Performance SpecimenCollection.Context × Nat) := []
  /-- 区分別の適格性と、採取・処置の適用群を確認済みか。 -/
  collectionFactsConfirmed : Nat → Option Bool := fun _ => none

def Input.site (c : Input) : Site := c.judgment.day.site

def Input.Supported (c : Input) : Prop :=
  ∀ row ∈ c.rows, row.item.supported = true

private def Input.morphology (c : Input) : List (Performance BloodMorphology.Context) :=
  c.rows.filterMap fun p => match p.item with
    | .morphology ctx => some { p with item := ctx }
    | _ => none

private def Input.chemistry (c : Input) : List (Performance BloodChemistry.Item) :=
  c.rows.filterMap fun p => match p.item with
    | .chemistry i =>
      if !electrolyte i || c.electrolyteMeasurement p.id == some .independent then
        some { p with item := i }
      else none
    | _ => none

private def Input.urine (c : Input) : List D000.Context :=
  c.rows.filterMap fun p => match p.item with
    | .urine ctx => some { ctx with performance := { p with item := () } }
    | _ => none

private def Input.specialUrine (c : Input) : List (Performance UrineFecalTests.UrineSpecial) :=
  c.rows.filterMap fun p => match p.item with
    | .specialUrine i => some { p with item := i }
    | _ => none

private def specialUrinePoints (ctx : D001.Context) : Option Nat :=
  match UrineFecalTests.assess (D001.legacyInput ctx) with
  | some (.charged charge) => some charge.base
  | _ => none

theorem special_urine_projection (ctx : D001.Context) (eligible : D001.Eligible ctx)
    (points : Nat) : specialUrinePoints ctx = some points ↔ Satisfies D001.rules ctx points := by
  rw [D001.satisfies_iff]
  simp only [eligible.1, true_and, specialUrinePoints]
  cases h : UrineFecalTests.assess (D001.legacyInput ctx) with
  | none => simp
  | some assessment =>
    cases assessment with
    | onlyMainD017 => simp
    | requiresReference _ _ => simp
    | charged charge =>
      obtain ⟨⟨p, hp⟩, _⟩ := D001.determines ctx eligible
      have eq := (D001.satisfies_iff ctx p).mp hp
      rw [h] at eq
      have hc : charge = ⟨p, 0⟩ := by simpa using eq.2
      subst charge
      simp

private def Input.sediment (c : Input) : List (Performance UrineSediment.Method) :=
  c.rows.filterMap fun p => match p.item with
    | .sediment method => some { p with item := method }
    | _ => none

private def Input.fecal (c : Input) : List (Performance UrineFecalTests.Fecal) :=
  c.rows.filterMap fun p => match p.item with
    | .fecal i => some { p with item := i }
    | _ => none

private def sedimentContext (p : Performance UrineSediment.Method) : UrineSediment.Context :=
  ⟨p, none, none, none, none, none, none, []⟩

private def Input.sedimentGroups (c : Input) : Option (List ChoiceGroup) := do
  match c.sediment with
  | [] | [_] => some []
  | [a, b] =>
    if a.item = b.item then none else
    if !(← c.sedimentPaired) then some [] else do
      let (microscopy, flow) := if a.item = .microscopy then (a, b) else (b, a)
      let group ← sedimentMethodGroup (sedimentContext microscopy) (sedimentContext flow)
      return [group]
  | _ => none

private def sedimentCharge (ctx : UrineSediment.Context) : Option UrineFecalTests.Charge :=
  match UrineFecalTests.assess (UrineSediment.legacyInput ctx.performance.item ctx false) with
  | some (.charged charge) => some charge
  | _ => none

theorem sediment_projection (ctx : UrineSediment.Context)
    (scope : UrineSediment.InScope ctx.performance.item ctx)
    (isolatedFromD017 : ctx.d017 = some .noCombinedPerformance) (charge : UrineFecalTests.Charge) :
    sedimentCharge ctx = some charge ↔
      Satisfies (UrineSediment.resultRules ctx.performance.item) ctx (some charge) := by
  have absent : ¬ UrineSediment.PreferD017 ctx := by
    simp [UrineSediment.PreferD017, isolatedFromD017]
  rw [UrineSediment.satisfies_iff]
  simp [scope, UrineSediment.LegacyResult, UrineSediment.LegacyAssessment, absent]
  unfold sedimentCharge
  split <;> simp_all

theorem fecal_projection (ctx : D003.Context) (eligible : D003.Eligible ctx) (points : Nat) :
    UrineFecalTests.fecalPoints ctx.performance.item = points ↔ Satisfies D003.rules ctx points := by
  rw [D003.satisfies_iff]
  change _ ↔ D003.Eligible ctx ∧ some (UrineFecalTests.Assessment.charged ⟨_, 0⟩) = some (UrineFecalTests.Assessment.charged ⟨_, 0⟩)
  simp [eligible]

private def Input.punctureFluid (c : Input) : List (Performance D004.Item) :=
  c.rows.filterMap fun p => match p.item with
    | .punctureFluid i => some { p with item := i }
    | _ => none

theorem puncture_fluid_projection (ctx : D004.Context) (eligible : D004.Eligible ctx)
    (points : Nat) : D004.scheduled ctx = some points ↔ Satisfies D004.rules ctx points := by
  rw [D004.satisfies_iff, and_iff_right eligible]

/-- 同じ同時実施群は最小の実施IDから一度だけ列挙する。 -/
private def CotestReading.generationReading : CotestReading → SpecimenSelectionGeneration.Reading
  | .simultaneous => .simultaneous
  | .specimen => .specimen
  | .day => .day

private def generateGroups (clause : String) (rows : List (Performance α)) (key : α → String)
    (division : String) (reading : Option CotestReading := none) :
    Option (List SpecimenSelectionGeneration.Instance) := do
  let entry ← SpecimenSelectionInventory.inventory.find? (·.id == clause)
  let indexed := rows.map fun row => { row with item := (division, key row.item) }
  (SpecimenSelectionGeneration.generate entry indexed
    (fun _ => reading.map CotestReading.generationReading)).toOption

private def groupProjection (generated : SpecimenSelectionGeneration.Instance)
    (existing : ChoiceGroup) : Option ChoiceGroup :=
  let ids := generated.members.map Performance.id
  if generated.limit == existing.count && ids.isPerm existing.members then
    some { existing with members := ids }
  else none

private theorem group_projection_spec
    {generated : SpecimenSelectionGeneration.Instance} {existing projected : ChoiceGroup}
    (h : groupProjection generated existing = some projected) :
    projected.source = existing.source ∧ projected.count = generated.limit ∧
      projected.members = generated.members.map Performance.id ∧
      projected.members.Perm existing.members := by
  unfold groupProjection at h
  dsimp only at h
  split at h
  · rename_i agreed
    simp only [Bool.and_eq_true, beq_iff_eq, List.isPerm_iff] at agreed
    obtain rfl := Option.some.inj h.symm
    exact ⟨rfl, agreed.1.symm, rfl, agreed.2⟩
  · contradiction

def renalKey : UrineFecalTests.UrineSpecial → String
  | .albuminQuantitative => "albuminQuantitative"
  | .transferrin => "transferrin"
  | .typeIVCollagen => "typeIVCollagen"
  | _ => ""

private def Input.renalGroups (c : Input) : Option (List ChoiceGroup) := do
  let rows := c.specialUrine.filter (D001.renalItem ∘ Performance.item)
  if rows.length < 2 then return []
  let groups ← generateGroups D001.renalRule.id rows renalKey "D001"
  groups.mapM fun group => do
    let typed ← group.members.mapM fun p => rows.find? (·.id == p.id)
    let anchor :: _ := typed | none
    if (typed.map Performance.item).eraseDups.length != typed.length then none else
      let [existing] ← renalSimultaneousGroup { performance := anchor } typed | none
      groupProjection group existing

private def Input.coagulation (c : Input) : List (Performance D006.Item) :=
  c.rows.filterMap fun p => match p.item with
    | .coagulation i => some { p with item := i }
    | _ => none

private def pairs (rows : List α) : List (α × α) :=
  rows.zipIdx.flatMap fun (a, i) => (rows.drop (i + 1)).map (a, ·)

private def indexedPair (id : String) (a b : Performance α) (key : α → String) (division : String)
    (existing : ChoiceGroup) : Option ChoiceGroup :=
  SpecimenSelectionInventory.checkedProjection id
    [{ a with item := (division, key a.item) }, { b with item := (division, key b.item) }] existing

private def morphologyKey : BloodMorphology.Item → String
  | .eosinophilCount => "eosinophilCount"
  | .automatedDifferential => "automatedDifferential"
  | .microscopicDifferential => "microscopicDifferential"
  | _ => ""

def chemistryKey : BloodChemistry.Item → String
  | .sodium => "sodium"
  | .chloride => "chloride"
  | .potassium => "potassium"
  | .calcium => "calcium"
  | .ionizedCalcium => "ionizedCalcium"
  | .uibcColorimetric => "uibcColorimetric"
  | .tibcColorimetric => "tibcColorimetric"
  | .hdlCholesterol => "hdlCholesterol"
  | .ldlCholesterol => "ldlCholesterol"
  | .totalCholesterol => "totalCholesterol"
  | .proteinFractionation => "proteinFractionation"
  | .totalProtein => "totalProtein"
  | .albumin => "albumin"
  | _ => ""

/-- 対象はD007のPAG法とD008のBAPの二項目。併施の時間幅は確認値を使う。 -/
private def Input.alpGroups (c : Input) : Option (List ChoiceGroup) := do
  let rows := c.rows.filterMap fun p => match p.item with
    | .alpPag => some ({ p with item := .d007Pag } : Performance D008.CombinationItem)
    | .endocrine .bap => some { p with item := .endocrine .bap .other }
    | _ => none
  match rows with
  | [] | [_] => some []
  | [a, b] =>
    if a.item == b.item then none else
      (c.alpPaired).bind fun paired =>
        if paired then (endocrineGroup .alp rows).map (· :: []) else some []
  | _ => none

private def lungPanelTest := D006Targeted.judgmentTest .lungPanel

private def Input.lungPanelGroups (c : Input) : Option (List ChoiceGroup) := do
  let anchors := c.lungPanelTogether.map (·.1.performance.id)
  if anchors.eraseDups != anchors then none else
    let groups ← c.lungPanelTogether.mapM fun (context, surveyed) => do
      let anchor := context.performance
      if !c.rows.any (fun row =>
          match row.item with
          | .individual test => test == lungPanelTest && { row with item := () } == anchor
          | _ => false) then none else
        if !surveyed.all (fun other => c.rows.any fun row =>
            { row with item := () } == { other with item := () } &&
            match other.item, row.item with
            | .tissue item _ _, .tumorTissue actual => actual == item
            | .plasmaEgfr _, .individual test => test == D006GeneTests.Egfr.judgmentTest
            | .d006_27Ros1, .individual test => test == D006PlasmaPanel.judgmentTest .ros1
            | .d006_27Alk, .individual test => test == D006PlasmaPanel.judgmentTest .alk
            | .d006_27MetEx14, .individual test => test == D006PlasmaPanel.judgmentTest .metEx14
            | _, _ => false) then none else
          lungPanelGroup context surveyed
    return groups.flatten

private def Input.chemistryGroups (c : Input) (reading : Option CotestReading)
    (kind : ChemistryCombination) (clause : String) (keys : List BloodChemistry.Item) :
    Option (List ChoiceGroup) := do
  let rows := c.chemistry.filter (fun p => keys.contains p.item)
  if !keys.all (fun item => rows.any (·.item == item)) then return []
  let generated ← generateGroups clause rows chemistryKey "D007" reading
  generated.mapM fun group => do
    let typed ← group.members.mapM fun p => rows.find? (·.id == p.id)
    let existing ← match kind with
      | .calcium | .ironBinding => chemistryCombinationGroup kind typed
      | .cholesterol | .protein => chemistryCombinationProjection kind typed
    groupProjection group existing

def hepatitisKey : D013.Item → String
  | .hbsAntigen => "hbsAntigen"
  | .hbsAntibody => "hbsAntibody"
  | .hbcAntibody => "hbcAntibody"
  | .hbcIgM => "hbcIgM"
  | .haAntibody => "haAntibody"
  | .haIgM => "haIgM"
  | .hbeAntigen => "hbeAntigen"
  | .hbcrAntigen => "hbcrAntigen"
  | _ => ""

private def Input.hepatitisGroups (c : Input) (kind : HepatitisCombination)
    (clause : String) (first second : D013.Item) : Option (List ChoiceGroup) := do
  let rows : List (Performance D013.Item) := c.rows.filterMap fun p =>
    match p.item with
    | .hepatitis i => if i == first || i == second then some { p with item := i } else none
    | _ => none
  if !([first, second].all fun i => rows.any (·.item == i)) then return []
  let generated ← generateGroups clause rows hepatitisKey "D013"
  generated.mapM fun group => do
    let typed ← group.members.mapM fun p => rows.find? (·.id == p.id)
    let anchor :: _ := typed | none
    -- 採血による包括の射影は同じ採血内に限定する。
    if !typed.all (fun row => anchor.sameDraw row == some true) then none else
      let existing ← hepatitisGroup kind anchor typed
      groupProjection group existing

def coagulationKey : D006.Item → String
  | .fibrinMonomer => "fibrinMonomer"
  | .prothrombinFragment => "prothrombinFragment"
  | .tat => "tat"
  | _ => ""

private def Input.coagulationGroups (c : Input) : Option (List ChoiceGroup) := do
  let rows := c.coagulation.filter (fun row => D006.competingMarkers.contains row.item)
  if !((rows.map Performance.item).eraseDups.length == rows.length) then none else
  if rows.length < 2 then return []
  let generated ← generateGroups D006.markerCombinationRule.id rows coagulationKey "D006"
  generated.mapM fun group => do
    let typed ← group.members.mapM fun p => rows.find? (·.id == p.id)
    let existing ← coagulationMarkerGroup typed
    groupProjection group existing

private def Input.seriesGroups (c : Input) : Option (List ChoiceGroup) := do
  let keyed ← (c.rows.filterMap fun row => match row.item with
    | .individual test => (seriesRule test).map fun (route, source) => (row, route, source)
    | _ => none).mapM fun (row, route, source) => do
      let key ← bundleKey route row
      return (key, source, row.id)
  let keys := (keyed.map Prod.fst).eraseDups
  let groups ← keys.mapM fun key => do
    if !c.seriesConfirmed key then none else
      let rows := keyed.filter (·.1 == key)
      let (_, source, _) :: _ := rows | none
      let ids := rows.map (·.2.2)
      if ids.length < 2 then return []
      return [⟨source, ids, 1⟩]
  return groups.flatten

private def mycobacterialTest (test : SpecimenJudgment.Test) : Bool :=
  test.major == 20 && test.suffix == 0

private def Input.mycobacterialGroups (c : Input) : Option (List ChoiceGroup) := do
  let rows := c.rows.filter fun row => match row.item with
    | .individual test => mycobacterialTest test
    | _ => false
  let keys ← rows.mapM (c.mycobacterialGroup ∘ Performance.id)
  return keys.eraseDups.filterMap fun key =>
    let ids := ((rows.zip keys).filter fun (_, k) => k == key).map (·.1.id)
    if ids.length < 2 then none else some ⟨D020.collectionLimit.source, ids, 1⟩

def Input.groups (c : Input) : Option (List ChoiceGroup) := do
  let morphology ← (pairs c.morphology).mapM fun (left, right) => do
    let a : Performance BloodMorphology.Item := { left with item := left.item.item }
    let b : Performance BloodMorphology.Item := { right with item := right.item.item }
    let existing ← morphologyGroups a b false
    existing.mapM (indexedPair BloodMorphology.eosinophilRule.id a b morphologyKey "D005")
  if !(overlappingGroups morphology.flatten).isEmpty then none else
    let calcium ← c.chemistryGroups none .calcium
      BloodChemistry.calciumRule.id BloodChemistry.calciumGroup
    let iron ← c.chemistryGroups none .ironBinding
      BloodChemistry.ironBindingRule.id BloodChemistry.ironBindingGroup
    let coagulation ← c.coagulationGroups
    let alp ← c.alpGroups
    let sediment ← c.sedimentGroups
    let renal ← c.renalGroups
    let lungPanel ← c.lungPanelGroups
    let cholesterol ← c.chemistryGroups c.cholesterolReading .cholesterol
      BloodChemistry.cholesterolRule.id BloodChemistry.cholesterolGroup
    let protein ← c.chemistryGroups c.proteinReading .protein
      BloodChemistry.proteinRule.id BloodChemistry.proteinGroup
    let hbCore ← c.hepatitisGroups .hbCore D013.hbCoreChoice.id .hbcAntibody .hbcIgM
    let ha ← c.hepatitisGroups .ha D013.haChoice.id .haAntibody .haIgM
    let series ← c.seriesGroups
    let mycobacterial ← c.mycobacterialGroups
    return morphology.flatten ++ calcium ++ iron ++ coagulation ++ alp ++ sediment ++ renal ++
      lungPanel ++ cholesterol ++ protein ++ hbCore ++ ha ++ series ++ mycobacterial

/-- 指定した採否が全群に共通し、各群の必要件数を満たす場合にだけ射影する。 -/
def resolveChoices (groups : List ChoiceGroup) (selected : Option (List Nat)) :
    Option (List GroupChoice) := do
  if groups.isEmpty then
    if selected.getD [] == [] then some [] else none
  else
    let ids ← selected
    let memberIds := (groups.flatMap ChoiceGroup.members).eraseDups
    if !((memberIds.filter ids.contains).isPerm ids) ||
        !groups.all (fun g => g.members.eraseDups == g.members &&
          (g.members.filter ids.contains).length == g.count) then none else
      return groups.map fun g => ⟨g, g.members.filter ids.contains⟩

private theorem resolveChoices_perm (groups : List ChoiceGroup) {ids other : List Nat}
    (perm : ids.Perm other) :
    resolveChoices groups (some ids) = resolveChoices groups (some other) := by
  have contains (id : Nat) : ids.contains id = other.contains id := by
    apply Bool.eq_iff_iff.mpr
    simpa only [List.contains_iff_mem] using perm.mem_iff (a := id)
  have test (xs : List Nat) : xs.isPerm ids = xs.isPerm other := by
    apply Bool.eq_iff_iff.mpr
    rw [List.isPerm_iff, List.isPerm_iff]
    exact ⟨(·.trans perm), (·.trans perm.symm)⟩
  have empty : (ids == []) = (other == []) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor <;> intro h
    · subst ids
      exact perm.nil_eq.symm
    · subst other
      exact perm.symm.nil_eq.symm
  have filters : ids.contains = other.contains := funext contains
  simp only [resolveChoices, Option.getD_some, bind, Option.bind, test, empty, filters]

private theorem resolveChoices_canonical (groups : List ChoiceGroup) (selected : Option (List Nat))
    {choices : List GroupChoice} (ok : resolveChoices groups selected = some choices) :
    ∃ candidate ∈ (none :: (consistentSelections groups [] []).map some),
      resolveChoices groups candidate = some choices := by
  unfold resolveChoices at ok
  split at ok
  · split at ok
    · refine ⟨none, by simp, ?_⟩
      simpa [resolveChoices, ‹groups.isEmpty = true›] using ok
    · simp at ok
  · cases selected with
    | none => simp at ok
    | some ids =>
      simp only [bind, Option.bind] at ok
      split at ok
      · simp at ok
      · rename_i valid
        have conditions := Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr valid)
        have unneg (b : Bool) : (!b) = false → b = true := by cases b <;> simp
        have perm := List.isPerm_iff.mp (unneg _ conditions.1)
        have counts := unneg _ conditions.2
        let canon := (groups.flatMap ChoiceGroup.members).eraseDups.filter ids.contains
        have mem : canon ∈ consistentSelections groups [] [] := by
          simpa [canon] using consistentSelections_contains groups [] [] ids.contains rfl rfl counts
        have old : resolveChoices groups (some ids) = some choices := by
          simp only [resolveChoices, ‹¬groups.isEmpty = true›, bind, Option.bind, valid]
          exact ok
        exact ⟨some canon, by simp [mem], (resolveChoices_perm groups perm).trans old⟩

theorem resolveChoices_agree (groups : List ChoiceGroup) (selected : Option (List Nat))
    (choices : List GroupChoice) (resolved : resolveChoices groups selected = some choices) :
    Agree choices := by
  unfold resolveChoices at resolved
  split at resolved
  · split at resolved
    · have eq : choices = [] := by simpa [eq_comm] using resolved
      simp [eq, Agree]
    · simp at resolved
  · cases selected with
    | none => simp at resolved
    | some ids =>
      simp only [bind, Option.bind] at resolved
      split at resolved
      · simp at resolved
      · have eq := Option.some.inj resolved
        subst choices
        intro a ha b hb id ia ib
        obtain ⟨ga, _, rfl⟩ := List.mem_map.mp ha
        obtain ⟨gb, _, rfl⟩ := List.mem_map.mp hb
        simp [ia, ib]

theorem resolveChoices_realizes (groups : List ChoiceGroup) (selected : Option (List Nat))
    (choices : List GroupChoice) (resolved : resolveChoices groups selected = some choices) :
    Realizes choices (fun id => retained choices id = true) :=
  retained_iff _ (resolveChoices_agree groups selected choices resolved)

private def Input.ketones (c : Input) : List (Performance BloodChemistryFurther.Item) :=
  c.rows.filterMap fun p => match p.item with
    | .ketone item => some { p with item := item }
    | _ => none

def ketoneKey : BloodChemistryFurther.Item → String
  | .ketoneBodies => "ketoneBodies"
  | .ketoneFractions => "ketoneFractions"
  | .bicarbonate => "bicarbonate"
  | .bloodGas => "bloodGas"
  | .bileAcids => "bileAcids"
  | .urinarySulfatedBileAcids => "urinarySulfatedBileAcids"
  | _ => ""

/-- 型付き項目の集合を、登録索引と照合するための射影。 -/
def checkedSelectionKeys : List (String × List SpecimenSelectionInventory.ItemKey) :=
  let keyed {α : Type} (division : String) (key : α → String) (items : List α) :=
    items.map fun i => (division, key i)
  let chemistry := keyed "D007" chemistryKey
  let further := keyed "D007" ketoneKey
  let hepatitis := keyed "D013" hepatitisKey
  [(D001.renalRule.id, keyed "D001" renalKey
      [.albuminQuantitative, .transferrin, .typeIVCollagen]),
   (D006.markerCombinationRule.id, keyed "D006" coagulationKey D006.competingMarkers),
   (BloodChemistry.calciumRule.id, chemistry BloodChemistry.calciumGroup),
   (BloodChemistry.ironBindingRule.id, chemistry BloodChemistry.ironBindingGroup),
   (BloodChemistry.cholesterolRule.id, chemistry BloodChemistry.cholesterolGroup),
   (BloodChemistry.proteinRule.id, chemistry BloodChemistry.proteinGroup),
   ((BloodChemistryFurther.Pair.ketones.rule).id, further [.ketoneBodies, .ketoneFractions]),
   ((BloodChemistryFurther.Pair.bicarbonateAndBloodGas.rule).id, further [.bicarbonate, .bloodGas]),
   ((BloodChemistryFurther.Pair.bileAcids.rule).id, further [.bileAcids, .urinarySulfatedBileAcids]),
   (D013.hbCoreChoice.id, hepatitis [.hbcAntibody, .hbcIgM]),
   (D013.haChoice.id, hepatitis [.haAntibody, .haIgM])]

/-- 新規の日次群の構成を、区分別の項目型から照合する。 -/
def registeredSelectionKeys : List (String × List SpecimenSelectionInventory.ItemKey) :=
  let urine (items : List UrineFecalTests.UrineSpecial) :=
    items.filterMap fun i => (Individual.urineSelectionKey i).map ("D001", ·)
  let infection (items : List D012.Item) :=
    items.filterMap fun i => (Individual.infectionKey i).map ("D012", ·)
  let antibody (items : List D014.Item) :=
    items.filterMap fun i => (Individual.autoantibodySelectionKey i).map ("D014", ·)
  let puncture (items : List D004.Item) :=
    items.filterMap fun i => (Individual.punctureSelectionKey i).map ("D004", ·)
  let endocrine (items : List D008.Item) :=
    items.filterMap fun i => (Individual.endocrineSelectionKey i).map ("D008", ·)
  let marker (items : List D009.Item) :=
    items.filterMap fun i => (Individual.markerSelectionKey i).map ("D009", ·)
  [("notice/D001/paragraph/9/i", urine [.lFabp, .ngal]),
   ("notice/D012/paragraph/2",
     infection [.mycoplasmaQual, .mycoplasmaSemi, .mycoplasmaChromatography, .mycoplasmaFluorescence]),
   ("notice/D012/paragraph/31/i", infection [.pneumococcusCapsule, .pneumococcusWall]),
   ("notice/D012/paragraph/48/e", infection [.dengueAntigen, .dengueCombo]),
   ("notice/D014/paragraph/3", antibody [.microsomal, .tpo]),
   ("notice/D014/paragraph/8", antibody [.trab, .tsab]),
   ("notice/D014/paragraph/16/i", antibody [.dsg1, .dsg3]),
   ("notice/D014/paragraph/19/i", antibody [.dsg1, .dsg3]),
   ("notice/D014/paragraph/24/i", antibody [.achr, .musk]),
   ("notice/D014/paragraph/27/i", antibody [.achr, .musk]),
   ("notice/D004/paragraph/13/i", puncture [.amyloidRatio, .phosphoTau, .phosphoTauAmyloidRatio]),
   ("notice/D008/paragraph/3", endocrine [.reninActivity, .reninQuantitative]),
   ("notice/D008/paragraph/25", endocrine [.metanephrine, .normetanephrine]),
   ("notice/D008/paragraph/26/i", endocrine [.igfbp3, .somatomedinC]),
   ("notice/D008/paragraph/27/i", endocrine [.freeMetanephrineFractions, .metanephrine, .metanephrineFractions, .normetanephrine]),
   ("notice/D009/paragraph/3", marker [⟨2, 0⟩, ⟨6, 0⟩]),
   ("notice/D009/paragraph/5", marker [⟨10, 0⟩, ⟨27, 0⟩]),
   ("notice/D009/paragraph/8", marker [⟨11, 0⟩, ⟨20, 0⟩]),
   ("notice/D009/paragraph/10/i", marker [⟨17, 0⟩, ⟨5, 1⟩]),
   ("notice/D009/paragraph/15", marker [⟨13, 0⟩, ⟨23, 0⟩]),
   ("notice/D009/paragraph/20/u", marker [⟨30, 0⟩, ⟨8, 0⟩, ⟨16, 1⟩, ⟨31, 0⟩]),
   ("notice/D009/paragraph/21/e", marker [⟨16, 1⟩, ⟨31, 0⟩]),
   ("notice/D009/paragraph/21/u", marker [⟨8, 0⟩, ⟨31, 0⟩]),
   ("notice/D009/paragraph/24/i", marker [⟨14, 0⟩, ⟨2, 0⟩, ⟨6, 0⟩, ⟨34, 0⟩]),
   ("notice/D013/paragraph/8", [("D013", (Individual.hepatitisSelectionKey .hbcrAntigen).getD ""),
     ("D023", Individual.hbvQuantitySelectionKey)]),
   ("notice/D015/paragraph/4/i",
     ([.wholeAntiserum, .specificAntiserum, .drugImmunofixation] : List D015.Item).filterMap
       fun i => (Individual.proteinSelectionKey i).map ("D015", ·))]

private def namedKey (division item : String) : Option SpecimenSelectionInventory.ItemKey :=
  if item == "" then none else some (division, item)

/-- 区分別評価の識別を使い、明示した項目だけを照合索引へ射影する。 -/
def Input.selectionRows (c : Input) : List SpecimenSelectionGeneration.Row :=
  c.rows.filterMap fun row => do
    let key ← match row.item with
      | .specialUrine i => namedKey "D001" (renalKey i)
      | .sediment .microscopy => some ("D002", "microscopy")
      | .sediment .flow => some ("D002-2", "flow")
      | .punctureFluid .jointFluid => some ("D004", "jointFluid")
      | .punctureFluid i => (Individual.punctureSelectionKey i).map ("D004", ·)
      | .morphology ctx => namedKey "D005" (morphologyKey ctx.item)
      | .coagulation i => namedKey "D006" (coagulationKey i)
      | .chemistry i => namedKey "D007" (chemistryKey i)
      | .ketone i => namedKey "D007" (ketoneKey i)
      | .endocrine i => (Individual.endocrineSelectionKey i).map ("D008", ·)
      | .tumorMarker i => (Individual.markerSelectionKey i).map ("D009", ·)
      | .hepatitis i => namedKey "D013" (hepatitisKey i)
      | .autoantibody i => (Individual.autoantibodySelectionKey i).map ("D014", ·)
      | .individual test => do
        let assessed ← c.individualFacts row.id
        if assessed.performance == { row with item := test } then assessed.selectionKey else none
      | .other key => some key
      | _ => none
    return { row with item := key }

private def overlapClauses : List String :=
  ["notice/D004/paragraph/1", "primary/D017/note/unnumbered/1",
   "notice/D007/paragraph/47", "notice/D007/paragraph/48/i", "notice/D012/paragraph/12",
   "notice/D012/paragraph/28", "notice/D012/paragraph/30", "notice/D012/paragraph/32",
   "notice/D018/paragraph/1/e", "notice/D018/paragraph/1/u",
   "notice/D023/paragraph/1/a", "notice/D023/paragraph/2/a", "notice/D023/paragraph/3",
   "notice/D023/paragraph/5/a"]

/-- 既知の構成項目から三つの重複成分の確認候補を拾う。
日次評価での確認と保留は `requiredOutside` と `outsideChoices` が担う。 -/
def Input.pendingOverlap (c : Input) : List String :=
  let rows := c.selectionRows.filter fun row =>
    ["D002", "D002-2", "D004", "D012", "D017", "D018", "D023"].contains row.item.1 ||
      (row.item.1 == "D007" &&
        ["procalcitoninQuantitative", "procalcitoninSemiquantitative", "presepsin"].contains row.item.2)
  if rows.length < 2 then [] else
  (SpecimenSelectionInventory.inventory.filter fun entry =>
    overlapClauses.contains entry.id &&
      let matched := SpecimenSelectionGeneration.members entry rows
      if entry.id == "primary/D017/note/unnumbered/1" then
        matched.any (fun row => row.item.1 == "D017") &&
          matched.any (fun row => row.item.1 == "D002" || row.item.1 == "D002-2")
      else if entry.id == "notice/D018/paragraph/1/e" then matched.length ≥ 2
      else (matched.map Performance.item).eraseDups.length ≥ 2).map (·.id)

private def divisionName (major suffix : Nat) : String :=
  let lead := if major < 10 then "D00" else if major < 100 then "D0" else "D"
  lead ++ toString major ++ (if suffix == 0 then "" else "-" ++ toString suffix)

private def Item.division : Item → String
  | .urine _ => "D000"
  | .specialUrine _ => "D001"
  | .sediment .microscopy => "D002"
  | .sediment .flow => "D002-2"
  | .fecal _ => "D003"
  | .punctureFluid _ => "D004"
  | .tumorTissue _ => "D004-2"
  | .morphology _ => "D005"
  | .coagulation _ => "D006"
  | .geneticDisease _ => "D006-4"
  | .chemistry _ | .ketone _ | .alpPag => "D007"
  | .endocrine _ => "D008"
  | .tumorMarker _ => "D009"
  | .rhFactor _ => "D011"
  | .viralTiter _ | .classTiter _ _ => "D012"
  | .hepatitis _ => "D013"
  | .autoantibody _ => "D014"
  | .specificIge _ => "D015"
  | .individual test => divisionName test.major test.suffix
  | .other key => key.1

private def Item.outsideKey : Item → Option String
  | .specialUrine .protein => some "protein"
  | .specialUrine .trypsinogen2 => some "trypsinogen2"
  | .specialUrine .prostaglandinEMajorMetabolite => some "prostaglandinEMajorMetabolite"
  | .fecal .calprotectin => some "calprotectin"
  | .fecal .hemoglobinQualitative => some "hemoglobinQualitative"
  | .fecal .hemoglobin => some "hemoglobin"
  | .fecal .lipids => some "lipids"
  | .morphology c => match c.item with
    | .completeBloodCount => some "completeBloodCount"
    | .esr => some "esr"
    | _ => none
  | .chemistry i => match i with
    | .bun => some "bun"
    | .uricAcid => some "uricAcid"
    | .glucose => some "glucose"
    | .ast => some "ast"
    | .alt => some "alt"
    | .creatinine => some "creatinine"
    | .gammaGT => some "gammaGT"
    | .totalBilirubin => some "totalBilirubin"
    | .alp => some "alp"
    | .cholinesterase => some "cholinesterase"
    | .triglycerides => some "triglycerides"
    | .ld => some "ld"
    | .ck => some "ck"
    | _ => none
  | .endocrine i => match i with
    | .bap => some "bap"
    | .fsh => some "fsh"
    | .lh => some "lh"
    | .cortisol => some "cortisol"
    | _ => Individual.endocrineSelectionKey i
  | .punctureFluid .huhner => some "huhner"
  | .alpPag => some "alpIsoenzymesPag"
  | .tumorMarker i => Individual.markerSelectionKey i
  | .rhFactor _ => some "otherRh"
  | .specificIge _ => some "specificIge"
  | .viralTiter _ => some "viralTiter"
  | .classTiter _ _ => some "classSpecificTiter"
  | .autoantibody i => match i with
    | .rnpQuant => some "rnpQuant"
    | .smQuant => some "smQuant"
    | .ssbQuant => some "ssbQuant"
    | _ => Individual.autoantibodySelectionKey i
  | _ => none

private def collectionSelectionDivision : SpecimenCollection.Item → Option String
  | .ventricularPuncture => some "D401"
  | .suboccipitalPuncture => some "D402"
  | .lumbarPuncture | .thoracicPuncture | .cervicalPuncture => some "D403"
  | .sternalMarrowPuncture | .otherMarrowPuncture => some "D404"
  | .jointPuncture => some "D405"
  | .maxillarySinusPuncture => some "D406"
  | .peritonsillarTrialPuncture => some "D406-2"
  | .renalCystHydronephrosisPuncture => some "D407"
  | .douglasPuncture => some "D408"
  | .lymphNodeNeedleBiopsy => some "D409"
  | .breastBiopsyNeedle | .breastOther => some "D410"
  | .thyroidNeedleBiopsy => some "D411"
  | .gastricDuodenalFluid => some "D419"
  | _ => none

/-- 空の項目キーは区分だけ判明した実施として照合する。 -/
def Input.outsideRows (c : Input) : List SpecimenSelectionGeneration.Row :=
  let indexed := c.selectionRows
  (c.rows.map fun row =>
    (indexed.find? (·.id == row.id)).getD
      { row with item := (row.item.division, row.item.outsideKey.getD "") }) ++
  c.collectionRows.filterMap fun (row, _) =>
    (collectionSelectionDivision row.item.item).map fun division => { row with item := (division, "") }

private def outsideDivisions (g : SpecimenSelectionInventory.Entry) : List String :=
  if g.members.isEmpty then
    match g.id with
    | "notice/D003/paragraph/4/u" => ["D003", "D313"]
    | "notice/D004-2/paragraph/10" => ["D004-2", "N005"]
    | "primary/D006-4/note/2" => ["D006-4"]
    | "notice/D007/paragraph/38" => ["D007"]
    | "notice/D008/paragraph/4" => ["D008"]
    | "notice/D023/paragraph/16/u" => ["D023", "D419"]
    | "notice/D023/paragraph/39/i" => ["D023"]
    | "notice/D023-2/paragraph/1/i" => ["D023-2", "D023"]
    | "notice/ch2-part3-section4/general/3" =>
      ["D401", "D402", "D403", "D404", "D405", "D406", "D406-2", "D407", "D408",
       "D409", "D410", "D411"]
    | _ => []
  else g.members.map Prod.fst

example : (SpecimenSelectionInventory.inventory.filter (·.outsideReason.isSome)).all
    (fun g => !(outsideDivisions g).isEmpty) = true := by decide

private def outsideMatches (g : SpecimenSelectionInventory.Entry) (broad : Bool)
    (divisions : List String) (row : SpecimenSelectionGeneration.Row) : Bool :=
  if g.id == "notice/D007/paragraph/38" then
    row.item.1 == "D007" && (row.item.2 == "" || row.item.2 == "cardiacMyosinLightChainI")
  else if broad || row.item.2 == "" then divisions.contains row.item.1
  else g.members.contains row.item

private def possibleOutside (g : SpecimenSelectionInventory.Entry)
    (reason : SpecimenSelectionInventory.OutsideReason) (divisions : List String)
    (today prior : List SpecimenSelectionGeneration.Row) : List Nat :=
  let broad := g.members.isEmpty || reason == .key
  let matchesEntry := outsideMatches g broad divisions
  let today := today.filter matchesEntry
  let prior := prior.filter matchesEntry
  if g.id == "notice/D007/paragraph/38" then
    (today.filter fun row => row.item.2 == "" ||
      (today.filter (·.item == row.item)).length ≥ 2).map Performance.id
  else
    -- 日をまたぐ相手や検体検査外の相手は、当日の候補が一件でも確認を要する。
    let crossesDay := [SpecimenSelectionInventory.UnitKind.month, .series, .week].contains g.unit
    let minimum := if broad || reason == .shape || reason == .external || crossesDay ||
        (today ++ prior).any (·.item.2 == "") then 1
      else (g.cardinality.map Prod.fst).getD 1
    if today.length + prior.length ≥ minimum then today.map Performance.id else []

private def Input.glycemicRows (c : Input) : List (Performance SpecimenJudgment.Test) :=
  c.rows.filterMap fun row => match row.item with
    | .individual test =>
      if Individual.isGlycemicTest test then some { row with item := test } else none
    | _ => none

def Input.requiredOutside (c : Input) : List (SpecimenSelectionInventory.Entry × List Nat) :=
  let today := c.outsideRows
  let glycemicIds := c.glycemicRows.map Performance.id
  let divisions := (today.map (·.item.1)).eraseDups
  let prior := (c.outsideMonthRows.filter fun row =>
    row.site.patient == c.site.patient && row.site.date.month == c.site.date.month &&
      decide (row.site.date.key < c.site.date.key)).eraseDups
  SpecimenSelectionInventory.inventory.filterMap fun g => do
    let relevant := outsideDivisions g
    if !divisions.any relevant.contains then none else
      let reason ← g.outsideReason
      let ids := possibleOutside g reason relevant today prior
      let ids := if g.id == "notice/D005/paragraph/9" then
          ids.filter fun id => !glycemicIds.contains id
        else ids
      if ids.isEmpty then none else some (g, ids)

private def Input.confirmGlycemic (c : Input) : Option (List (Nat × (GlycemicMonth × Bool))) := do
  let entries ← c.glycemicRows.mapM fun row => do
    let assessed ← c.individualFacts row.id
    let (month, selected) ← assessed.glycemic
    if assessed.performance == row && month.covers row.site then
      some (row.id, (month, selected))
    else none
  match entries with
  | [] => some []
  | (_, (month, _)) :: _ =>
    if entries.all (fun (_, (other, _)) => month.agrees other) then some entries else none

private def Input.outsideGroupChoices (c : Input)
    (requirement : SpecimenSelectionInventory.Entry × List Nat) : Option (List GroupChoice) := do
  let (g, candidates) := requirement
  let decisions ← c.outsideSelection g.id
  decisions.mapM fun (members, selected) =>
    if !members.isEmpty && members.eraseDups == members &&
        members.all candidates.contains && selected.eraseDups == selected &&
        selected.all members.contains then
      some ⟨⟨g.source, members, selected.length⟩, selected⟩
    else none

def Input.outsideChoices (c : Input) : Option (List GroupChoice) :=
  (c.requiredOutside.mapM c.outsideGroupChoices).map List.flatten

def Input.dayCollections (c : Input) : List SpecimenCollection.Context :=
  c.collections ++ (c.collectionRows.filter fun (p, _) =>
    retained (c.outsideChoices.getD []) p.id).map (·.1.item)

private theorem some_of_mem_mapM {f : α → Option β} {xs : List α} {ys : List β}
    (h : xs.mapM f = some ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, f x = some y := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    rw [List.mapM_cons] at h
    obtain ⟨first, hf, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨rest, hr, he⟩ := Option.bind_eq_some_iff.mp tail
    have eq : first :: rest = ys := Option.some.inj he
    subst ys
    rcases List.mem_cons.mp hx with eq | member
    · subst x
      exact ⟨first, by simp, hf⟩
    · obtain ⟨y, hy, hfy⟩ := ih hr member
      exact ⟨y, by simp [hy], hfy⟩

theorem outside_confirmed (c : Input) {choices : List GroupChoice}
    (checked : c.outsideChoices = some choices)
    {g : SpecimenSelectionInventory.Entry} {ids : List Nat}
    (required : (g, ids) ∈ c.requiredOutside) :
    ∃ decisions, c.outsideSelection g.id = some decisions := by
  obtain ⟨groups, hg, _⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨accepted, _, ok⟩ := some_of_mem_mapM hg required
  exact (Option.bind_eq_some_iff.mp ok).imp fun _ eq => eq.1

theorem outside_choice_included (c : Input) {choices : List GroupChoice}
    (checked : c.outsideChoices = some choices)
    {g : SpecimenSelectionInventory.Entry} {ids members selected : List Nat}
    (required : (g, ids) ∈ c.requiredOutside)
    {decisions : List (List Nat × List Nat)}
    (confirmed : c.outsideSelection g.id = some decisions)
    (active : (members, selected) ∈ decisions) :
    (⟨⟨g.source, members, selected.length⟩, selected⟩ : GroupChoice) ∈ choices := by
  obtain ⟨groups, hg, eq⟩ := Option.map_eq_some_iff.mp checked
  obtain ⟨accepted, inside, ok⟩ := some_of_mem_mapM hg required
  simp only [Input.outsideGroupChoices, confirmed] at ok
  obtain ⟨choice, included, projected⟩ := some_of_mem_mapM ok active
  split at projected
  · cases projected
    rw [← eq]
    exact List.mem_flatten.mpr ⟨accepted, inside, included⟩
  · contradiction

/-- 同じ実施についての二つの確認が食い違う日は保留する。 -/
private def agreeChoices (choices : List GroupChoice) : Option (List GroupChoice) :=
  if choices.all (fun g =>
      decide g.group.members.Nodup && decide g.selected.Nodup &&
        g.selected.length == g.group.count && g.selected.all g.group.members.contains &&
        g.group.members.all (fun id => retained choices id == g.selected.contains id))
  then some choices else none

private theorem agree_choices_spec {choices accepted : List GroupChoice}
    (h : agreeChoices choices = some accepted) :
    accepted = choices ∧
      Satisfies (accepted.map GroupChoice.rule) () (fun id => retained accepted id = true) := by
  unfold agreeChoices at h
  split at h
  · rename_i ok
    obtain rfl := Option.some.inj h
    refine ⟨rfl, ?_⟩
    intro rule member
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp member
    have checked := List.all_eq_true.mp ok g hg
    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at checked
    refine ⟨⟨checked.1.1.1.1,
      checked.1.1.1.2, checked.1.1.2,
      fun id hi => List.contains_iff_mem.mp (checked.1.2 id hi)⟩, ?_⟩
    intro id hi
    change retained choices id = true ↔ id ∈ g.selected
    rw [checked.2 id hi, List.contains_iff_mem]
  · contradiction

private def checkedRegisteredChoice (c : Input) (source : SourceRef)
    (group : SpecimenSelectionGeneration.Instance) : Option GroupChoice :=
  if group.checkSelection c.selectionKeep then
    let ids := group.members.map Performance.id
    let keep := ids.filter fun id => c.selectionKeep id == some true
    some ⟨⟨source, ids, keep.length⟩, keep⟩
  else none

private theorem registered_choice_sound (c : Input) (source : SourceRef)
    (group : SpecimenSelectionGeneration.Instance) (choice : GroupChoice)
    (checked : checkedRegisteredChoice c source group = some choice)
    (keep : Nat → Bool) (realizes : ∀ id ∈ choice.group.members, keep id = true ↔ id ∈ choice.selected) :
    group.Permits keep := by
  unfold checkedRegisteredChoice at checked
  split at checked
  · rename_i ok
    obtain rfl := Option.some.inj checked.symm
    have checkedKeep := SpecimenSelectionGeneration.checkSelection_sound group c.selectionKeep ok
    have agrees (row : SpecimenSelectionGeneration.Row) (member : row ∈ group.members) :
        keep row.id = (c.selectionKeep row.id == some true) := by
      have idMember : row.id ∈ group.members.map Performance.id :=
        List.mem_map.mpr ⟨row, member, rfl⟩
      have agrees := realizes row.id idMember
      simp only [List.mem_filter, idMember, true_and] at agrees
      exact Bool.eq_iff_iff.mpr agrees
    have filtered :
        group.members.filter (fun row => keep row.id) =
          group.members.filter (fun row => c.selectionKeep row.id == some true) :=
      List.filter_congr agrees
    cases h : group.direction with
    | principal =>
      simpa only [SpecimenSelectionGeneration.Instance.Permits, h, filtered] using checkedKeep
    | retain item =>
      simp only [SpecimenSelectionGeneration.Instance.Permits, h] at checkedKeep ⊢
      exact ⟨by rw [filtered]; exact checkedKeep.1,
        fun row member => (agrees row member).trans (checkedKeep.2 row member)⟩
  · contradiction

def Input.registrationRows (c : Input) : List SpecimenSelectionGeneration.Row :=
  let keys := registeredSelectionKeys.flatMap Prod.snd
  c.selectionRows.filter fun row => keys.contains row.item

def Input.generateRegistered (c : Input) (entry : SpecimenSelectionInventory.Entry) :=
  (SpecimenSelectionGeneration.generateRegistered entry c.registrationRows
    (fun id => (c.selectionReading id).map CotestReading.generationReading)
    c.selectionCondition).toOption

/-- 構成を照合した群を日次に渡す。適用条件と採否は未確認なら保留する。 -/
private def genericRegistrations :=
  SpecimenSelectionInventory.inventory.filter (fun g =>
    g.dayRegistration == some .identified || g.dayRegistration == some .conditional)

def Input.registeredChoices (c : Input) : Option (List GroupChoice) := do
  if (c.registrationRows.map Performance.item).eraseDups.length < 2 then return []
  let entries := genericRegistrations
  let groups ← entries.mapM fun entry => do
    let groups ← c.generateRegistered entry
    groups.mapM (checkedRegisteredChoice c entry.source)
  return groups.flatten

private theorem registered_choice_included (c : Input) {choices : List GroupChoice}
    (checked : c.registeredChoices = some choices)
    (enough : ¬ (c.registrationRows.map Performance.item).eraseDups.length < 2)
    {entry : SpecimenSelectionInventory.Entry}
    (registered : entry ∈ genericRegistrations)
    {groups : List SpecimenSelectionGeneration.Instance}
    (generated : c.generateRegistered entry = some groups)
    {group : SpecimenSelectionGeneration.Instance} (member : group ∈ groups) :
    ∃ choice ∈ choices, checkedRegisteredChoice c entry.source group = some choice := by
  simp only [Input.registeredChoices, enough, ite_false] at checked
  obtain ⟨accepted, bound, eq⟩ := Option.bind_eq_some_iff.mp checked
  obtain ⟨localChoices, inside, confirmed⟩ := some_of_mem_mapM bound registered
  simp only [generated] at confirmed
  obtain ⟨choice, included, projected⟩ := some_of_mem_mapM confirmed member
  rw [← Option.some.inj eq]
  exact ⟨choice, List.mem_flatten.mpr ⟨localChoices, inside, included⟩, projected⟩

private def Input.ketoneChoices (c : Input) : Option (List GroupChoice) := do
  let rows := c.ketones
  if ![.ketoneBodies, .ketoneFractions].all (fun item => rows.any (·.item == item)) then
    return []
  let groups ← generateGroups "notice/D007/paragraph/9" rows ketoneKey "D007" c.ketoneReading
  groups.mapM fun group => do
    let .retain retainedKey := group.direction | none
    let [first, second] := group.members | none
    let other ← rows.find? fun row =>
      (row.id == first.id || row.id == second.id) && ("D007", ketoneKey row.item) != retainedKey
    let retained ← rows.find? fun row =>
      (row.id == first.id || row.id == second.id) && ("D007", ketoneKey row.item) == retainedKey
    let existing ← chemistryPriorityGroup other retained
    let projected ← groupProjection group existing.group
    return ⟨projected, [retained.id]⟩

private def Item.titerContext (p : Performance Item) : Option D012.Context :=
  match p.item with
  | .viralTiter target => some { performance := { p with item := .local .viralTiter }
                                 target := some target }
  | .classTiter target antibody => some {
      performance := { p with item := .local .classSpecificTiter }
      target := some target, antibodyClass := some antibody }
  | _ => none

private def isClassTiter (p : D012.Context) : Bool :=
  p.performance.item == .local .classSpecificTiter

private def titerBucketKey (reading : CotestReading) (p : D012.Context) :=
  SpecimenSelectionGeneration.unitKey reading.generationReading.unit { p.performance with item := ("D012", "") }

private def titerBuckets (c : Input) (id : String) (rows : List D012.Context) :
    Option (List (List D012.Context)) := do
  let reading ← c.selectionReading id
  let keys ← rows.mapM (titerBucketKey reading)
  return keys.eraseDups.map fun key => rows.filter (fun p => titerBucketKey reading p == some key)

private def titerChoice (source : SourceRef) (rows : List D012.Context) (keep : List Nat) :
    GroupChoice :=
  ⟨⟨source, rows.map (·.performance.id), keep.length⟩, keep⟩

private def Input.confirmedTiterIds (c : Input) (rows : List D012.Context) : Option (List Nat) :=
  (rows.mapM fun p => (c.selectionKeep p.performance.id).map fun keep =>
    if keep then some p.performance.id else none).map (List.filterMap id)

private def mixedTiters (rows : List D012.Context) : Bool :=
  rows.any isClassTiter && rows.any (fun p => !isClassTiter p)

private def mixedClasses (rows : List D012.Context) : Bool :=
  rows.any (fun p => p.antibodyClass == some .igg) &&
    rows.any (fun p => p.antibodyClass == some .igm)

private def checkedCrossTiterChoice (bucket : List D012.Context) (keep : List Nat) :
    Option GroupChoice :=
  let kept := bucket.filter (fun p => keep.contains p.performance.id)
  if kept.isEmpty || mixedTiters kept then none
  else some (titerChoice D012.viralClassChoice.source bucket keep)

private def Input.viralCrossChoices (c : Input) (rows : List D012.Context) :
    Option (List GroupChoice) := do
  if !mixedTiters rows then return []
  let buckets ← titerBuckets c D012.viralClassChoice.id rows
  (buckets.filter mixedTiters).mapM fun bucket => do
    let keep ← c.confirmedTiterIds bucket
    checkedCrossTiterChoice bucket keep

/-- ウの候補群で確認した採否を区分別制約へ射影する。 -/
theorem viral_cross_projection (bucket : List D012.Context) (keep : List Nat)
    (p : D012.Context) (g : D012.Combined)
    (combined : p.combined = some g) (valid : g.Valid p.performance)
    (members : g.members = bucket.map (·.performance))
    (chosen : g.selected = some keep)
    (member : p ∈ bucket) (choice : GroupChoice)
    (checked : checkedCrossTiterChoice bucket keep = some choice)
    (kept : p.performance.id ∈ choice.selected) :
    D012.viralClassChoice.holds p () := by
  unfold checkedCrossTiterChoice at checked
  dsimp only at checked
  split at checked
  · contradiction
  rename_i accepted
  have separated : mixedTiters (bucket.filter (fun q => keep.contains q.performance.id)) = false :=
    (Bool.or_eq_false_iff.mp (Bool.eq_false_iff.mpr accepted)).2
  obtain rfl := Option.some.inj checked.symm
  have retainedId : p.performance.id ∈ keep := kept
  change _ → _
  intro applies
  refine ⟨g, combined, valid, fun _ => ⟨keep, chosen, retainedId, ?_⟩⟩
  intro q hq hkeep
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp (members ▸ (List.mem_filter.mp hq).1)
  have hp : p ∈ bucket.filter (fun q => keep.contains q.performance.id) := by simp [member, retainedId]
  have hr : row ∈ bucket.filter (fun q => keep.contains q.performance.id) := by simp [hrow, hkeep]
  have other := (List.mem_filter.mp hq).2
  simp only [List.mem_cons, List.not_mem_nil, or_false] at applies
  rcases applies with hv | hc
  · have rowClass : isClassTiter row = true := by simpa [hv, isClassTiter] using other
    have pViral : (!isClassTiter p) = true := by simp [isClassTiter, hv]
    have hasViral : (bucket.filter (fun q => keep.contains q.performance.id)).any
        (fun q => !isClassTiter q) = true := List.any_eq_true.mpr ⟨p, hp, pViral⟩
    rw [mixedTiters, List.any_eq_true.mpr ⟨row, hr, rowClass⟩, hasViral] at separated
    contradiction
  · have rowViral : row.performance.item = .local .viralTiter := by
      simpa [hc] using other
    have pClass : isClassTiter p = true := by simp [isClassTiter, hc]
    have rowOther : (!isClassTiter row) = true := by simp [isClassTiter, rowViral]
    have hasViral : (bucket.filter (fun q => keep.contains q.performance.id)).any
        (fun q => !isClassTiter q) = true := List.any_eq_true.mpr ⟨row, hr, rowOther⟩
    rw [mixedTiters, List.any_eq_true.mpr ⟨p, hp, pClass⟩, hasViral] at separated
    contradiction

private def checkedIgTiterChoice (bucket : List D012.Context) (cross : List GroupChoice)
    (keep : List Nat) : Option GroupChoice :=
  if keep.length == 1 || (keep.isEmpty &&
      bucket.all (fun p => !retained cross p.performance.id)) then
    some (titerChoice D012.classSpecificChoice.source bucket keep)
  else none

private def Input.viralIgChoices (c : Input) (rows : List D012.Context)
    (cross : List GroupChoice) : Option (List GroupChoice) := do
  let classes := rows.filter isClassTiter
  let targets := (classes.map (·.target)).eraseDups
  let groups ← targets.mapM fun target => do
    let sameTarget := classes.filter (·.target == target)
    if !mixedClasses sameTarget then return []
    let buckets ← titerBuckets c D012.classSpecificChoice.id sameTarget
    (buckets.filter mixedClasses).mapM fun bucket => do
      let keep ← c.confirmedTiterIds bucket
      checkedIgTiterChoice bucket cross keep
  return groups.flatten

/-- イの採用IDが一つのとき、同一ウイルス群からの採用を区分別制約へ射影する。 -/
theorem viral_ig_projection (p : D012.Context) (g : D012.Combined)
    (combined : p.combined = some g) (valid : g.Valid p.performance)
    (item : p.performance.item = .local .classSpecificTiter)
    (target : g.viralTarget p.performance.id = p.target)
    (antibody : g.antibodyClass p.performance.id = p.antibodyClass)
    (identified : ∀ q ∈ g.members, q.item = .local .classSpecificTiter →
      (g.viralTarget q.id).isSome = true ∧
        (g.antibodyClass q.id = some .igg ∨ g.antibodyClass q.id = some .igm))
    (bucket : List D012.Context) (cross : List GroupChoice) (keep : List Nat)
    (choice : GroupChoice) (checked : checkedIgTiterChoice bucket cross keep = some choice)
    (kept : p.performance.id ∈ choice.selected) (selected : g.selected = some keep) :
    D012.classSpecificChoice.holds p () := by
  unfold checkedIgTiterChoice at checked
  split at checked
  · rename_i accepted
    obtain rfl := Option.some.inj checked.symm
    have retainedId : p.performance.id ∈ keep := kept
    have length : keep.length = 1 := by
      cases keep with
      | nil => simp at retainedId
      | cons id rest => simpa using accepted
    clear kept
    change _ → _
    intro _
    refine ⟨g, combined, valid, target, antibody, identified, fun _ _ => ?_⟩
    have singleton : keep = [p.performance.id] := by
      obtain ⟨id, rfl⟩ := List.length_eq_one_iff.mp length
      simp at retainedId
      simp [retainedId]
    subst keep
    refine ⟨_, selected, ?_⟩
    let sameVirus := g.members.filter fun q =>
      q.item == .local .classSpecificTiter && g.viralTarget q.id == p.target
    have included : p.performance ∈ sameVirus := by
      simp [sameVirus, valid.1, item, target]
    have found : sameVirus.any (fun q => q.id == p.performance.id) = true :=
      List.any_eq_true.mpr ⟨p.performance, included, by simp⟩
    change let chosen := [p.performance.id].filter fun id => sameVirus.any (fun q => q.id == id)
      chosen.Nodup ∧ chosen.length = 1 ∧ p.performance.id ∈ chosen
    simpa only [List.filter_cons, found, Bool.true_eq, ↓reduceIte, List.filter_nil] using
      (show [p.performance.id].Nodup ∧ [p.performance.id].length = 1 ∧
        p.performance.id ∈ [p.performance.id] by simp)
  · contradiction

private def Input.viralChoices (c : Input) : Option (List GroupChoice) := do
  let rows := c.rows.filterMap Item.titerContext
  let cross ← c.viralCrossChoices rows
  let classes ← c.viralIgChoices rows cross
  return cross ++ classes

open SpecimenGeneral8Connections in
/-- D003の二方式を、検体と確認済み併施IDの積で分ける。 -/
def Input.fecalGeneral8Groups (c : Input) : Option (List (ConfirmedGroup .fecalHemoglobin)) := do
  let rows := c.fecal.filterMap fun p =>
    match p.item with
    | .hemoglobinQualitative => some (p, FecalMethod.qualitative)
    | .hemoglobin => some (p, FecalMethod.quantitative)
    | _ => none
  if (rows.map Prod.snd).eraseDups.length < 2 then return []
  -- 異方式の候補があるときだけ検体を確定し、同一検体の候補に併施確認を求める。
  let keyed ← rows.mapM fun (p, method) => do
    let specimen ← p.specimen
    return (specimen, p.id, method)
  let candidates := keyed.filter fun (specimen, _, method) =>
    keyed.any fun (other, _, otherMethod) => specimen == other && method != otherMethod
  let confirmed ← candidates.mapM fun (specimen, id, method) => do
    let cotest ← c.general8Cotest id
    return cotest.map fun key => ((specimen, key), (id, method))
  let confirmed := confirmed.filterMap id
  let keys := (confirmed.map Prod.fst).eraseDups
  let groups := keys.map fun key =>
    (⟨key.1, (confirmed.filter (fun row => row.1 == key)).map Prod.snd⟩ :
      ConfirmedGroup .fecalHemoglobin)
  let active := groups.filter fun group => (group.examinations.map (fun e => (e.2 : FecalMethod))).eraseDups.length ≥ 2
  for group in active do
    for (id, method) in group.examinations do
      let (performance, _) ← rows.find? (fun (p, _) => p.id == id)
      let facts ← c.fecalFacts performance
      if facts.val.hemoglobinMethod != some method.documentedMethod then none else pure ()
  return active

open SpecimenGeneral8Connections in
private def checkedGeneral8Choice (c : Input) (group : ConfirmedGroup .fecalHemoglobin) :
    Option GroupChoice := do
  let ids := group.examinations.map Prod.fst
  let source := (SpecimenSelectionInventory.general8Entry .fecalHemoglobin).source
  if !ids.all (fun id => (c.selectionKeep id).isSome) then none else
    let kept := ids.filter fun id => c.selectionKeep id == some true
    return ⟨⟨source, ids, 1⟩, kept⟩

open SpecimenGeneral8Connections in
def Input.general8Choices (c : Input) : Option (List GroupChoice) := do
  let groups ← c.fecalGeneral8Groups
  groups.mapM (checkedGeneral8Choice c)

/-- 登録群・抗体価の確認済み採否と、D007(9)が指定する採否を日次の選択に合流させる。 -/
def Input.directedChoices (c : Input) : Option (List GroupChoice) := do
  let registered ← c.registeredChoices
  let general8 ← c.general8Choices
  let ketones ← c.ketoneChoices
  let titers ← c.viralChoices
  let glycemic ← c.confirmGlycemic
  let monthly := if glycemic.isEmpty then [] else
    let members := glycemic.map Prod.fst
    let kept := (glycemic.filter fun (_, (_, selected)) => selected).map Prod.fst
    [⟨⟨GlycemicTests.additionalRule.source, members, kept.length⟩, kept⟩]
  return registered ++ general8 ++ ketones ++ titers ++ monthly

theorem ketone_priority_iff (choice : BloodChemistryFurther.Choice) :
    BloodChemistryFurther.Pair.ketones.rule.holds true choice ↔ choice = .second := by
  simp [BloodChemistryFurther.Pair.rule, BloodChemistryFurther.Pair.permits]

def Input.resolveDayChoices (c : Input) (selected : Option (List Nat)) :
    Option (List GroupChoice) := do
  let openGroups ← c.groups
  let directed ← c.directedChoices
  let free ← resolveChoices openGroups selected
  let outside ← c.outsideChoices
  agreeChoices (free ++ directed ++ outside)

private def fixedCharge (points : Nat) : Charge :=
  ⟨(· = points), points, rfl, fun _ h => h⟩

private def Input.morphologyPoints (c : Input) (choices : List GroupChoice) : Option (List Nat) :=
  (c.morphology.filter fun p => retained choices p.id).mapM fun p =>
    match BloodMorphology.assess p.item with
    | .payable base stain => some (base + stain)
    | _ => none

private def Input.drawFacts (c : Input) (draw : Nat) : BloodChemistry.Draw :=
  { c.chemistryFacts draw with
    calcium := { together := some false }
    ironBinding := { together := some false }
    cholesterol := { together := some false }
    protein := { together := some false } }

def Input.chemistryDraws (c : Input) (choices : List GroupChoice) :
    Option (List (Nat × List BloodChemistry.Item)) := do
  let ids ← c.chemistry.mapM Performance.draw
  if !(c.chemistry.zip ids).all (fun (row, draw) =>
      (c.drawFacts draw).eligible row.item == some true) then none else
    ids.eraseDups.mapM fun draw => do
      let projected ← chemistryDraw choices c.chemistry c.site draw (c.drawFacts draw)
      let items ← BloodChemistry.billableItems projected
      if items.isEmpty then none else some (draw, items)

private def Input.test (c : Input) (id : Nat) (test : SpecimenJudgment.Test)
    (candidate : Option Bool) : DayTest :=
  ⟨id, c.site, { c.coverage test with test := test }, candidate, c.emergency id, c.rapid id⟩

private def Input.tests (c : Input) (choices : List GroupChoice) : List DayTest :=
  (c.urine.map fun p => c.test p.performance.id D000.judgmentTest (some false)) ++
  (c.specialUrine.map fun p =>
    c.test p.id (D001.judgmentTest { performance := p })
      (if retained choices p.id then some true else c.excludedJudgmentCandidate)) ++
  (c.sediment.map fun p => c.test p.id (UrineSediment.judgmentTest p.item)
    (if retained choices p.id then some true else c.excludedJudgmentCandidate)) ++
  (c.fecal.map fun p =>
    c.test p.id (D003.judgmentTest { performance := p, d017BacteriaOrProtozoa := none })
      (if retained choices p.id then some true else c.excludedJudgmentCandidate)) ++
  (c.punctureFluid.filterMap fun p =>
    (c.punctureFluidFacts p).map fun (_, category) =>
      c.test p.id (D004.judgmentTest p.item category)
        (if retained choices p.id then some true else c.excludedJudgmentCandidate)) ++
  (c.morphology.map fun p => c.test p.id (p.item.item.judgmentTest false)
    (if retained choices p.id then some true else c.excludedJudgmentCandidate)) ++
  (c.chemistry.map fun p => c.test p.id (D007.Item.judgmentTest ⟨.draw, p.item⟩)
    (if retained choices p.id then
      p.draw.bind fun draw => chemistryJudgmentCandidate p c.chemistry choices (c.drawFacts draw)
    else c.excludedJudgmentCandidate)) ++
  c.rows.filterMap (fun p =>
    let test : Option SpecimenJudgment.Test := match p.item with
      | .tumorTissue .sensitivity =>
        (c.tumorSensitivityFacts { p with item := .sensitivity }).map fun (_, category) =>
          D004Tumor.judgmentTest .sensitivity category
      | .tumorTissue i => some (D004Tumor.judgmentTest i .geneticChromosomal)
      | .ketone i => some (D007.Item.judgmentTest ⟨.further, i⟩)
      | .coagulation i => some (D006.judgmentTest i)
      | .endocrine i => some (D008.judgmentTest i)
      | .alpPag => some (D007.Item.judgmentTest ⟨.late, .alpIsoenzymesPag⟩)
      | .tumorMarker i => some (D009.judgmentTest i)
      | .rhFactor _ => some (D011.judgmentTest .otherRh)
      | .hepatitis i => some (D013.judgmentTest i)
      | .specificIge _ => some (D015.judgmentTest .specificIge false)
      | .viralTiter _ => some (D012.judgmentTest .viralTiter)
      | .classTiter _ _ => some (D012.judgmentTest .classSpecificTiter)
      | .autoantibody i => some (D014.judgmentTest i)
      | .individual test =>
        if Individual.isGlycemicTest test && !retained choices p.id then none else some test
      | _ => none
    test.map fun t => c.test p.id t
      (if retained choices p.id then some true else c.excludedJudgmentCandidate))

/-- 区分と採血IDから包括キーを求める。 -/
def Input.assignment (p : Performance Item) : Option BundleKey :=
  match p.item with
  | .tumorTissue .sensitivity => none
  | .tumorTissue _ => bundleKey ⟨4, 2, .draw⟩ p
  | .geneticDisease _ => bundleKey ⟨6, 4, .draw⟩ p
  | .chemistry _ => bundleKey ⟨7, 0, .draw⟩ p
  | .coagulation _ => bundleKey ⟨6, 0, .draw⟩ p
  | .endocrine _ => bundleKey ⟨8, 0, .draw⟩ p
  | .tumorMarker _ => bundleKey ⟨9, 0, .draw⟩ p
  | .rhFactor _ => bundleKey ⟨11, 3, .specimen⟩ p
  | .hepatitis _ => bundleKey ⟨13, 0, .draw⟩ p
  | .specificIge _ => bundleKey ⟨15, 13, .draw⟩ p
  | .viralTiter _ => bundleKey ⟨12, 11, .specimen⟩ p
  | .classTiter _ _ => bundleKey ⟨12, 46, .specimen⟩ p
  | .autoantibody _ => bundleKey ⟨14, 0, .day⟩ p
  | .individual test => (seriesRule test).bind fun (route, _) => bundleKey route p
  | _ => none

theorem assignment_disjoint (c : Input) {row : Performance Item} {a b : BundleKey}
    (ha : row ∈ assignedMembers Input.assignment c.rows a)
    (hb : row ∈ assignedMembers Input.assignment c.rows b) : a = b :=
  assigned_members_disjoint _ _ ha hb

private def susceptibilityTest (test : SpecimenJudgment.Test) : Bool :=
  test.major == 19 && test.suffix == 0 && [1, 2, 3].contains test.number

/-- D006-27の二系列も、個別評価証拠を原実施に照合してから同じ割当てに渡す。 -/
def Input.bundleAssignment (c : Input) (row : Performance Item) : Option BundleKey := do
  match row.item with
  | .individual test =>
    if susceptibilityTest test then do
      let species ← c.susceptibilitySpecies row.id
      let count := species.eraseDups.length
      if count == 0 || min 3 count != test.number then none else
        some ⟨⟨19, 0, .examination⟩, row.site, row.id⟩
    else if mycobacterialTest test then do
      let group ← c.mycobacterialGroup row.id
      let _ ← c.mycobacterialReading group
      return ⟨⟨20, 0, .collection⟩, row.site, group⟩
    else if (seriesRule test).isSome then Input.assignment row else
      let individual ← c.individualFacts row.id
      if individual.performance != { row with item := test } then none else
        let item ← individual.plasmaPanelItem
        plasmaPanelBundleKey { row with item := item }
  | _ => Input.assignment row

theorem bundle_assignment_disjoint (c : Input) {row : Performance Item} {a b : BundleKey}
    (ha : row ∈ assignedMembers c.bundleAssignment c.rows a)
    (hb : row ∈ assignedMembers c.bundleAssignment c.rows b) : a = b :=
  assigned_members_disjoint _ _ ha hb

theorem d019_bundle_assignment (c : Input) (p : Performance D019.Item) (species : List Nat)
    (confirmed : c.susceptibilitySpecies p.id = some species)
    (item : p.item.number ∈ [1, 2, 3])
    (nonempty : species.eraseDups.length ≠ 0)
    (count : min 3 species.eraseDups.length = p.item.number) :
    c.bundleAssignment { p with item := .individual (D019.judgmentTest p.item) } =
      some ⟨⟨19, 0, .examination⟩, p.site, p.id⟩ := by
  have present : species.eraseDups ≠ [] := fun h => nonempty (by simp [h])
  simp [Input.bundleAssignment, susceptibilityTest, D019.judgmentTest,
    confirmed, item, present, count]

theorem d020_bundle_assignment (c : Input) (p : Performance D020.Item)
    (group : Nat) (reading : D020.CollectionReading)
    (confirmed : c.mycobacterialGroup p.id = some group)
    (read : c.mycobacterialReading group = some reading) :
    c.bundleAssignment { p with item := .individual (D020.judgmentTest p.item) } =
      some ⟨⟨20, 0, .collection⟩, p.site, group⟩ := by
  simp [Input.bundleAssignment, susceptibilityTest, mycobacterialTest, D020.judgmentTest,
    confirmed, read]

/-- 同時又は一連の採取を、指定した読みと当日の採否で確認する。 -/
private def Input.checkMycobacterialGroups (c : Input) (choices : List GroupChoice) : Option Unit := do
  let rows := c.rows.filter fun row => match row.item with
    | .individual test => mycobacterialTest test
    | _ => false
  let keys ← rows.mapM c.bundleAssignment
  if (pairs (rows.zip keys)).any (fun ((a, ka), (b, kb)) =>
      ka != kb && (a.simultaneousWith b == some true || a.sameSeries b == some true)) then none else
  for key in keys.eraseDups do
    let members ← (assignedMembers c.bundleAssignment rows key).mapM fun row => do
      let .individual test := row.item | none
      let item ← match test.number with
        | 1 => some D020.Item.liquid
        | 2 => some D020.Item.other
        | _ => none
      return ({ row with item := item } : Performance D020.Item)
    let [anchor] := members.filter (fun row => retained choices row.id) | none
    let _ ← D020.collectionFromReading { performance := anchor } members
      (c.mycobacterialReading key.identity)
  return ()

def Input.needsBundle (row : Performance Item) : Bool :=
  match row.item with
  | .tumorTissue i => i != .sensitivity
  | .geneticDisease _ | .chemistry _ | .coagulation _ | .endocrine _ | .tumorMarker _
  | .rhFactor _ | .hepatitis _ | .specificIge _ | .viralTiter _ | .classTiter _ _
  | .autoantibody _ => true
  | .individual test => (seriesRule test).isSome || susceptibilityTest test ||
      mycobacterialTest test || (test.major == 6 && [12, 27].contains test.suffix)
  | _ => false

/-- 日次の外側のキーと、点数評価に使う区分別経路を区別する。 -/
inductive BundleDayPath where
  | key | tumorSimple | tumorComplex | geneticCollection | unconnected
  deriving DecidableEq, Repr

structure BundleEntry where
  clause : String
  sources : List SourceRef
  route : BundleRoute
  path : BundleDayPath
  deriving DecidableEq

/-- 22条項群。D004-2の二系列は同じ採取キーを共有し、内側で分かれる。
D006-4も採取IDを外側のキーに使い、疾患分類と主検査は別に照合する。 -/
def bundleInventory : List BundleEntry :=
  [⟨"primary/D004-2/item/1/note/1", [D004Tumor.simpleNoteRule.source],
     ⟨4, 2, .draw⟩, .tumorSimple⟩,
   ⟨"primary/D004-2/item/1/note/2", [D004Tumor.complexNoteRule.source],
     ⟨4, 2, .draw⟩, .tumorComplex⟩,
   ⟨"primary/D006/note", [D006.drawBundleRule.source],
     ⟨6, 0, .draw⟩, .key⟩,
   ⟨"primary/D006-4/note/2", [D006Genetic.bundleRule.source],
     ⟨6, 4, .draw⟩, .geneticCollection⟩,
   ⟨"primary/D006-27/note/1", [D006PlasmaPanel.ordinaryBundleRule.source],
     ⟨6, 270, .draw⟩, .key⟩,
   ⟨"primary/D006-27/note/2", [D006PlasmaPanel.higherBundleRule.source],
     ⟨6, 271, .draw⟩, .key⟩,
   ⟨"primary/D007/note", [BloodChemistry.pointsRule.source],
     ⟨7, 0, .draw⟩, .key⟩,
   ⟨"primary/D008/note", [D008.noteRule.source],
     ⟨8, 0, .draw⟩, .key⟩,
   ⟨"primary/D009/note/2", [D009.note2.source],
     ⟨9, 0, .draw⟩, .key⟩,
   ⟨"notice/D011/paragraph/1", [D011.rhSpecimenRule.source],
     ⟨11, 3, .specimen⟩, .key⟩,
   ⟨"primary/D012/item/11/note", [D012.viralCap.source],
     ⟨12, 11, .specimen⟩, .key⟩,
   ⟨"primary/D012/item/46/note", [D012.classGroupCap.source],
     ⟨12, 46, .specimen⟩, .key⟩,
   ⟨"primary/D013/note", [D013.bundleNote.source],
     ⟨13, 0, .draw⟩, .key⟩,
   ⟨"primary/D014/note/1", [D014.bundled.source],
     ⟨14, 0, .day⟩, .key⟩,
   ⟨"primary/D015/item/13/note", [D015.igeCap.source],
     ⟨15, 13, .draw⟩, .key⟩,
   ⟨"primary/D016/item/2", [(D016.rateRule .tSubset).source, D016.seriesRule.source],
     ⟨16, 2, .series⟩, .key⟩,
   ⟨"primary/D016/item/4", [(D016.rateRule .granulocyteFunction).source, D016.seriesRule.source],
     ⟨16, 4, .series⟩, .key⟩,
   ⟨"primary/D016/item/5", [(D016.rateRule .granulocyteScreen).source, D016.seriesRule.source],
     ⟨16, 5, .series⟩, .key⟩,
   ⟨"notice/D017/paragraph/2", [D017.oneExamination.source],
     ⟨17, 0, .series⟩, .key⟩,
   ⟨"primary/D019/item/1..3", [(D019.rate .one).source, (D019.rate .two).source, (D019.rate .threeOrMore).source],
     ⟨19, 0, .examination⟩, .key⟩,
   ⟨"notice/D020/paragraph/1", [D020.collectionLimit.source],
     ⟨20, 0, .collection⟩, .key⟩,
   ⟨"notice/D021/paragraph/unnumbered", [D021.indication.source],
     ⟨21, 0, .series⟩, .key⟩]

example : bundleInventory.length = 22 ∧ (bundleInventory.map (·.clause)).Nodup := by decide

example : (bundleInventory.filter (fun e => e.path == .key)).length = 19 ∧
    (bundleInventory.filter (fun e => e.path == .unconnected)).isEmpty = true := by decide

/-- 適用単位。原実施が持つ採取ID・一連IDを外側のキーに使う場合は、その表現と区別する。 -/
def BundleEntry.unit (entry : BundleEntry) : BundleUnit :=
  match entry.path with
  | .tumorSimple | .tumorComplex | .geneticCollection => .collection
  | _ => if entry.route == ⟨17, 0, .series⟩ then .examination else entry.route.unit

example : (bundleInventory.filter (fun e => e.unit != e.route.unit)).map (·.clause) =
    ["primary/D004-2/item/1/note/1", "primary/D004-2/item/1/note/2",
     "primary/D006-4/note/2", "notice/D017/paragraph/2"] := by decide

/-- 条項の候補となる原実施の型。適格性・識別子・確定済みの個別評価は後で照合する。 -/
def BundleEntry.accepts (entry : BundleEntry) : Item → Bool
  | .tumorTissue i =>
    (entry.path == .tumorSimple && (i == .drugAid || i == .otherSimple)) ||
      (entry.path == .tumorComplex && i == .complex)
  | .geneticDisease _ => entry.path == .geneticCollection
  | .coagulation _ => entry.route == ⟨6, 0, .draw⟩
  | .chemistry _ => entry.route == ⟨7, 0, .draw⟩
  | .endocrine _ => entry.route == ⟨8, 0, .draw⟩
  | .tumorMarker _ => entry.route == ⟨9, 0, .draw⟩
  | .rhFactor _ => entry.route == ⟨11, 3, .specimen⟩
  | .viralTiter _ => entry.route == ⟨12, 11, .specimen⟩
  | .classTiter _ _ => entry.route == ⟨12, 46, .specimen⟩
  | .hepatitis _ => entry.route == ⟨13, 0, .draw⟩
  | .autoantibody _ => entry.route == ⟨14, 0, .day⟩
  | .specificIge _ => entry.route == ⟨15, 13, .draw⟩
  | .individual test =>
    match entry.route with
    | ⟨6, 270, .draw⟩ =>
      test.major == 6 && (test.suffix == 12 ||
        (test.suffix == 27 && ![3, 4, 8].contains test.number))
    | ⟨6, 271, .draw⟩ => test.major == 6 && test.suffix == 27 && [3, 4, 8].contains test.number
    | ⟨19, 0, .examination⟩ => susceptibilityTest test
    | ⟨20, 0, .collection⟩ => mycobacterialTest test
    | ⟨division, subgroup, .series⟩ =>
      (seriesRule test).any (fun pair => pair.1 == ⟨division, subgroup, .series⟩)
    | _ => false
  | _ => false

theorem bundle_inventory_needs_bundle {row : Performance Item} {entry : BundleEntry}
    (accepted : entry.accepts row.item = true) : Input.needsBundle row = true := by
  cases h : row.item <;> simp [Input.needsBundle, BundleEntry.accepts, h] at *
  case tumorTissue i => cases i <;> simp_all
  case individual test =>
    split at accepted
    all_goals try simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at accepted
    · obtain ⟨major, suffix⟩ := accepted
      exact Or.inr ⟨major, suffix.elim Or.inl (fun h => Or.inr h.1)⟩
    · exact Or.inr ⟨accepted.1.1, Or.inr accepted.1.2⟩
    · exact Or.inl (Or.inl (Or.inr accepted))
    · exact Or.inl (Or.inr accepted)
    · cases hs : seriesRule test <;> simp_all [Option.any]
    · simp at accepted

def listedBundleRoute (route : BundleRoute) : Prop :=
  route ∈ bundleInventory.map (·.route)

instance (route : BundleRoute) : Decidable (listedBundleRoute route) :=
  inferInstanceAs (Decidable (route ∈ bundleInventory.map (·.route)))

private theorem bundleKey_listed {route : BundleRoute} {row : Performance α} {key : BundleKey}
    (assigned : bundleKey route row = some key) (listed : listedBundleRoute route) :
    listedBundleRoute key.route := by
  unfold bundleKey at assigned
  split at assigned <;> simp [bind, Option.bind] at assigned
  all_goals
    try (split at assigned <;> simp_all)
  all_goals cases assigned; exact listed

private theorem seriesRule_listed {test : SpecimenJudgment.Test} {route : BundleRoute}
    {source : SourceRef} (found : seriesRule test = some (route, source)) :
    listedBundleRoute route := by
  unfold seriesRule at found
  split at found
  · rename_i h
    have numbers : test.number = 2 ∨ test.number = 4 ∨ test.number = 5 := by
      simpa using (Bool.and_eq_true_iff.mp h).2
    obtain ⟨rfl, _⟩ := Option.some.inj found
    rcases numbers with h | h | h <;> rw [h] <;> decide
  · split at found
    · obtain ⟨rfl, _⟩ := Option.some.inj found
      decide
    · split at found
      · obtain ⟨rfl, _⟩ := Option.some.inj found
        decide
      · cases found

private theorem assignment_listed {row : Performance Item} {key : BundleKey}
    (assigned : Input.assignment row = some key) : listedBundleRoute key.route := by
  unfold Input.assignment at assigned
  split at assigned
  case h_2 =>
    apply bundleKey_listed assigned
    decide
  all_goals try contradiction
  all_goals try (apply bundleKey_listed assigned; decide)
  rename_i test _
  cases h : seriesRule test with
  | none => simp [h] at assigned
  | some pair =>
    obtain ⟨route, source⟩ := pair
    exact bundleKey_listed (row := row) (route := route) (by simpa [h] using assigned) (seriesRule_listed h)

theorem bundle_assignment_listed (c : Input) {row : Performance Item} {key : BundleKey}
    (assigned : c.bundleAssignment row = some key) : listedBundleRoute key.route := by
  unfold Input.bundleAssignment at assigned
  split at assigned
  · rename_i test _
    split at assigned
    · cases h : c.susceptibilitySpecies row.id with
      | none => simp [h] at assigned
      | some species =>
        simp only [h, bind, Option.bind] at assigned
        split at assigned
        · contradiction
        · cases assigned
          exact (by decide : listedBundleRoute ⟨19, 0, .examination⟩)
    · split at assigned
      · cases h : c.mycobacterialGroup row.id with
        | none => simp [h] at assigned
        | some group =>
          cases hr : c.mycobacterialReading group <;> simp [h, hr] at assigned
          cases assigned
          exact (by decide : listedBundleRoute ⟨20, 0, .collection⟩)
      · split at assigned
        · exact assignment_listed assigned
        · cases h : c.individualFacts row.id with
          | none => simp [h] at assigned
          | some individual =>
            simp only [h, bind, Option.bind] at assigned
            split at assigned
            · contradiction
            · cases hi : individual.plasmaPanelItem with
              | none => simp [hi] at assigned
              | some item =>
                simp only [hi, plasmaPanelBundleKey] at assigned
                split at assigned <;> apply bundleKey_listed assigned <;> decide
  · exact assignment_listed assigned

def Input.bundleCoverage (c : Input) : Bool :=
  c.rows.all fun row => !Input.needsBundle row || (c.bundleAssignment row).isSome

theorem bundle_coverage (c : Input) (checked : c.bundleCoverage = true)
    {row : Performance Item} (member : row ∈ c.rows) (required : Input.needsBundle row = true) :
    ∃ key, row ∈ assignedMembers c.bundleAssignment c.rows key := by
  have h := List.all_eq_true.mp checked row member
  simp only [required, Bool.not_true, Bool.false_or] at h
  cases assigned : c.bundleAssignment row with
  | none => simp [assigned] at h
  | some key => exact ⟨key, by simp [assignedMembers, member, assigned]⟩

/-- 採取IDで原実施を集め、指定された主検査と各実施の疾患分類からD006-4を組み立てる。 -/
def Input.geneticContexts (c : Input) :
    Option (List { ctx : D006Genetic.Context // D006Genetic.Eligible ctx }) := do
  let rows := c.rows.filter fun row => match row.item with
    | .geneticDisease _ => true
    | _ => false
  let keys ← rows.mapM c.bundleAssignment
  keys.eraseDups.mapM fun key => do
    let members ← (assignedMembers c.bundleAssignment rows key).mapM fun row => do
      let .geneticDisease disease := row.item | none
      let exam ← c.geneticExamination { row with item := disease }
      return exam.val
    let anchor :: _ := members | none
    let template ← c.geneticContext key.identity
    let ids := members.map (·.performance.id)
    let context ← match members with
      | [single] => do
        let grade ← single.group
        some { template with principal := single, item := grade.grade, application := .single }
      | _ => do
        let principal ← c.geneticPrincipal key.identity
        geneticDiseaseDraw anchor.performance members
          ⟨⟨D006Genetic.bundleRule.source, ids, 1⟩, [principal]⟩ template
    let proof ← c.geneticEligible context
    return ⟨context, proof.down⟩

def Input.geneticAssessments (c : Input) : Option (List Individual) :=
  (c.geneticContexts).map (List.map fun ctx => Individual.d006_4 ctx.val ctx.property)

private def Item.extraBundle : Item → Bool
  | .tumorTissue i => decide (i ≠ .sensitivity)
  | .coagulation _ | .endocrine _ | .tumorMarker _ | .hepatitis _ | .specificIge _ | .rhFactor _
  | .viralTiter _ | .classTiter _ _ | .autoantibody _ => true
  | _ => false

private def distinctItems (rows : List (Performance α)) [BEq α] : Bool :=
  let items := rows.map Performance.item
  items.length == items.eraseDups.length

private def Input.coagulationContext (c : Input) (choices : List GroupChoice)
    (p : Performance D006.Item) : D006.Context :=
  { performance := p
    simultaneousSurvey := some c.coagulation
    principalPerformance := if retained choices p.id then some p.id else none }

/-- 日次の一成分と、その成分を計算した区分別の型付き群。
日次だけで確認できない適格性は prerequisite に保持する。 -/
structure BundleEvaluation where
  Context : Type
  Result : Type
  group : Context
  rules : List (Rule Context Result)
  project : Result → Nat
  prerequisite : Prop
  points : Nat
  determines : prerequisite → DeterminesAt rules group
  agrees : prerequisite → ∀ r, Satisfies rules group r → project r = points

private def BundleEvaluation.ofRules {C R : Type} (rules : List (Rule C R))
    (group : C) (prerequisite : Prop) (project : R → Nat) (points : Nat)
    (determines : prerequisite → DeterminesAt rules group)
    (agrees : prerequisite → ∀ r, Satisfies rules group r → project r = points) :
    BundleEvaluation :=
  ⟨C, R, group, rules, project, prerequisite, points, determines, agrees⟩

private def BundleEvaluation.rate {C : Type} (rules : List (Rule C Nat))
    (group : C) (prerequisite : Prop) (points : Nat)
    (determines : prerequisite → DeterminesAt rules group)
    (rate : ∀ p, Satisfies rules group p ↔ p = points) : BundleEvaluation :=
  .ofRules rules group prerequisite id points determines (fun _ p h => (rate p).mp h)

theorem BundleEvaluation.points_iff (e : BundleEvaluation) (checked : e.prerequisite)
    (p : Nat) : (∃ r, Satisfies e.rules e.group r ∧ e.project r = p) ↔ p = e.points := by
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact e.agrees checked r hr
  · rintro rfl
    obtain ⟨r, hr⟩ := (e.determines checked).1
    exact ⟨r, hr, e.agrees checked r hr⟩

private def tumorBundleEvaluation (g : D004Tumor.Group) (valid : g.Valid) :
    BundleEvaluation :=
  .ofRules D004Tumor.groupRules g True (·.total) (D004Tumor.groupPoints g).total
    (fun _ => D004Tumor.group_determines g valid)
    (fun _ _ h => congrArg D004Tumor.GroupResult.total
      ((D004Tumor.group_satisfies_iff _ _).mp h).2)

/-- 二つの読みが使う件数と、三件未満のときに使う採用後の単価合計。 -/
structure HepatitisCounting where
  retainedGroup : D013.DrawGroup
  performedGroup : D013.DrawGroup

def HepatitisCounting.group (g : HepatitisCounting) : HepatitisCountReading → D013.DrawGroup
  | .retained => g.retainedGroup
  | .performed => g.performedGroup

def HepatitisCounting.points (g : HepatitisCounting) (reading : HepatitisCountReading) : Nat :=
  SpecimenTests.groupedBase .hepatitis (g.group reading).count g.retainedGroup.standardSum

theorem hepatitis_retained_output (g : HepatitisCounting) (p : Nat) :
    Satisfies D013.bundleRules g.retainedGroup p ↔ p = g.points .retained :=
  D013.bundle_iff g.retainedGroup p

theorem hepatitis_performed_output (g : HepatitisCounting) (p : Nat)
    (below : g.performedGroup.count < 3 →
      g.retainedGroup.standardSum = g.performedGroup.standardSum) :
    Satisfies D013.bundleRules g.performedGroup p ↔ p = g.points .performed := by
  rw [D013.bundle_iff]
  by_cases small : g.performedGroup.count < 3
  · simp [HepatitisCounting.points, HepatitisCounting.group, below small]
  · simp only [HepatitisCounting.points, HepatitisCounting.group, SpecimenTests.groupedBase]
    have bound : 3 ≤ g.performedGroup.count := by omega
    split <;> (try split) <;> (try split) <;> simp_all <;> omega

def HepatitisCounting.split (g : HepatitisCounting) (reading : HepatitisCountReading) :
    D013.SplitBundle :=
  ⟨g.group reading, g.retainedGroup⟩

def HepatitisCounting.Assessed (g : HepatitisCounting) (reading : HepatitisCountReading) : Prop :=
  g.retainedGroup.Assessed ∧ (g.group reading).Countable

private def hepatitisBundleEvaluation (g : HepatitisCounting) (reading : HepatitisCountReading) :
    BundleEvaluation :=
  .rate D013.splitBundleRules (g.split reading) True (g.points reading)
    (fun _ => D013.split_bundle_determines _) (D013.split_bundle_iff _)

private def hepatitisCountable (g : D013.DrawGroup) : Option { _value : Unit // g.Countable } := do
  let checked := fun c : D013.Context => g.anchor.sameDraw c.performance = some true ∧
    3 ≤ c.item.number ∧ c.item.number ≤ 14
  haveI := List.decidableBAll checked g.tests
  if h : g.tests.length ≠ 0 ∧ (g.tests.map D013.Context.item).Nodup ∧
      (∀ c ∈ g.tests, checked c) then
    return ⟨(), (fun eq => h.1 (congrArg List.length eq)), h.2.1, h.2.2⟩
  else none

private def hepatitisPerformance (p : Performance Item) : Option (Performance D013.Item) :=
  match p.item with
  | .hepatitis i => some { p with item := i }
  | _ => none

private def hepatitisRetained (c : Input) (rows : List (Performance D013.Item))
    (p : Performance D013.Item) : Option { ctx : D013.Context // D013.Eligible ctx } := do
  let ctx : D013.Context :=
    { performance := p, reactorScreenBeforeTreatment := c.hepatitisReactivation p.id,
      simultaneousLocal := if c.hepatitisScreenSurveyConfirmed p.id == some true then
        some (c.rows.filterMap hepatitisPerformance) else none,
      priorClaims := c.hepatitisScreenClaims, otherPayableLocal := some rows }
  let checked := fun (a b : D013.Item) (r : Performance D013.Item) =>
    ((ctx.item = a ∧ r.item = b) ∨ (ctx.item = b ∧ r.item = a)) →
      p.simultaneousWith r = some false
  haveI (a b : D013.Item) := List.decidableBAll (checked a b) rows
  if h : ctx.item ∈ [.hbsAntigen, .hbsAntibody, .hbeAntigen, .hbeAntibody, .hcvAntibody,
        .hbcAntibody, .hbcIgM, .haAntibody, .haIgM] ∧
      (∀ r ∈ rows, checked .hbcAntibody .hbcIgM r) ∧
      (∀ r ∈ rows, checked .haAntibody .haIgM r) then do
    let screen ← D013.checkedReactivation ctx
    return ⟨ctx, D013.daily_eligible_with_screen ctx h.1 screen.property
      (D013.single_choice_of_checked _ _ _ rows rfl h.2.1)
      (D013.single_choice_of_checked _ _ _ rows rfl h.2.2)⟩
  else none

/-- 条項ごとの確認済みの併測単位に日次の共通採否を射影する。 -/
private def Input.classCotest (c : Input) (choices : List GroupChoice)
    (reading : Option CotestReading) (ctx : D012.Context) : D012.Combined :=
  let rows := match reading with
    | none => [ctx]
    | some unit => match titerBucketKey unit ctx with
      | none => [ctx]
      | some key => (c.rows.filterMap Item.titerContext).filter fun row =>
          titerBucketKey unit row == some key
  { members := rows.map (·.performance)
    selected := some ((rows.map (·.performance.id)).filter (retained choices))
    viralTarget := fun id => (rows.find? (·.performance.id == id)).bind (·.target)
    antibodyClass := fun id => (rows.find? (·.performance.id == id)).bind (·.antibodyClass) }

private def Input.classCotests (c : Input) (choices : List GroupChoice)
    (ctx : D012.Context) : D012.ClassCotests :=
  ⟨c.classCotest choices (c.selectionReading D012.classSpecificChoice.id) ctx,
   c.classCotest choices (c.selectionReading D012.viralClassChoice.id) ctx⟩

/-- 共通の読みでは同じ候補群・採否が得られ、従来の併測制約と一致する。 -/
theorem class_cotests_same_reading (c : Input) (choices : List GroupChoice)
    (ctx : D012.Context) (reading : CotestReading)
    (ig : c.selectionReading D012.classSpecificChoice.id = some reading)
    (cross : c.selectionReading D012.viralClassChoice.id = some reading) :
    let g := c.classCotest choices (some reading) ctx
    let legacy := { ctx with combined := some g }
    D012.ClassCotests.Assessed legacy (c.classCotests choices ctx) ↔
      D012.classSpecificChoice.holds legacy () ∧ D012.viralClassChoice.holds legacy () := by
  simpa only [Input.classCotests, ig, cross] using
    D012.ClassCotests.assessed_same { ctx with combined := some (c.classCotest choices (some reading) ctx) } _ rfl

private def Input.coagulationAssessment (c : Input)
    (g : D006.DrawGroup) : Option { group : D006.DrawGroup // group.Valid } := do
  let surveyed := c.coagulation
  let relation := fun (ctx : D006.Context) (p : Performance D006.Item) =>
    p.item ∈ D006.competingMarkers → p.id ≠ ctx.performance.id →
      ctx.performance.simultaneousWith p = some false ∨
        (ctx.performance.simultaneousWith p = some true ∧
          ctx.principalPerformance = some ctx.performance.id)
  let checked := fun ctx : D006.Context =>
    ctx.item ∈ [D006.Item.antithrombinActivity, .pic, .dDimer, .tat, .prothrombinFragment] ∧
      g.anchor.sameDraw ctx.performance = some true ∧
      ctx.simultaneousSurvey = some surveyed ∧
      (ctx.item ∈ D006.competingMarkers → ∀ p ∈ surveyed, relation ctx p)
  haveI (ctx : D006.Context) : Decidable (checked ctx) := by
    haveI : ∀ p, Decidable (relation ctx p) := fun _ => by unfold relation; infer_instance
    haveI := List.decidableBAll (relation ctx) surveyed
    unfold checked
    infer_instance
  haveI := List.decidableBAll checked g.tests
  if h : g.tests.length ≠ 0 ∧ (g.tests.map (·.performance.id)).Nodup ∧
      ((g.tests.filter fun ctx => ctx.item.bundleEligible).map D006.Context.item).Nodup ∧
      (∀ ctx ∈ g.tests, checked ctx) then
    return ⟨g, (fun eq => h.1 (congrArg List.length eq)), h.2.1, h.2.2.1,
      fun ctx member => by
        obtain ⟨item, draw, survey, related⟩ := h.2.2.2 ctx member
        exact ⟨D006.daily_item_eligible ctx item (fun competing =>
          ⟨surveyed, survey, related competing⟩), draw⟩⟩
  else none

private theorem tumor_marker_draw_member (anchor : Performance D009.Item) (rows : List D009.Context)
    (nipple : Performance D009.Item → Option Nat) (draw : D009.Bundle)
    (built : tumorMarkerDraw anchor rows nipple = some draw) {ctx : D009.Context}
    (member : ctx ∈ draw.members) : ctx ∈ rows := by
  unfold tumorMarkerDraw at built
  obtain ⟨key, _, result⟩ := Option.bind_eq_some_iff.mp built
  dsimp only at result
  split at result
  · contradiction
  · obtain rfl := Option.some.inj result.symm
    exact (List.mem_filter.mp (List.mem_filter.mp member).1).1

private def markerBundleStructure (g : D009.Bundle) : Prop :=
  g.members.length ≠ 0 ∧ g.items.Nodup ∧
    ∀ c ∈ g.members, 2 ≤ c.performance.item.number ∧
      c.performance.sameDraw g.anchor = some true

private def Input.markerContext (c : Input) (p : Performance D009.Item) :
    Option { ctx : D009.Context // D009.Eligible ctx } := do
  let assessment ← c.markerAssessment p
  let episode ← c.markerEpisode p
  let management ← c.markerPlannedManagement p
  let month := Period.month p.site.date.month
  let ctx : D009.Context :=
    { performance := p, route := .d009, bloodSpecimen := true
      malignancySuspectedFromCareAndNonMarkerTests := assessment.stronglySuspected = true
      malignancyConfirmed := some assessment.confirmed
      plannedManagementInProgress := some management
      history := some episode.claims, episode := some episode.period }
  if h : assessment.stronglySuspected = true ∧ assessment.confirmed = false ∧
      episode.period.Contains p.site.date ∧ D009.prior ctx episode.period .diagnosticEpisode = some 0 ∧
      management = false ∧ month.Contains p.site.date ∧ D009.prior ctx month .management = some 0 ∧
      p.item.number ∈ [4, 5, 13] ∧ p.item.variant = 0 then
    return ⟨ctx, by
      obtain ⟨suspected, confirmed, contains, prior, noManagement, inMonth, monthly, item, variant⟩ := h
      exact D009.eligible_of_diagnostic ctx rfl suspected (congrArg some confirmed)
        (Or.inl ⟨_, rfl, contains, 0, prior, Nat.le_refl _⟩) (congrArg some noManagement)
        ⟨month, rfl, inMonth, 0, monthly, Nat.le_refl _⟩
        (D009.diagnostic_remainder_daily ctx item variant)⟩
  else none

private theorem marker_eligible_of_structure (g : D009.Bundle)
    (structureChecked : markerBundleStructure g)
    (eligible : ∀ c ∈ g.members, D009.Eligible c) : g.Eligible :=
  ⟨fun eq => structureChecked.1 (congrArg List.length eq), structureChecked.2.1,
    fun c hc => ⟨eligible c hc, (structureChecked.2.2 c hc).1⟩,
    by
      simp only [satisfies_cons, satisfies_nil, and_true, D009.sameDayNippleRule]
      exact fun c hc => Or.inl (structureChecked.2.2 c hc).2⟩

private def autoantibodyAssessment (g : D014.BundleGroup) :
    Option { group : D014.BundleGroup // group.Assessed } := do
  let checked := fun c : D014.Context =>
    c.item ∈ [D014.Item.rnpQuant, .smQuant, .ssbQuant] ∧ c.performance.site = g.site
  haveI := List.decidableBAll checked g.tests
  if h : g.tests.length ≠ 0 ∧ (g.tests.map D014.Context.item).Nodup ∧
      (∀ c ∈ g.tests, checked c) then
    return ⟨g, (fun eq => h.1 (congrArg List.length eq)), h.2.1, fun c member => by
      obtain ⟨item, site⟩ := h.2.2 c member
      exact ⟨(D014.daily_item_eligible c item).1, (D014.daily_item_eligible c item).2,
        congrArg Site.patient site, congrArg Site.institution site⟩⟩
  else none

/-- 日次に接続した包括群。各構成子が区分側の入力型を保持する。 -/
inductive DailyBundle where
  | tumor (group : D004Tumor.Group) (valid : group.Valid)
  | coagulation (group : D006.DrawGroup) (valid : group.Valid)
  | chemistry (items : List BloodChemistry.Item)
  | endocrine (items : List D008.BundleItem)
  | marker (group : D009.Bundle) (eligible : group.Eligible)
  | rh (group : D011.Context) (eligible : D011.Eligible group)
  | hepatitis (group : HepatitisCounting) (reading : HepatitisCountReading)
      (assessed : group.Assessed reading)
  | ige (group : D015.IgeDraw) (assessed : group.Assessed)
  | viral (group : D012.ViralGroup) (assessed : group.Assessed)
  | classTiter (group : D012.ClassGroup) (cotests : D012.Context → D012.ClassCotests)
      (assessed : group.SplitAssessed cotests)
  | autoantibody (group : D014.BundleGroup) (assessed : group.Assessed)
  | genetic (group : { ctx : D006Genetic.Context // D006Genetic.Eligible ctx })
  | panel (draw : D006PlasmaPanel.Draw) (items : List D006PlasmaPanel.Assessed)
      (assessed : draw.Assesses items)

def DailyBundle.evaluation : DailyBundle → BundleEvaluation
  | .tumor g valid => tumorBundleEvaluation g valid
  | .coagulation g valid =>
    .ofRules D006.drawRules g True (·.total) (D006.drawPoints g)
      (fun _ => D006.draw_determines g valid) (fun _ _ h => (D006.draw_satisfies_iff _ _ |>.mp h).2.2.2)
  | .chemistry items =>
    .rate [BloodChemistry.pointsRule] items True (BloodChemistry.pointsForItems items)
      (fun _ => BloodChemistry.determines_points items)
      (fun p => by simpa [satisfies_cons, satisfies_nil] using BloodChemistry.pointsRule_iff items p)
  | .endocrine items =>
    .rate D008.bundleRules items True (D008.bundlePoints items)
      (fun _ => D008.bundle_determines items trivial) (D008.bundle_iff items)
  | .marker g eligible =>
    .rate D009.bundleRules g.items True (D009.bundlePoints g.items)
      (fun _ => D009.bundle_determines g eligible) (D009.bundle_iff g.items)
  | .rh g eligible =>
    .rate D011.rules g True g.performance.item.points
      (fun _ => D011.determines g eligible) (D011.rate_iff g)
  | .hepatitis g reading _ => hepatitisBundleEvaluation g reading
  | .ige g assessed =>
    .rate D015.igeRules g True (SpecimenTests.groupedBase .specificIgE g.tests.length 0)
      (fun _ => D015.ige_determines g assessed) (D015.ige_legacy_iff g)
  | .viral g assessed =>
    .rate D012.viralRules g True (SpecimenTests.groupedBase .viralAntibodies g.targetCount 79)
      (fun _ => D012.viral_determines g assessed) (D012.viral_legacy_iff g)
  | .classTiter g cotests assessed =>
    .rate D012.classGroupRules g True
      (SpecimenTests.groupedBase .classSpecificViralAntibodies g.targetCount 200)
      (fun _ => D012.class_group_split_determines g cotests assessed)
      (D012.class_group_legacy_iff g)
  | .autoantibody g assessed =>
    .rate D014.bundleRules g True (SpecimenTests.groupedBase .autoantibodies g.count g.sum)
      (fun _ => D014.bundle_determines g assessed) (D014.bundle_iff g)
  | .genetic g =>
    .ofRules D006Genetic.rules g.val True (·.total) (Individual.d006_4 g.val g.property).points
      (fun _ => D006Genetic.determines g.val g.property)
      (fun _ _ h => congrArg D006Genetic.Result.total ((D006Genetic.satisfies_iff _ _).mp h).2)
  | .panel draw xs assessed =>
    .ofRules D006PlasmaPanel.bundleRules xs True
      (·.total) (D006PlasmaPanel.bundlePoints xs).total
      (fun _ => D006PlasmaPanel.determines_draw draw xs assessed)
      (fun _ _ h => congrArg D006PlasmaPanel.DrawPoints.total ((D006PlasmaPanel.bundle_iff _ _).mp h))

theorem DailyBundle.prerequisite (e : DailyBundle) : e.evaluation.prerequisite := by
  cases e <;> exact trivial

theorem DailyBundle.prerequisite_of_non_hepatitis (e : DailyBundle)
    (_ : ∀ group reading assessed, e ≠ .hepatitis group reading assessed) :
    e.evaluation.prerequisite :=
  e.prerequisite

def DailyBundle.points (b : DailyBundle) : Nat := b.evaluation.points

private def Input.viralMeasurement (c : Input) (choices : List GroupChoice)
    (p : Performance Item) :
    Option { pair : D012.Context × D012.Target //
      pair.1.performance.item = .local .viralTiter ∧ pair.1.target = some pair.2 ∧
      D012.Eligible pair.1 } := do
  let .viralTiter target := p.item | none
  if allowed : target ≠ .parvovirusB19 ∧ target ≠ .influenzaA ∧ target ≠ .influenzaB then
    if necessary : c.viralTreatmentNecessary p.id = some true then
      let performance : Performance D012.RelatedTest := { p with item := .local .viralTiter }
      let candidates := choices.filter fun choice =>
        choice.group.source == D012.viralClassChoice.source && choice.group.members.contains p.id
      let picked ← match candidates with
        | [] => some none
        | [choice] => some (some choice)
        | _ => none
      let rows : List D012.Context := match picked with
        | none => [{ performance, target := some target }]
        | some choice => (c.rows.filterMap Item.titerContext).filter
            fun row => choice.group.members.contains row.performance.id
      let keep := picked.map (·.selected) |>.getD [p.id]
      let combined : D012.Combined := { members := rows.map (·.performance), selected := some keep }
      let ctx : D012.Context := {
        performance
        target := some target
        treatmentNecessity := c.viralTreatmentNecessary p.id
        combined := some combined }
      haveI := List.decidableBAll (fun q : Performance D012.RelatedTest =>
        q.site.patient = performance.site.patient ∧ q.site.institution = performance.site.institution)
        combined.members
      haveI : Decidable (combined.Valid performance) := by
        unfold D012.Combined.Valid
        infer_instance
      if valid : combined.Valid performance then
        let bucket : List D012.Context :=
          rows.map fun row => if row.performance = performance then ctx else row
        have members : combined.members = bucket.map (·.performance) := by
          simp only [combined, bucket, List.map_map, Function.comp_def]
          congr 1
          funext row
          split <;> simp_all [ctx]
        have member : ctx ∈ bucket := by
          have present : performance ∈ rows.map (·.performance) := valid.1
          obtain ⟨row, hr, eq⟩ := List.mem_map.mp present
          exact List.mem_map.mpr ⟨row, hr, by simp [eq]⟩
        if kept : p.id ∈ keep then
          match checked : checkedCrossTiterChoice bucket keep with
          | none => none
          | some choice =>
            have chosen : choice.selected = keep := by
              unfold checkedCrossTiterChoice at checked
              dsimp only at checked
              split at checked
              · contradiction
              · cases checked
                rfl
            have cross := viral_cross_projection bucket keep ctx combined rfl valid members rfl
              member choice checked (by simpa [chosen] using kept)
            return ⟨(ctx, target), rfl, rfl,
              D012.viral_titer_eligible ctx rfl rfl allowed.1 allowed.2 necessary cross⟩
        else none
      else none
    else none
  else none

private def Input.viralBundle (c : Input) (choices : List GroupChoice)
    (anchor : Performance Item) (members : List (Performance Item)) :
    Option { g : D012.ViralGroup // g.Assessed } := do
  let checked ← members.mapM (c.viralMeasurement choices)
  let measurements := checked.map Subtype.val
  let first : Performance D012.RelatedTest := { anchor with item := .local .viralTiter }
  haveI := List.decidableBAll (fun pair : D012.Context × D012.Target =>
    first.sameSpecimen pair.1.performance = some true) measurements
  if valid : measurements.length ≠ 0 ∧ (measurements.map (·.1.performance.id)).Nodup ∧
      (∀ pair ∈ measurements, first.sameSpecimen pair.1.performance = some true) then
    return ⟨⟨first, measurements⟩, (fun h => valid.1 (congrArg List.length h)), valid.2.1,
      fun pair member => by
        obtain ⟨row, _, rfl⟩ := List.mem_map.mp member
        exact ⟨row.property.1, row.property.2.1, valid.2.2 _ member, row.property.2.2⟩⟩
  else none

/-- 採否適用後の一キーの実施を区分別の型付き群に渡す。
D013の実施件数の読みでは、採否適用前の同じキーの実施も受け取る。 -/
def Input.extraBundleGroup (c : Input) (choices : List GroupChoice)
    (key : BundleKey) (performed members : List (Performance Item)) :
    Option (List DailyBundle) := do
  match members with
  | [] => some []
  | anchor :: rest =>
    match anchor.item with
    | .tumorTissue _ =>
      let typed := members.filterMap fun p => match p.item with
        | .tumorTissue i => some ({ p with item := i } : Performance D004Tumor.Item)
        | _ => none
      match c.tumorTissueGroups typed with
      | some groups => return groups.val.attach.map fun g => .tumor g.val (groups.property.1 g.val g.property)
      | none =>
        let group ← c.tumorTissueGroup typed
        return [.tumor group.val group.property.1]
    | .coagulation item =>
      let typed := members.filterMap fun p => match p.item with
        | .coagulation i => some ({ p with item := i } : Performance D006.Item)
        | _ => none
      if !distinctItems typed then none else
        let rows := typed.map (c.coagulationContext choices)
        let draw ← coagulationDraw { anchor with item := item } rows
        -- 対象の五項目はフィブリノゲン迅速測定加算の対象外。
        let group ← c.coagulationAssessment draw
        return [.coagulation group.val group.property]
    | .endocrine _ =>
      let typed := members.filterMap fun p => match p.item with
        | .endocrine i => some ({ p with item := ⟨i, .blood⟩ } : Performance D008.BundleItem)
        | _ => none
      if !distinctItems typed then none else
        let items ← endocrineDraw c.site key.identity none typed
        return [.endocrine items]
    | .tumorMarker item =>
      let typed := members.filterMap fun p => match p.item with
        | .tumorMarker i => some ({ p with item := i } : Performance D009.Item)
        | _ => none
      if !distinctItems typed then none else
        let assessed ← typed.mapM c.markerContext
        let rows := assessed.map Subtype.val
        match built : tumorMarkerDraw { anchor with item := item } rows (fun _ => none) with
        | none => none
        | some draw =>
          haveI := List.decidableBAll (fun ctx : D009.Context =>
            2 ≤ ctx.performance.item.number ∧ ctx.performance.sameDraw draw.anchor = some true)
            draw.members
          haveI : Decidable (markerBundleStructure draw) := by
            unfold markerBundleStructure
            infer_instance
          if checked : markerBundleStructure draw then
            return [.marker draw (marker_eligible_of_structure draw checked (by
              intro ctx member
              obtain ⟨entry, _, rfl⟩ := List.mem_map.mp
                (tumor_marker_draw_member _ _ _ draw built member)
              exact entry.property))]
          else none
    | .rhFactor _ =>
      let factors := members.filterMap fun p => match p.item with
        | .rhFactor factor => some ({ p with item := factor } : Performance Nat)
        | _ => none
      let context : D011.Context := { performance := { anchor with item := .otherRh } }
      match h : rhSpecimenInput context factors with
      | none => none
      | some group => return [.rh group (rhSpecimenInput_eligible context factors group h)]
    | .hepatitis item =>
      let reading ← if performed.length == members.length then some .retained
        else c.hepatitisCountReading
      let typed ← members.mapM hepatitisPerformance
      let allTyped ← performed.mapM hepatitisPerformance
      let payable := (c.rows.filterMap hepatitisPerformance).filter fun p => retained choices p.id
      let assessed ← typed.mapM (hepatitisRetained c payable)
      let draw : D013.DrawGroup := ⟨{ anchor with item := item }, assessed.map Subtype.val⟩
      let performedDraw : D013.DrawGroup := ⟨draw.anchor, allTyped.map fun p => { performance := p }⟩
      let grouped : HepatitisCounting := ⟨draw, performedDraw⟩
      let structureChecked ← hepatitisCountable draw
      let counted ← hepatitisCountable (grouped.group reading)
      return [.hepatitis grouped reading ⟨draw.assessed_of_countable structureChecked.property (by
        intro ctx member
        obtain ⟨entry, _, rfl⟩ := List.mem_map.mp member
        exact entry.property), counted.property⟩]
    | .specificIge antigen =>
      let antigen ← antigen
      let tail ← rest.mapM fun p => do
        let .specificIge antigen := p.item | none
        let antigen ← antigen
        let typed : { p : Performance D015.Item // p.item = .specificIge } :=
          ⟨{ p with item := .specificIge }, rfl⟩
        return (typed, antigen)
      let first : Performance D015.Item := { anchor with item := .specificIge }
      let rows := (first, antigen) :: tail.map (fun (p, antigen) => (p.val, antigen))
      let ids := rows.map Prod.snd
      if distinct : ids.eraseDups != ids then none else
        match output : specificIgeDraw first rows with
        | none => none
        | some draw =>
          have nodup : ids.Nodup := by
            have eq : ids.eraseDups = ids := by simpa using distinct
            rw [← eq]
            exact SpecimenOutpatientDay.deduplicatedItems_nodup ids
          have typed : ∀ row ∈ rows, row.1.item = .specificIge := by
            intro row member
            rcases List.mem_cons.mp member with same | inTail
            · subst row
              rfl
            · obtain ⟨⟨p, _⟩, _, rfl⟩ := List.mem_map.mp inTail
              exact p.property
          return [.ige draw (specificIgeDraw_assessed first rows draw output
            ⟨antigen, List.mem_cons_self⟩ nodup typed)]
    | .viralTiter _ =>
      let group ← c.viralBundle choices anchor members
      return [.viral group.val group.property]
    | .classTiter _ _ =>
      let rows := members.filterMap fun p => match p.item with
        | .classTiter t a =>
          let test : D012.Context := {
            performance := { p with item := .local .classSpecificTiter }
            target := some t
            antibodyClass := some a }
          some (test, t)
        | _ => none
      let draw ← classSpecimen { anchor with item := .local .classSpecificTiter } rows
      let cotests := c.classCotests choices
      if assessed : draw.SplitAssessed cotests then some [.classTiter draw cotests assessed]
      else none
    | .autoantibody _ =>
      let typed := members.filterMap fun p => match p.item with
        | .autoantibody i => some ({ p with item := i } : Performance D014.Item)
        | _ => none
      if !c.autoantibodyDayConfirmed then none else
        let rows := typed.map fun p => ({ performance := p } : D014.Context)
        let group ← autoantibodyAssessment ⟨c.site, rows⟩
        return [.autoantibody group.val group.property]
    | _ => none

/-- 一キーの出力から構成した群の規則を、点数成分に対して両方向に照合する。 -/
theorem extra_bundle_group_output (c : Input) (choices : List GroupChoice) (key : BundleKey)
    (performed kept : List (Performance Item)) (ps : List Nat)
    (output : (c.extraBundleGroup choices key performed kept).map (List.map DailyBundle.points) =
      some ps) :
    ∃ groups, c.extraBundleGroup choices key performed kept = some groups ∧
      ps = groups.map DailyBundle.points ∧
      ∀ group ∈ groups, group.evaluation.prerequisite →
        DeterminesAt group.evaluation.rules group.evaluation.group ∧
        ∀ p, (∃ r, Satisfies group.evaluation.rules group.evaluation.group r ∧
          group.evaluation.project r = p) ↔ p = group.points := by
  obtain ⟨groups, built, rfl⟩ := Option.map_eq_some_iff.mp output
  exact ⟨groups, built, rfl, fun g _ h => ⟨g.evaluation.determines h, g.evaluation.points_iff h⟩⟩

def Input.extraBundleGroups (c : Input) (choices : List GroupChoice) :
    Option (List (BundleKey × List DailyBundle)) := do
  let rows := c.rows.filter (·.item.extraBundle)
  let keys ← rows.mapM Input.assignment
  let kept := rows.filter fun p => retained choices p.id
  keys.eraseDups.mapM fun key => do
    let groups ← c.extraBundleGroup choices key
      (assignedMembers Input.assignment rows key) (assignedMembers Input.assignment kept key)
    return (key, groups)

private theorem mapM_some_member (f : α → Option β) {xs : List α} {ys : List β}
    (built : xs.mapM f = some ys) {y : β} (member : y ∈ ys) :
    ∃ x ∈ xs, f x = some y := by
  induction xs generalizing ys with
  | nil =>
    have empty : ys = [] := by simpa using built.symm
    simp [empty] at member
  | cons x xs ih =>
    simp only [List.mapM_cons, bind, Option.bind] at built
    cases hx : f x with
    | none => simp [hx] at built
    | some a =>
      cases ht : xs.mapM f with
      | none => simp [hx, ht] at built
      | some tail =>
        have eq : a :: tail = ys := by simpa [hx, ht] using built
        subst ys
        rcases List.mem_cons.mp member with rfl | h
        · exact ⟨x, by simp, hx⟩
        · obtain ⟨row, inTail, eq⟩ := ih ht h
          exact ⟨row, by simp [inTail], eq⟩

theorem extra_bundle_group_members (c : Input) (choices : List GroupChoice)
    {groups : List (BundleKey × List DailyBundle)} (built : c.extraBundleGroups choices = some groups)
    {key : BundleKey} {es : List DailyBundle} (member : (key, es) ∈ groups) :
    let rows := c.rows.filter (·.item.extraBundle)
    let kept := rows.filter fun p => retained choices p.id
    c.extraBundleGroup choices key
      (assignedMembers Input.assignment rows key) (assignedMembers Input.assignment kept key) =
      some es := by
  unfold Input.extraBundleGroups at built
  obtain ⟨keys, _, mapped⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨found, _, h⟩ := mapM_some_member _ mapped member
  obtain ⟨es', made, eq⟩ := Option.bind_eq_some_iff.mp h
  cases eq
  exact made

def Input.extraBundlePoints (c : Input) (choices : List GroupChoice) :
    Option (List Nat) :=
  (c.extraBundleGroups choices).map fun groups =>
    groups.flatMap fun (_, evaluations) => evaluations.map DailyBundle.points

theorem extra_bundle_points (c : Input) (choices : List GroupChoice) (ps : List Nat)
    (output : c.extraBundlePoints choices = some ps) :
    ∃ groups, c.extraBundleGroups choices = some groups ∧
      ∀ p ∈ ps, ∃ key es e, (key, es) ∈ groups ∧ e ∈ es ∧ e.points = p ∧
        (e.evaluation.prerequisite → DeterminesAt e.evaluation.rules e.evaluation.group ∧
          (∃ r, Satisfies e.evaluation.rules e.evaluation.group r ∧ e.evaluation.project r = p)) := by
  obtain ⟨groups, hg, rfl⟩ := Option.map_eq_some_iff.mp output
  refine ⟨groups, hg, ?_⟩
  intro p hp
  obtain ⟨⟨key, es⟩, hk, mapped⟩ := List.mem_flatMap.mp hp
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp mapped
  exact ⟨key, es, e, hk, he, rfl, fun h =>
    ⟨e.evaluation.determines h, (e.evaluation.points_iff h _).mpr rfl⟩⟩

def Input.individualRows (c : Input) (choices : List GroupChoice) :
    List (Performance SpecimenJudgment.Test) :=
  (c.rows.filterMap fun row => match row.item with
    | .individual test => if retained choices row.id then some { row with item := test } else none
    | _ => none)

private def Input.individuals (c : Input) (choices : List GroupChoice) : Option (List Individual) :=
  (c.individualRows choices).mapM fun row => do
    let confirmed ←
      match c.lungPanelTogether.find? (fun pair => pair.1.performance.id == row.id) with
      | none => c.individualFacts row.id
      | some (context, surveyed) => do
        let ctx ← lungPanelInput context surveyed choices
        let eligible ← c.lungPanelEligible ctx
        return Individual.d006_24 ctx eligible.down
    if confirmed.performance == row && c.individualStandalone row.id == some true then
      some confirmed
    else none

theorem individual_candidates_exclude (c : Input) (choices : List GroupChoice)
    (row : Performance SpecimenJudgment.Test) (excluded : retained choices row.id = false) :
    row ∉ c.individualRows choices := by
  intro member
  obtain ⟨p, _, projected⟩ := List.mem_filterMap.mp member
  cases h : p.item <;> simp [h] at projected
  obtain ⟨kept, rfl⟩ := projected
  simp [excluded] at kept

private def Input.validCollectionRows (c : Input) : Bool :=
  let ids := c.collectionRows.map (·.1.id)
  ids.eraseDups == ids && c.collectionRows.all fun (p, testId) =>
    p.site == c.site && !p.item.inpatient && c.collectionFactsConfirmed p.id == some true &&
    !c.rows.any (·.id == p.id) &&
    (!SpecimenCollection.isSeries p.item.item || p.series == some p.item.seriesId) &&
    c.rows.any (fun row => row.id == testId &&
      (!p.specimen.isSome || row.specimen == p.specimen))

/-- D006-12・D006-27を当日確認済みの採血IDごとに集約する。 -/
def Input.individualBundleGroups (c : Input) (rows : List Individual) :
    Option (List ((Site × Nat) × DailyBundle)) := do
  let panel : List ((Site × Nat) × D006PlasmaPanel.DrawMeasurement) ←
    (rows.filter (·.plasmaPanelItem.isSome)).mapM fun i => do
      let measurement ← i.plasmaMeasurement
      let key ← c.bundleAssignment { i.performance with item := .individual i.performance.item }
      return ((key.site, key.identity), measurement.val)
  let draws := (panel.map Prod.fst).eraseDups
  draws.mapM fun draw => do
    let measurements := (panel.filter fun p => p.1 == draw).map Prod.snd
    let xs : List D006PlasmaPanel.Assessed := measurements.map D006PlasmaPanel.DrawMeasurement.assessment
    let first ← xs.head?
    let covered ← c.plasmaDrawCoverage draw
    if !decide (covered.Perm (xs.map D006PlasmaPanel.Assessed.performance)) then none else
      let group := D006PlasmaPanel.Draw.fromMeasurements first.performance measurements
      if h : group.members = some (xs.map D006PlasmaPanel.Assessed.performance) ∧
          (xs.map fun x : D006PlasmaPanel.Assessed => x.performance.item).Nodup ∧
          (measurements.map D006PlasmaPanel.DrawMeasurement.id).Nodup then
        return (draw, .panel group xs ⟨h.1, h.2.1, fun x member => by
          obtain ⟨m, hm, rfl⟩ := List.mem_map.mp member
          exact D006PlasmaPanel.Draw.fromMeasurements_member_points _ measurements h.2.2 hm⟩)
      else none

theorem rh_rate_projection (g : D011.Context) (p : Nat) :
    Satisfies D011.rules g p ↔ p = g.performance.item.points :=
  D011.rate_iff g p

/-- 日次で使う点数式と、区分別規則の結果との対応。型付き群の作成と
適格性の確認は、点数の射影とは別の条件として扱う。 -/
theorem daily_d004_2_points (g : D004Tumor.Group) (valid : g.Valid)
    (r : D004Tumor.GroupResult) :
    DeterminesAt D004Tumor.groupRules g ∧
      (Satisfies D004Tumor.groupRules g r ↔ r = D004Tumor.groupPoints g) :=
  ⟨D004Tumor.group_determines g valid, by rw [D004Tumor.group_satisfies_iff, and_iff_right valid]⟩

theorem daily_d006_points (g : D006.DrawGroup) (valid : g.Valid) :
    DeterminesAt D006.drawRules g ∧
      ∀ r, Satisfies D006.drawRules g r → r.total = D006.drawPoints g :=
  ⟨D006.draw_determines g valid, fun r h => (D006.draw_satisfies_iff g r |>.mp h).2.2.2⟩

theorem daily_d007_points (items : List BloodChemistry.Item) (p : Nat) :
    DeterminesAt [BloodChemistry.pointsRule] items ∧
      (BloodChemistry.pointsRule.holds items p ↔ p = BloodChemistry.pointsForItems items) :=
  ⟨BloodChemistry.determines_points items, BloodChemistry.pointsRule_iff items p⟩

theorem daily_d008_points (items : List D008.BundleItem) (p : Nat) :
    DeterminesAt D008.bundleRules items ∧
      (Satisfies D008.bundleRules items p ↔ p = D008.bundlePoints items) :=
  ⟨D008.bundle_determines items trivial, D008.bundle_iff items p⟩

theorem daily_d009_points (g : D009.Bundle) (eligible : g.Eligible) (p : Nat) :
    DeterminesAt D009.bundleRules g.items ∧
      (Satisfies D009.bundleRules g.items p ↔ p = D009.bundlePoints g.items) :=
  ⟨D009.bundle_determines g eligible, D009.bundle_iff g.items p⟩

theorem daily_d011_points (g : D011.Context) (eligible : D011.Eligible g) (p : Nat) :
    DeterminesAt D011.rules g ∧
      (Satisfies D011.rules g p ↔ p = g.performance.item.points) :=
  ⟨D011.determines g eligible, rh_rate_projection g p⟩

theorem daily_d012_11_points (g : D012.ViralGroup) (assessed : g.Assessed) (p : Nat) :
    DeterminesAt D012.viralRules g ∧
      (Satisfies D012.viralRules g p ↔
        p = SpecimenTests.groupedBase .viralAntibodies g.targetCount 79) :=
  ⟨D012.viral_determines g assessed, D012.viral_legacy_iff g p⟩

theorem daily_d012_46_points (g : D012.ClassGroup) (assessed : g.Assessed) (p : Nat) :
    DeterminesAt D012.classGroupRules g ∧
      (Satisfies D012.classGroupRules g p ↔
        p = SpecimenTests.groupedBase .classSpecificViralAntibodies g.targetCount 200) :=
  ⟨D012.class_group_determines g assessed, D012.class_group_legacy_iff g p⟩

theorem daily_d013_points (g : D013.DrawGroup) (assessed : g.Assessed) (count p : Nat)
    (sameCount : count = g.count) :
    DeterminesAt D013.bundleRules g ∧
      (Satisfies D013.bundleRules g p ↔
        p = SpecimenTests.groupedBase .hepatitis count g.standardSum) :=
  ⟨D013.bundle_determines g assessed, sameCount ▸ D013.bundle_iff g p⟩

theorem daily_d014_points (g : D014.BundleGroup) (assessed : g.Assessed) (p : Nat) :
    DeterminesAt D014.bundleRules g ∧
      (Satisfies D014.bundleRules g p ↔
        p = SpecimenTests.groupedBase .autoantibodies g.count g.sum) :=
  ⟨D014.bundle_determines g assessed, D014.bundle_iff g p⟩

theorem daily_d015_points (g : D015.IgeDraw) (assessed : g.Assessed) (p : Nat) :
    DeterminesAt D015.igeRules g ∧
      (Satisfies D015.igeRules g p ↔
        p = SpecimenTests.groupedBase .specificIgE g.tests.length 0) :=
  ⟨D015.ige_determines g assessed, D015.ige_legacy_iff g p⟩

theorem daily_d006_27_points (d : D006PlasmaPanel.Draw) (xs : List D006PlasmaPanel.Assessed)
    (assessed : d.Assesses xs) (p : D006PlasmaPanel.DrawPoints) :
    DeterminesAt D006PlasmaPanel.bundleRules xs ∧
      (Satisfies D006PlasmaPanel.bundleRules xs p ↔ p = D006PlasmaPanel.bundlePoints xs) :=
  ⟨D006PlasmaPanel.determines_draw d xs assessed, D006PlasmaPanel.bundle_iff xs p⟩

private def Input.rapidBasis (c : Input) (choices : List GroupChoice) (id : Nat) :
    Option RapidCountBasis := do
  let row ← c.rows.find? (·.id == id)
  if !retained choices id then return .other (c.rapidOtherBasis id)
  let sameDraw := c.rows.filter fun p => p.draw == row.draw && retained choices p.id
  match row.item with
  | .chemistry item =>
    let p : Performance BloodChemistry.Item := { row with item := item }
    let draw ← p.draw
    chemistryRapidCountBasis p c.chemistry choices (c.drawFacts draw)
  | .coagulation item =>
    let count := (sameDraw.filter fun p => match p.item with
      | .coagulation i => i.bundleEligible
      | _ => false).length
    return if item.bundleEligible && 3 ≤ count then .bundled .coagulation else .individual
  | .endocrine item =>
    let items := sameDraw.filterMap fun p => match p.item with
      | .endocrine i => some (⟨i, .blood⟩ : D008.BundleItem)
      | _ => none
    endocrineRapidCountBasis items ⟨item, .blood⟩
  | .tumorMarker _ =>
    let count := (sameDraw.filter fun p => match p.item with
      | .tumorMarker _ => true
      | _ => false).length
    return if 2 ≤ count then .bundled .tumorMarker else .individual
  | .tumorTissue .sensitivity => some .individual
  | .tumorTissue _ | .rhFactor _ | .hepatitis _ | .specificIge _ | .viralTiter _
  | .classTiter _ _ | .autoantibody _ =>
    some (.other (c.rapidOtherBasis id))
  | .geneticDisease _ => some (.other (c.rapidOtherBasis id))
  | .individual test =>
    if (seriesRule test).isSome || (test.major == 6 && [4, 12, 27].contains test.suffix) then
      some (.other (c.rapidOtherBasis id))
    else some .individual
  | _ => some .individual

private def Input.rapidListed (c : Input) (id : Nat) : Option Bool := do
  let row ← c.rows.find? (·.id == id)
  match row.item with
  | .individual test =>
    if !SpecimenRapidDesignation.listedDivision test.major test.suffix then some false
    else
      let assessed ← c.individualFacts id
      if assessed.performance == { row with item := test } then assessed.rapidListed else none
  | item => item.rapidListed

/-- 指定該当性を導出しても、同一項目IDと実施事実は検査記録に従う。 -/
private def resolveRapidDesignation (listed : Option Bool) (test : Option SpecimenOutpatientDay.RapidTest)
    (confirmed : Option (Option Nat)) : Option (Option Nat) :=
  match listed with
  | some false => some none
  | some true => some (test.map (·.item))
  | none => confirmed

theorem rapid_designation_agrees (t : SpecimenOutpatientDay.RapidTest) :
    resolveRapidDesignation (some true) (some t) none =
      resolveRapidDesignation none (some t) (some (some t.item)) ∧
    resolveRapidDesignation (some false) (some t) none =
      resolveRapidDesignation none (some t) (some none) := ⟨rfl, rfl⟩

private def checkedRapidTest (listed : Option Bool) (test : Option SpecimenOutpatientDay.RapidTest)
    (confirmed : Option (Option Nat)) : Option (Option SpecimenOutpatientDay.RapidTest) := do
  let designation ← resolveRapidDesignation listed test confirmed
  match test, designation with
  | none, _ => some none
  | some t, some key =>
    if t.item != key || !(listed.getD t.designated) then none
    else some (some { t with designated := true })
  | some t, none =>
    if listed.getD t.designated then none else some none

theorem rapid_test_agrees (t : SpecimenOutpatientDay.RapidTest) :
    checkedRapidTest (some t.designated) (some t) none =
      checkedRapidTest none (some t) (some (if t.designated then some t.item else none)) := by
  cases t
  rename_i designated performed explained care outpatient
  cases designated <;> simp [checkedRapidTest, resolveRapidDesignation]

private def Input.checkedRapid (c : Input) (choices : List GroupChoice) (day : Day)
    (rows : List DayTest) : Option Day := do
  if c.additions.selection != .rapid then return day
  let sodiumChloride := (c.chemistry.filter fun row =>
    row.item.billingItem == .sodium).filterMap fun row => (c.rapid row.id).map (·.item)
  if sodiumChloride.eraseDups.length > 1 then none else
  let candidates ← rows.mapM fun row => do
    let test ← checkedRapidTest (c.rapidListed row.id) row.rapid (c.rapidDesignation row.id)
    match test with
    | none => some none
    | some t => (c.rapidBasis choices row.id).map fun basis => some (t, basis)
  day.withAssessedRapid (candidates.filterMap id)

/-- 日次の実施料一覧と、その計算に使った包括評価。 -/
structure PreparedExecution where
  points : List Nat
  bundles : List DailyBundle
  bundle_member : ∀ e ∈ bundles, e.points ∈ points

/-- 元の事実と選択を日次評価へ渡す。対応範囲外・確認不足はいずれも none。 -/
private def Input.prepareFacts (c : Input) (choices : List GroupChoice) :
    Option (Day × PreparedExecution) := do
  let ids := c.rows.map Performance.id
  if decide (c.judgment.status ≠ .outpatient) ||
      !c.collectionHistoryConfirmed || !c.validCollectionRows ||
      (c.collections.length > 1 &&
        !(SpecimenCollection.mixedD400 c.collections && c.d400Reading.isSome)) ||
      !c.collections.all (fun p => SpecimenCollection.isD400 p.item && !p.inpatient) ||
      !c.rows.all (fun p => p.item.supported && p.site == c.site &&
      c.eligible p.id == some true) || ids.eraseDups != ids || c.additions.site != c.site then none
  else
    let _ ← c.checkMycobacterialGroups choices
    let glycemic ← c.confirmGlycemic
    if !glycemic.all (fun (id, (_, selected)) => selected == retained choices id) ||
        !(c.rows.all fun row => match row.item with
          | .chemistry item => !electrolyte item || (c.electrolyteMeasurement row.id).isSome
          | _ => true) then none else
    if c.morphology.length != (c.morphology.map (·.item.item)).eraseDups.length ||
        c.urine.length > 1 then none else
      let urine ← (c.urine.filter fun p => retained choices p.performance.id).mapM fun p =>
        if p.performingInstitution == some p.performance.site.institution &&
            !p.analytes.isEmpty && p.method.isSome &&
            (p.arrangement == some .direct || p.arrangement == some (.contracted (some true)))
        then some D000.points else none
      let specialUrine ← (c.specialUrine.filter fun p => retained choices p.id).mapM fun p => do
        let confirmed ← c.specialUrineFacts p
        specialUrinePoints confirmed.val
      let sediment ← (c.sediment.filter fun p => retained choices p.id).mapM fun p => do
        let paired := choices.any fun choice =>
          choice.group.source == UrineSediment.microscopySelectionRule.source &&
          choice.group.members.contains p.id
        let confirmed ← c.sedimentFacts p paired
        (sedimentCharge confirmed.val).map UrineFecalTests.Charge.total
      let fecal ← (c.fecal.filter fun p => retained choices p.id).mapM fun p => do
        let confirmed ← c.fecalFacts p
        return UrineFecalTests.fecalPoints confirmed.val.performance.item
      let punctureFluid ← (c.punctureFluid.filter fun p => retained choices p.id).mapM fun p => do
        let (confirmed, _) ← c.punctureFluidFacts p
        D004.scheduled confirmed.val
      let sensitivity ← (c.rows.filterMap fun p => match p.item with
        | .tumorTissue .sensitivity =>
          if retained choices p.id then some ({ p with item := .sensitivity } : Performance D004Tumor.Item) else none
        | _ => none).mapM fun p => do
          let _ ← c.tumorSensitivityFacts p
          return D004Tumor.Item.sensitivity.points
      let morphology ← c.morphologyPoints choices
      let draws ← c.chemistryDraws choices
      let extra ← c.extraBundleGroups choices
      let ketones ← (c.ketones.filter fun p => retained choices p.id).mapM
        (fun p => p.item.scheduledPoints)
      let pag := c.rows.filterMap fun p => match p.item with
        | .alpPag =>
          if retained choices p.id then some (BloodChemistryLate.Item.points .alpIsoenzymesPag) else none
        | _ => none
      let individuals ← c.individuals choices
      let panels ← c.individualBundleGroups individuals
      let geneticContexts ←
        ({ c with rows := c.rows.filter (fun row => retained choices row.id) }).geneticContexts
      let genetic := geneticContexts.map fun ctx => Individual.d006_4 ctx.val ctx.property
      if individuals.any (fun i => i.performance.item.major == 6 && i.performance.item.suffix == 4 &&
          genetic.any (fun g => g.performance.draw == i.performance.draw)) then none else
      let geneticTests ← (c.rows.filterMap fun row => match row.item with
        | .geneticDisease disease => some ({ row with item := disease } : Performance Nat)
        | _ => none).mapM fun row => do
          let main := genetic.find? (fun main => main.performance.draw == row.draw)
          if retained choices row.id then
            let chosen ← main
            return c.test row.id chosen.performance.item
              (if chosen.performance.id == row.id then some true else c.excludedJudgmentCandidate)
          else
            let test := main.map (·.performance.item)
            let test ← test.orElse (fun _ => (c.individualFacts row.id).map (·.performance.item))
            return c.test row.id test c.excludedJudgmentCandidate
      let chemistryBundles := draws.map fun (_, items) => DailyBundle.chemistry items
      let extraBundles := extra.flatMap Prod.snd
      let panelBundles := panels.map Prod.snd
      let geneticBundles := geneticContexts.map DailyBundle.genetic
      let individualPoints := (individuals.filter (·.plasmaPanelItem.isNone)).map Individual.points
      let execution := chemistryBundles.map DailyBundle.points ++
        morphology ++ urine ++ specialUrine ++ sediment ++ fecal ++ punctureFluid ++ sensitivity ++
        extraBundles.map DailyBundle.points ++ pag ++ ketones ++ individualPoints ++
        panelBundles.map DailyBundle.points ++ geneticBundles.map DailyBundle.points
      let bundles := chemistryBundles ++ extraBundles ++ panelBundles ++ geneticBundles
      have bundleMember : ∀ e ∈ bundles, e.points ∈ execution := by
        intro e h
        have mapped (xs : List DailyBundle) (hx : e ∈ xs) :
            e.points ∈ xs.map DailyBundle.points := List.mem_map_of_mem hx
        simp only [bundles, List.mem_append] at h
        rcases h with (((h | h) | h) | h) <;> simp [execution, List.mem_append, mapped _ h]
      let tests := c.tests choices ++ geneticTests
      let day ← Day.withTests ⟨[], [], c.judgment, c.additions⟩ tests
      let day ← c.checkedRapid choices day tests
      let _ ← day.judgment.points
      return (day, ⟨execution, bundles, bundleMember⟩)

def Input.confirmDay (c : Input) (selected : Option (List Nat)) :
    Option (Day × PreparedExecution) := do
  if !c.bundleCoverage then none else
    let choices ← c.resolveDayChoices selected
    c.prepareFacts choices

def Input.prepare (c : Input) (selected : Option (List Nat)) : Option (Day × List Nat) :=
  (c.confirmDay selected).map fun (day, execution) =>
    ({ day with execution := execution.points.map fixedCharge }, execution.points)

theorem tumor_tissue_projection (g : D004Tumor.Group) (valid : g.Valid)
    (points : D004Tumor.GroupResult) :
    Satisfies D004Tumor.groupRules g points ↔ points = D004Tumor.groupPoints g := by
  rw [D004Tumor.group_satisfies_iff, and_iff_right valid]

private theorem prepare_execution {c : Input} {selected : Option (List Nat)} {prep : Day}
    {execution : List Nat} (h : c.prepare selected = some (prep, execution)) :
    prep.execution = execution.map fixedCharge := by
  unfold Input.prepare at h
  obtain ⟨⟨day, points⟩, _, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  rfl

private theorem fixed_charges (points : List Nat) :
    ChargeList (points.map fixedCharge) points := by
  induction points with
  | nil => exact .nil
  | cons _ _ ih => exact .cons rfl ih

theorem morphology_projection (c : BloodMorphology.Context) (base stain : Nat)
    (h : BloodMorphology.assess c = .payable base stain) :
    Satisfies BloodMorphology.individualRules c (base, stain) :=
  (BloodMorphology.payable_iff c base stain).2 h

theorem chemistry_projection (c : Input) (choices : List GroupChoice) (draw : Nat)
    (projected : BloodChemistry.Draw) (points : Nat)
    (h : chemistryDraw choices c.chemistry c.site draw (c.drawFacts draw) = some projected) :
    BloodChemistry.DrawPoints projected points ↔
      (chemistryDraw choices c.chemistry c.site draw (c.drawFacts draw)).bind
        BloodChemistry.points = some points :=
  chemistryDraw_points choices c.chemistry c.site draw (c.drawFacts draw) projected points h

/-- D006の限定項目では、群の適格性を確認すれば、採血の本体点数が
加算込みの既存制約を満たし、他の点数は許されない。 -/
theorem coagulation_projection (g : D006.DrawGroup) (valid : g.Valid)
    (noAddition : ∀ c ∈ g.tests, D006.FibrinogenPrimaryFailure c) :
    D006.Payable g (D006.drawPoints g) ∧
      ∀ q, D006.Payable g q → q = D006.drawPoints g := by
  have zero : ∀ tests : List D006.Context,
      (∀ c ∈ tests, D006.FibrinogenPrimaryFailure c) → D006.Additions tests 0 := by
    intro tests
    induction tests with
    | nil => intro _; rfl
    | cons test rest ih =>
      intro h
      exact ⟨0, 0, (D006.addition_satisfies_iff _ _).2 (.inr ⟨rfl, .inl (h test (by simp))⟩),
        ih (fun c hc => h c (by simp [hc])), rfl⟩
  have payable : D006.Payable g (D006.drawPoints g) := by
    refine ⟨⟨_, _, D006.drawPoints g⟩, 0, (D006.draw_satisfies_iff _ _).2 ⟨valid, rfl, rfl, rfl⟩,
      zero _ noAddition, by simp⟩
  obtain ⟨_, _, unique⟩ := coagulationDraw_points g valid
    (fun c hc => .inr (.inl (noAddition c hc)))
  exact ⟨payable, fun q h => (unique q h).trans (unique _ payable).symm⟩

/-- 加算の選択と、その選択に必要な同一検査の証拠・当日の先行履歴。 -/
structure Confirmed (day : Day) : Prop where
  site : day.additions.site = day.judgment.day.site
  judgment : day.judgment.Eligible
  emergency : day.additions.selection = .emergency →
    SpecimenOutpatientDay.EmergencyConfirmed day.additions ∧
    day.additions.emergencyClaimed = some false ∧ day.additions.priorRapidItems = some [] ∧
    day.additions.nightEarlyMorningAddition = false
  rapid : day.additions.selection = .rapid → ∃ prior,
    day.additions.priorRapidItems = some prior ∧ prior.Nodup ∧ prior.length ≤ 5 ∧
    day.additions.emergencyClaimed = some false

def Input.Scope (c : Input) (selected : Option (List Nat)) : Prop :=
  c.Supported ∧ ∃ prep execution day,
    c.prepare selected = some (prep, execution) ∧
    prep.withCollectionContexts c.dayCollections c.d400Reading = some day ∧ Confirmed prep

/-- 各包括成分の型付き群と点数は prepare と同じ計算から得られる。
区分側に残る前提を満たす成分では、規則の解が存在して一意であり、射影は日次点数と一致する。 -/
theorem scope_bundle_points (c : Input) (selected : Option (List Nat)) (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      c.prepare selected =
        some ({ raw with execution := execution.points.map fixedCharge }, execution.points) ∧
      ∀ e ∈ execution.bundles, e.points ∈ execution.points ∧
        (e.evaluation.prerequisite → DeterminesAt e.evaluation.rules e.evaluation.group ∧
          ∀ p, (∃ r, Satisfies e.evaluation.rules e.evaluation.group r ∧ e.evaluation.project r = p) ↔ p = e.points) := by
  obtain ⟨_, prep, points, _, prepared, _, _⟩ := scope
  obtain ⟨⟨raw, execution⟩, h, eq⟩ := Option.map_eq_some_iff.mp prepared
  exact ⟨raw, execution, h, prepared.trans (congrArg some eq.symm),
    fun e he => ⟨execution.bundle_member e he, fun checked =>
      ⟨e.evaluation.determines checked, e.evaluation.points_iff checked⟩⟩⟩

/-- 日次の項11成分では区分側の適格性を別に仮定しなくてよい。 -/
theorem scope_viral_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g (assessed : D012.ViralGroup.Assessed g),
        DailyBundle.viral g assessed ∈ execution.bundles →
        ∃ points ∈ execution.points, Satisfies D012.viralRules g points ∧
          ∀ other, Satisfies D012.viralRules g other → other = points := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  refine ⟨raw, execution, output, fun g assessed member => ?_⟩
  have inDay := (projected (.viral g assessed) member).1
  exact ⟨(DailyBundle.viral g assessed).points, inDay, (D012.viral_legacy_iff _ _).mpr rfl,
    fun _ h => (D012.viral_legacy_iff _ _).mp h⟩

/-- 日次に出力したD014注1の点数は、区分側規則の一意解である。 -/
theorem scope_autoantibody_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g (assessed : D014.BundleGroup.Assessed g),
        DailyBundle.autoantibody g assessed ∈ execution.bundles →
        ∃ points ∈ execution.points, Satisfies D014.bundleRules g points ∧
          ∀ other, Satisfies D014.bundleRules g other → other = points := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, fun g assessed member =>
    ⟨(DailyBundle.autoantibody g assessed).points, (projected _ member).1,
      (D014.bundle_iff _ _).mpr rfl, fun _ h => (D014.bundle_iff _ _).mp h⟩⟩

/-- 日次のD006包括成分は、区分側の一意な内訳の合計である。 -/
theorem scope_coagulation_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g (valid : D006.DrawGroup.Valid g),
        DailyBundle.coagulation g valid ∈ execution.bundles →
        ∃ points ∈ execution.points, ∃ result, Satisfies D006.drawRules g result ∧
          result.total = points ∧
          ∀ other, Satisfies D006.drawRules g other → other = result := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  refine ⟨raw, execution, output, fun g valid member => ?_⟩
  obtain ⟨⟨result, solved⟩, unique⟩ := D006.draw_determines g valid
  exact ⟨(DailyBundle.coagulation g valid).points, (projected _ member).1, result, solved,
    (D006.draw_satisfies_iff _ _ |>.mp solved).2.2.2,
    fun other h => unique other result h solved⟩

/-- 日次の項46包括点数は、イ・ウを独立に確認した区分側の一意解である。 -/
theorem scope_class_titer_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g cotests (assessed : D012.ClassGroup.SplitAssessed g cotests),
        DailyBundle.classTiter g cotests assessed ∈ execution.bundles →
        ∃ points ∈ execution.points, Satisfies D012.classGroupRules g points ∧
          ∀ other, Satisfies D012.classGroupRules g other → other = points := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, fun g cotests assessed member =>
    ⟨(DailyBundle.classTiter g cotests assessed).points, (projected _ member).1,
      (D012.class_group_legacy_iff _ _).mpr rfl,
      fun _ h => (D012.class_group_legacy_iff _ _).mp h⟩⟩

/-- 日次の採血群に出力した点数はD006-27注1・2の一意な内訳の合計である。 -/
theorem scope_plasma_panel_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ draw xs (assessed : D006PlasmaPanel.Draw.Assesses draw xs),
        DailyBundle.panel draw xs assessed ∈ execution.bundles →
        ∃ points ∈ execution.points, ∃ result, Satisfies D006PlasmaPanel.bundleRules xs result ∧
          result.total = points ∧
          ∀ other, Satisfies D006PlasmaPanel.bundleRules xs other → other = result := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, fun draw xs assessed member =>
    ⟨(DailyBundle.panel draw xs assessed).points, (projected _ member).1,
      D006PlasmaPanel.bundlePoints xs, (D006PlasmaPanel.bundle_iff _ _).mpr rfl, rfl,
      fun _ h => (D006PlasmaPanel.bundle_iff _ _).mp h⟩⟩

/-- 通常の診断期の対応三枝では、日次のD009包括点数が区分側規則の一意解になる。 -/
theorem scope_marker_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g (eligible : D009.Bundle.Eligible g),
        DailyBundle.marker g eligible ∈ execution.bundles →
        ∃ points ∈ execution.points, Satisfies D009.bundleRules g.items points ∧
          ∀ other, Satisfies D009.bundleRules g.items other → other = points := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, fun g eligible member =>
    ⟨(DailyBundle.marker g eligible).points, (projected _ member).1,
      (D009.bundle_iff _ _).mpr rfl, fun _ h => (D009.bundle_iff _ _).mp h⟩⟩

/-- 日次に採用したD013の点数は、確認した件数の読みの下で区分側規則の一意解になる。 -/
theorem scope_hepatitis_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      ∀ g reading (assessed : HepatitisCounting.Assessed g reading),
        DailyBundle.hepatitis g reading assessed ∈ execution.bundles →
        ∃ points ∈ execution.points, Satisfies D013.splitBundleRules (g.split reading) points ∧
          ∀ other, Satisfies D013.splitBundleRules (g.split reading) other → other = points := by
  obtain ⟨raw, execution, output, _, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, fun g reading assessed member =>
    ⟨(DailyBundle.hepatitis g reading assessed).points, (projected _ member).1,
      (D013.split_bundle_iff _ _).mpr rfl, fun _ h => (D013.split_bundle_iff _ _).mp h⟩⟩

theorem scope_all_bundle_points (c : Input) (selected : Option (List Nat)) (scope : c.Scope selected) :
    ∃ raw execution, c.confirmDay selected = some (raw, execution) ∧
      c.prepare selected =
        some ({ raw with execution := execution.points.map fixedCharge }, execution.points) ∧
      ∀ e ∈ execution.bundles, e.points ∈ execution.points ∧
        DeterminesAt e.evaluation.rules e.evaluation.group ∧
        ∀ p, (∃ r, Satisfies e.evaluation.rules e.evaluation.group r ∧ e.evaluation.project r = p) ↔
          p = e.points := by
  obtain ⟨raw, execution, output, prepared, projected⟩ := scope_bundle_points c selected scope
  exact ⟨raw, execution, output, prepared, fun e member =>
    ⟨(projected e member).1, (projected e member).2 e.prerequisite⟩⟩

inductive ResolvedBundle where
  | viral | autoantibody | coagulation | classTiter | plasmaPanel | marker | hepatitis
  deriving DecidableEq, Repr

def resolvedBundles : List ResolvedBundle := [.viral, .autoantibody, .coagulation, .classTiter, .plasmaPanel, .marker, .hepatitis]

theorem resolved_bundle_coverage :
    resolvedBundles.Nodup ∧ ∀ group : ResolvedBundle, group ∈ resolvedBundles := by
  refine ⟨by decide, ?_⟩
  intro group
  cases group <;> decide

inductive PendingBundle where
  deriving DecidableEq, Repr

inductive PendingBundleFact where
  deriving DecidableEq, Repr

/-- 工程3a-4tで残った群のうち、現行日次の範囲で追加前提を要する群。 -/
def pendingBundleFacts : List (PendingBundle × List PendingBundleFact) := []

theorem pending_bundle_coverage :
    (pendingBundleFacts.map Prod.fst).Nodup ∧
      pendingBundleFacts.all (fun (_, facts) => !facts.isEmpty && decide facts.Nodup) = true ∧
      (∀ group : PendingBundle, group ∈ pendingBundleFacts.map Prod.fst) ∧
      ∀ fact : PendingBundleFact, fact ∈ pendingBundleFacts.flatMap Prod.snd := by
  refine ⟨by decide, by decide, ?_, ?_⟩
  · intro group
    cases group
  · intro fact
    cases fact

def Input.Permits (c : Input) (selected : Option (List Nat)) (r : Breakdown) : Prop :=
  ∃ prep execution day, c.prepare selected = some (prep, execution) ∧
    prep.withCollectionContexts c.dayCollections c.d400Reading = some day ∧ day.Permits r

theorem bundle_coverage_of_scope (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) {row : Performance Item} (member : row ∈ c.rows)
    (required : Input.needsBundle row = true) :
    ∃ key, row ∈ assignedMembers c.bundleAssignment c.rows key := by
  apply bundle_coverage c _ member required
  obtain ⟨_, prep, execution, _, prepared, _, _⟩ := scope
  cases h : c.bundleCoverage with
  | true => rfl
  | false =>
    simp [Input.prepare, Input.confirmDay, h] at prepared

theorem missing_bundle_holds_day (c : Input) (selected : Option (List Nat))
    {row : Performance Item} (member : row ∈ c.rows)
    (required : Input.needsBundle row = true)
    (unassigned : c.bundleAssignment row = none) : c.prepare selected = none := by
  have unchecked : c.bundleCoverage = false := by
    cases h : c.bundleCoverage with
    | false => rfl
    | true =>
      have accepted := List.all_eq_true.mp h row member
      simp [required, unassigned] at accepted
  simp [Input.prepare, Input.confirmDay, unchecked]

theorem unique_bundle_of_scope (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) {row : Performance Item} (member : row ∈ c.rows)
    (required : Input.needsBundle row = true) :
    ∃ key, row ∈ assignedMembers c.bundleAssignment c.rows key ∧
      ∀ other, row ∈ assignedMembers c.bundleAssignment c.rows other → other = key := by
  obtain ⟨key, assigned⟩ := bundle_coverage_of_scope c selected scope member required
  exact ⟨key, assigned, fun _ other => bundle_assignment_disjoint c other assigned⟩

theorem unique_listed_bundle_of_scope (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) {row : Performance Item} (member : row ∈ c.rows)
    (required : Input.needsBundle row = true) :
    ∃ key, listedBundleRoute key.route ∧ row ∈ assignedMembers c.bundleAssignment c.rows key ∧
      ∀ other, row ∈ assignedMembers c.bundleAssignment c.rows other → other = key := by
  obtain ⟨key, assigned, unique⟩ := unique_bundle_of_scope c selected scope member required
  have found : c.bundleAssignment row = some key := by
    simpa [assignedMembers, member] using assigned
  exact ⟨key, bundle_assignment_listed c found, assigned, unique⟩

theorem scope_realizes_choices (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ groups free directed outside choices,
      c.groups = some groups ∧ resolveChoices groups selected = some free ∧
      c.directedChoices = some directed ∧ c.outsideChoices = some outside ∧
      c.resolveDayChoices selected = some choices ∧ choices = free ++ directed ++ outside ∧
      Satisfies (choices.map GroupChoice.rule) () (fun id => retained choices id = true) := by
  obtain ⟨_, prep, execution, _, prepared, _, _⟩ := scope
  have resolved : ∃ choices, c.resolveDayChoices selected = some choices := by
    cases h : c.resolveDayChoices selected with
    | none => simp [Input.prepare, Input.confirmDay, h] at prepared
    | some choices => exact ⟨choices, rfl⟩
  obtain ⟨choices, resolved⟩ := resolved
  cases hg : c.groups with
  | none => simp [Input.resolveDayChoices, hg] at resolved
  | some groups =>
    cases hd : c.directedChoices with
    | none => simp [Input.resolveDayChoices, hg, hd] at resolved
    | some directed =>
      cases hf : resolveChoices groups selected with
      | none => simp [Input.resolveDayChoices, hg, hd, hf] at resolved
      | some free =>
        cases ho : c.outsideChoices with
        | none => simp [Input.resolveDayChoices, hg, hd, ho] at resolved
        | some outside =>
          have h : agreeChoices (free ++ directed ++ outside) = some choices := by
            simpa [Input.resolveDayChoices, hg, hd, hf, ho] using resolved
          have sound := agree_choices_spec h
          exact ⟨groups, free, directed, outside, choices, rfl, hf, rfl, rfl,
            resolved, sound.1, sound.2⟩

theorem retained_of_unrelated (choices : List GroupChoice) (id : Nat)
    (unrelated : ∀ choice ∈ choices, id ∉ choice.group.members) :
    retained choices id = true := by
  simp only [retained, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    Bool.eq_false_iff, List.contains_iff_mem]
  exact fun g hg => Or.inl (fun present => unrelated g hg (List.contains_iff_mem.mp present))

open SpecimenGeneral8Connections in
theorem scope_general8 (c : Input) (selected : Option (List Nat)) (scope : c.Scope selected)
    {groups : List (ConfirmedGroup .fecalHemoglobin)}
    (generated : c.fecalGeneral8Groups = some groups)
    {group : ConfirmedGroup .fecalHemoglobin} (member : group ∈ groups) :
    ∃ choices, c.resolveDayChoices selected = some choices ∧
      group.Permits (fun id => retained choices id = true) := by
  obtain ⟨_, free, directed, outside, choices, _, _, hd, _, resolved, rfl, satisfies⟩ :=
    scope_realizes_choices c selected scope
  unfold Input.directedChoices at hd
  obtain ⟨registered, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨general8, checked, hd⟩ := Option.bind_eq_some_iff.mp hd
  simp only [Input.general8Choices, generated] at checked
  obtain ⟨choice, inside, result⟩ := some_of_mem_mapM checked member
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨_, _, hd⟩ := Option.bind_eq_some_iff.mp hd
  obtain rfl := Option.some.inj hd
  have verified := satisfies choice.rule (List.mem_map.mpr ⟨choice, by
    simp [List.mem_append, inside], rfl⟩)
  dsimp only [checkedGeneral8Choice] at result
  split at result
  · contradiction
  · obtain rfl := Option.some.inj result.symm
    obtain ⟨valid, realizes⟩ := verified
    obtain ⟨id, hid⟩ := List.length_eq_one_iff.mp valid.2.2.1
    let kept := (group.examinations.map Prod.fst).filter (fun id => c.selectionKeep id == some true)
    change kept = [id] at hid
    have selectedMember : id ∈ kept := by rw [hid]; exact List.mem_singleton.mpr rfl
    have present := valid.2.2.2 id selectedMember
    refine ⟨_, resolved, permits_selected_id valid.1 present _ (fun other h => ?_)⟩
    have realizesOther := realizes other h
    change (_ ↔ other ∈ kept) at realizesOther
    rwa [hid, List.mem_singleton] at realizesOther

theorem missing_outside_confirmation_holds_day (c : Input) (selected : Option (List Nat))
    {g : SpecimenSelectionInventory.Entry} {ids : List Nat}
    (required : (g, ids) ∈ c.requiredOutside)
    (missing : c.outsideSelection g.id = none) : c.prepare selected = none := by
  have unresolved : c.outsideChoices = none := by
    cases h : c.outsideChoices with
    | none => rfl
    | some choices =>
      obtain ⟨decisions, confirmed⟩ := outside_confirmed c h required
      simp [missing] at confirmed
  simp [Input.prepare, Input.confirmDay, Input.resolveDayChoices, unresolved]

theorem scope_applies_outside_choice (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected)
    {g : SpecimenSelectionInventory.Entry} {ids members kept : List Nat}
    (required : (g, ids) ∈ c.requiredOutside)
    {decisions : List (List Nat × List Nat)}
    (confirmed : c.outsideSelection g.id = some decisions)
    (active : (members, kept) ∈ decisions) :
    ∃ choices, c.resolveDayChoices selected = some choices ∧
      ∀ id ∈ members, retained choices id = true ↔ id ∈ kept := by
  obtain ⟨_, free, directed, outside, choices, _, _, _, checked, resolved, eq, satisfies⟩ :=
    scope_realizes_choices c selected scope
  have included := outside_choice_included c checked required confirmed active
  let choice : GroupChoice := ⟨⟨g.source, members, kept.length⟩, kept⟩
  have member : choice ∈ choices := by rw [eq]; simp [choice, included]
  exact ⟨choices, resolved, (satisfies choice.rule (List.mem_map.mpr ⟨choice, member, rfl⟩)).2⟩

theorem scope_satisfies_registered (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected)
    (enough : ¬ (c.registrationRows.map Performance.item).eraseDups.length < 2)
    {entry : SpecimenSelectionInventory.Entry}
    (registered : entry ∈ genericRegistrations)
    {groups : List SpecimenSelectionGeneration.Instance}
    (generated : c.generateRegistered entry = some groups)
    {group : SpecimenSelectionGeneration.Instance} (member : group ∈ groups) :
    ∃ choices, c.resolveDayChoices selected = some choices ∧
      group.Permits (retained choices) := by
  obtain ⟨_, free, directed, outside, choices, _, _, hd, _, resolved, eq, satisfies⟩ :=
    scope_realizes_choices c selected scope
  unfold Input.directedChoices at hd
  obtain ⟨registeredChoices, checked, rest⟩ := Option.bind_eq_some_iff.mp hd
  obtain ⟨choice, included, projected⟩ :=
    registered_choice_included c checked enough registered generated member
  obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨ketones, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨titers, _, rest⟩ := Option.bind_eq_some_iff.mp rest
  obtain ⟨glycemic, _, appended⟩ := Option.bind_eq_some_iff.mp rest
  have inDirected : choice ∈ directed := by
    rw [← Option.some.inj appended]
    simp [included]
  have inChoices : choice ∈ choices := by rw [eq]; simp [inDirected]
  exact ⟨choices, resolved, registered_choice_sound c entry.source group choice projected _
    (satisfies choice.rule (List.mem_map.mpr ⟨choice, inChoices, rfl⟩)).2⟩

theorem determines (c : Input) (selected : Option (List Nat)) (scope : c.Scope selected) :
    ∃ r, c.Permits selected r ∧ ∀ other, c.Permits selected other → other = r := by
  obtain ⟨_, prep, execution, day, hp, hd, h⟩ := scope
  obtain ⟨r, hr, unique⟩ := day_determines_from_collection_contexts prep day c.dayCollections hd
    h.site h.judgment h.emergency h.rapid
  refine ⟨r, ⟨prep, execution, day, hp, hd, hr⟩, ?_⟩
  rintro other ⟨prep', execution', day', hp', hd', ho⟩
  rw [hp] at hp'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hp')
  rw [hd] at hd'
  cases Option.some.inj hd'
  exact unique _ ho

/-- 採否を固定した日次内訳と、その包括成分の区分側の解をあわせて確定する。 -/
theorem determines_with_bundle_points (c : Input) (selected : Option (List Nat))
    (scope : c.Scope selected) :
    ∃ r raw execution, c.Permits selected r ∧ (∀ other, c.Permits selected other → other = r) ∧
      c.confirmDay selected = some (raw, execution) ∧
      c.prepare selected =
        some ({ raw with execution := execution.points.map fixedCharge }, execution.points) ∧
      ∀ e ∈ execution.bundles, e.points ∈ execution.points ∧
        DeterminesAt e.evaluation.rules e.evaluation.group ∧
        ∀ p, (∃ x, Satisfies e.evaluation.rules e.evaluation.group x ∧ e.evaluation.project x = p) ↔
          p = e.points := by
  obtain ⟨r, permitted, unique⟩ := determines c selected scope
  obtain ⟨raw, execution, confirmed⟩ := scope_all_bundle_points c selected scope
  exact ⟨r, raw, execution, permitted, unique, confirmed⟩

def Input.Allowed (c : Input) (r : Breakdown) : Prop :=
  ∃ selected, c.Scope selected ∧ c.Permits selected r

/-- 読みを固定した日について、自由選択による内訳は有限なリストに全て含まれる。 -/
theorem allowed_finite (c : Input) :
    ∃ results : List Breakdown, ∀ r, c.Allowed r → r ∈ results := by
  classical
  -- 群の生成に失敗した場合は、定義域に入る選択がない。
  let candidates : List (Option (List Nat)) := none ::
    (consistentSelections (c.groups.getD []) [] []).map some
  let result (choice : Option (List Nat)) : Option Breakdown :=
    if h : ∃ r, c.Scope choice ∧ c.Permits choice r then some (Classical.choose h) else none
  refine ⟨candidates.filterMap result, ?_⟩
  rintro r ⟨selected, scope, allowed⟩
  obtain ⟨supported, prep, execution, day, prepared, collected, confirmed⟩ := scope
  have resolved : ∃ choices, c.resolveDayChoices selected = some choices := by
    cases h : c.resolveDayChoices selected with
    | none =>
      simp [Input.prepare, Input.confirmDay, h] at prepared
    | some choices => exact ⟨choices, rfl⟩
  obtain ⟨choices, resolved⟩ := resolved
  cases hg : c.groups with
  | none => simp [Input.resolveDayChoices, hg] at resolved
  | some groups =>
    cases hf : resolveChoices groups selected with
    | none =>
      cases hd : c.directedChoices with
      | none => simp [Input.resolveDayChoices, hg, hd] at resolved
      | some directed =>
        simp [Input.resolveDayChoices, hg, hd, hf] at resolved
    | some free =>
      obtain ⟨candidate, member, same⟩ := resolveChoices_canonical groups selected hf
      have eq : c.resolveDayChoices candidate = c.resolveDayChoices selected := by
        cases hd : c.directedChoices <;> simp [Input.resolveDayChoices, hg, hd, hf, same]
      have prepareEq : c.prepare candidate = c.prepare selected := by
        simp only [Input.prepare, Input.confirmDay, eq]
      have scope' : c.Scope candidate :=
        ⟨supported, prep, execution, day, prepareEq.trans prepared, collected, confirmed⟩
      have allowed' : c.Permits candidate r := by
        simpa [Input.Permits, prepareEq] using allowed
      have existsResult : ∃ b, c.Scope candidate ∧ c.Permits candidate b :=
        ⟨r, scope', allowed'⟩
      have unique := (determines c candidate scope').choose_spec.2
      have eqResult : Classical.choose existsResult = r :=
        (unique _ (Classical.choose_spec existsResult).2).trans (unique _ allowed').symm
      exact List.mem_filterMap.mpr
        ⟨candidate, by simpa [candidates, hg] using member,
          by unfold result; rw [dite_eq_left existsResult, eqResult]⟩

/-- この日次経路で実装した読みの組合せ。基礎となる適格性と履歴は固定する。 -/
def Input.readingAlternatives (c : Input) : List Input := Id.run do
  let units := [none, some CotestReading.simultaneous, some .specimen, some .day]
  let counts := [none, some HepatitisCountReading.performed, some .retained]
  let collectionReadings := if SpecimenCollection.mixedD400 c.dayCollections then
      SpecimenCollection.d400Readings.map some ++ [none]
    else [c.d400Reading]
  let mut alternatives := []
  for cholesterol in units do
    for protein in units do
      for ketone in units do
        for hepatitis in counts do
          for d400 in collectionReadings do
            alternatives := { c with
              cholesterolReading := cholesterol
              proteinReading := protein
              ketoneReading := ketone
              hepatitisCountReading := hepatitis
              d400Reading := d400 } :: alternatives
  return alternatives

def Input.AllowedReadings (c : Input) (r : Breakdown) : Prop :=
  ∃ candidate ∈ c.readingAlternatives, candidate.Allowed r

theorem allowed_readings_finite (c : Input) :
    ∃ results : List Breakdown, ∀ r, c.AllowedReadings r → r ∈ results := by
  have cover (inputs : List Input) :
      ∃ results : List Breakdown, ∀ r, (∃ input ∈ inputs, input.Allowed r) →
        r ∈ results := by
    induction inputs with
    | nil => exact ⟨[], by simp⟩
    | cons input rest ih =>
      obtain ⟨head, hhead⟩ := allowed_finite input
      obtain ⟨tail, htail⟩ := ih
      refine ⟨head ++ tail, ?_⟩
      rintro r ⟨candidate, h, allowed⟩
      rcases List.mem_cons.mp h with rfl | member
      · exact List.mem_append.mpr (Or.inl (hhead r allowed))
      · exact List.mem_append.mpr (Or.inr (htail r ⟨candidate, member, allowed⟩))
  exact cover c.readingAlternatives

/-- 加算なしの範囲で使う計算射影。判断料・採取の未確定は伝播する。 -/
def Input.withoutAdditions (c : Input) (selected : Option (List Nat)) : Option Breakdown := do
  let (prep, execution) ← c.prepare selected
  if prep.additions.selection != .none then none else
    let judgment ← prep.judgment.points
    let assessments ← SpecimenCollection.assessDay c.dayCollections c.d400Reading
    let collection := assessments.filterMap fun a => (a.toCollection 0).map (·.scheduledPoints)
    let total := SpecimenOutpatientDay.assess ⟨prep.judgment.day.site, execution.sum, judgment, collection, 0, 0⟩
    return ⟨execution, collection, judgment, ⟨0, 0⟩, total⟩

private theorem collection_charges (day : Day) (rows : List SpecimenCollection.Assessment) :
    ChargeList (day.withCollectionAssessments rows).collection
      (rows.filterMap fun a => (a.toCollection 0).map (·.scheduledPoints)) := by
  induction rows with
  | nil => exact .nil
  | cons a rest ih =>
    cases h : a.toCollection 0 with
    | none => simpa [Day.withCollectionAssessments, h] using ih
    | some charge =>
      simpa [Day.withCollectionAssessments, h, fixedCharge] using
        (ChargeList.cons (charge := fixedCharge charge.scheduledPoints) rfl ih)

theorem without_additions_sound (c : Input) (selected : Option (List Nat))
    (r : Breakdown) (h : c.withoutAdditions selected = some r)
    (eligible : ∀ prep execution, c.prepare selected = some (prep, execution) →
      prep.judgment.Eligible) :
    c.Permits selected r := by
  unfold Input.withoutAdditions at h
  cases hp : c.prepare selected with
  | none => simp [hp] at h
  | some pair =>
    obtain ⟨prep, execution⟩ := pair
    by_cases ha : prep.additions.selection = .none
    · cases hj : prep.judgment.points with
      | none => simp [hp, ha, hj] at h
      | some judgment =>
        cases hc : SpecimenCollection.assessDay c.dayCollections c.d400Reading with
        | none => simp [hp, hc] at h
        | some assessments =>
          simp [hp, ha, hj, hc] at h
          subst r
          refine ⟨prep, execution, prep.withCollectionAssessments assessments, hp, ?_, ?_⟩
          · simp [Day.withCollectionContexts, hc]
          · refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · change ChargeList prep.execution execution
              rw [prepare_execution hp]
              exact fixed_charges execution
            · exact collection_charges prep assessments
            · exact (SpecimenJudgment.outpatient_day_iff _ (eligible _ _ hp) _).2 hj
            · simp [Day.withCollectionAssessments, SpecimenOutpatientDay.additionRules,
                satisfies_cons, satisfies_nil, SpecimenOutpatientDay.emergencyPrimary,
                SpecimenOutpatientDay.rapidPrimary, SpecimenOutpatientDay.emergencyOnce,
                SpecimenOutpatientDay.emergencyNightExclusion, SpecimenOutpatientDay.rapidBundle,
                SpecimenOutpatientDay.rapidDailyLimit, SpecimenOutpatientDay.rapidConsultationBundle, ha]
            · exact (SpecimenOutpatientDay.satisfies_iff ..).2 rfl
    · simp [hp, ha] at h

-- 複数区分の合成例はカーネルで簡約して検査する。
section
set_option maxRecDepth 4096
private def site : Site := ⟨1, 2, ⟨⟨2026, 9⟩, ⟨21, by decide⟩⟩⟩

example : Date.ofParts 2026 10 22 = some site.date := by decide

private def base : Input where
  judgment := ⟨⟨site, [], false, ⟨⟨site.monthScope, []⟩, by simp⟩, ⟨site.monthScope, []⟩⟩,
    true, .outpatient, none, none, none⟩
  additions := ⟨site, .none, [], [], some false, some [], false⟩
  rows := []
  collections := []
  collectionHistoryConfirmed := true
  eligible := fun _ => some true
  chemistryFacts := fun _ =>
    { performed := [], albuminByModifiedBCP := some true, creatinineByJaffe := some false }
  coverage := fun test => ⟨test, false, false, none, none⟩
  excludedJudgmentCandidate := some false
  emergency := fun _ => none
  rapid := fun _ => none

private def confirmOutside (c : Input) (id : String)
    (decision : List (List Nat × List Nat)) : Input :=
  { c with outsideSelection := fun clause =>
      if clause == id then some decision else c.outsideSelection clause }

private def confirmInactive (c : Input) (ids : List String) : Input :=
  ids.foldl (fun day id => confirmOutside day id []) c

private def urineDaySite : Site := site

private def urineDayBase : Input :=
  { base with
    judgment := { base.judgment with day := ⟨urineDaySite, [], false,
      ⟨⟨urineDaySite.monthScope, []⟩, by simp⟩, ⟨urineDaySite.monthScope, []⟩⟩ }
    additions := { base.additions with site := urineDaySite } }

private def urineProtein : Performance UrineFecalTests.UrineSpecial :=
  { id := 1, site := urineDaySite, item := .protein, specimen := some 1 }

private theorem urineProteinEligible : D001.Eligible { performance := urineProtein } := by
  simp [D001.Eligible, Satisfies, D001.conditions, D001.screeningRule, D001.porphyriaRule,
    D001.renalRule, D001.trypsinogenRule, D001.pancreaticRule, D001.myoinositolRule,
    D001.pgeRule, D001.colitisRule, D001.oxalateRule, D001.lfabpRule, D001.ngalRule,
    D001.lfabpNgalRule, D001.stripRatioRule, D001.trypsinogenParagraph, D001.pgeParagraph,
    D001.ngalParagraph, D001.ReferenceResolved, D001.RenalItem, urineProtein]
  repeat' first | apply And.intro | exact True.intro | rfl | (intro h; contradiction)

private def stool : Performance UrineFecalTests.Fecal :=
  { id := 2, site := urineDaySite, item := .lipids, specimen := some 2 }

private theorem stoolEligible : D003.Eligible
    { performance := stool, d017BacteriaOrProtozoa := some false } := by
  simp [D003.Eligible, Satisfies, D003.conditions, D003.d017Rule, D003.qualitativeRule,
    D003.quantitativeRule, D003.purposeRule, D003.diagnosisRule, D003.monitoringRule,
    D003.colonoscopyRule, D003.urinaryPgeSelectionRule, D003.HemoglobinItem, stool]
  repeat' first | apply And.intro | exact True.intro | rfl | (intro h; contradiction)

private def urineAndStool : Input :=
  { (confirmInactive urineDayBase ["notice/D003/paragraph/4/u"]) with
    rows := [{ urineProtein with item := .specialUrine .protein }, { stool with item := .fecal .lipids }]
    specialUrineFacts := fun p => if h : urineProtein = p then
      some ⟨{ performance := urineProtein }, h, urineProteinEligible⟩ else none
    fecalFacts := fun p => if h : stool = p then
      some ⟨{ performance := stool, d017BacteriaOrProtozoa := some false }, h, stoolEligible⟩ else none }

example : (urineAndStool.withoutAdditions none).map (fun r => (r.execution, r.judgment)) =
    some ([7, 25], 34) := by decide

example : ({ urineAndStool with specialUrineFacts := fun _ => none }.withoutAdditions none) =
    none := by decide

private def fecalHemoglobinDay (secondSpecimen : Option Nat) (principal : Nat) : Input :=
  { (confirmInactive urineDayBase ["notice/D003/paragraph/4/u"]) with
    rows := [
      { id := 91, site, item := .fecal .hemoglobinQualitative, specimen := some 1 },
      { id := 92, site, item := .fecal .hemoglobin, specimen := secondSpecimen }]
    general8Cotest := fun _ => some (some 1)
    selectionKeep := fun id => some (id == principal)
    fecalFacts := fun p =>
      if h : p.item = .hemoglobinQualitative then
        some ⟨{ performance := p, d017BacteriaOrProtozoa := some false, hemoglobinMethod := some .immunochromatography }, rfl, by
          simp [D003.Eligible, Satisfies, D003.conditions, D003.d017Rule, D003.qualitativeRule,
            D003.quantitativeRule, D003.purposeRule, D003.diagnosisRule, D003.monitoringRule,
            D003.colonoscopyRule, D003.urinaryPgeSelectionRule, D003.HemoglobinItem, h]
          repeat' first | apply And.intro | exact h | exact True.intro | rfl | intro premise
          all_goals simp_all⟩
      else if h : p.item = .hemoglobin then
        some ⟨{ performance := p, d017BacteriaOrProtozoa := some false, hemoglobinMethod := some .quantitativeGoldColloid }, rfl, by
          simp [D003.Eligible, Satisfies, D003.conditions, D003.d017Rule, D003.qualitativeRule,
            D003.quantitativeRule, D003.purposeRule, D003.diagnosisRule, D003.monitoringRule,
            D003.colonoscopyRule, D003.urinaryPgeSelectionRule, D003.HemoglobinItem, h]
          repeat' first | apply And.intro | exact h | exact True.intro | rfl | intro premise
          all_goals simp_all⟩
      else none }

example : ((fecalHemoglobinDay (some 1) 91).withoutAdditions none).map
    (fun r => (r.execution, r.judgment)) = some ([37], 34) := by decide

example : ((fecalHemoglobinDay (some 1) 92).withoutAdditions none).map
    (fun r => (r.execution, r.judgment)) = some ([41], 34) := by decide

example : ((fecalHemoglobinDay (some 2) 91).withoutAdditions none).map
    (fun r => (r.execution, r.judgment)) = some ([37, 41], 34) := by decide

example : ({ fecalHemoglobinDay (some 1) 91 with
    general8Cotest := fun _ => some none }.withoutAdditions none).map (fun r : Breakdown => r.execution) =
    some [37, 41] := by decide

example : ({ fecalHemoglobinDay (some 1) 91 with
    general8Cotest := fun _ => none }.withoutAdditions none).isNone = true ∧
    ({ fecalHemoglobinDay (some 1) 91 with
      selectionKeep := fun _ => some true }.withoutAdditions none).isNone = true ∧
    ((fecalHemoglobinDay none 91).withoutAdditions none).isNone = true := by decide

-- 同じ実施を共有する群は採否だけを照合する。実施料の成分は一つ。
example : let source := D008.hcgChoiceRule.source
    let general := Sanri.SpecimenNoticeGeneral8.qualitativeQuantitativeRule.source
    let individual : GroupChoice := ⟨⟨source, [1, 2, 3], 1⟩, [1]⟩
    let cotest : GroupChoice := ⟨⟨general, [1, 2], 1⟩, [1]⟩
    (agreeChoices [individual, cotest]).isSome = true ∧
      ([1, 2, 3].filter (retained [individual, cotest])) = [1] ∧
      (agreeChoices [individual, { cotest with selected := [2] }]).isNone = true := by decide

private def microscopyRow : Performance UrineSediment.Method :=
  { id := 3, site := urineDaySite, item := .microscopy, specimen := some 3 }

private def microscopyContext : UrineSediment.Context :=
  { sedimentContext microscopyRow with
    indication := some .medicallyNecessaryOnExamination
    location := some .directInHouse
    d017 := some .noCombinedPerformance
    otherSedimentPerformed := some false
    stained := some true }

private def punctureRow : Performance D004.Item :=
  { id := 4, site := urineDaySite, item := .huhner, specimen := some 4 }

private def microscopyAndPuncture : Input :=
  { urineAndStool with
    rows := urineAndStool.rows ++
      [{ microscopyRow with item := .sediment .microscopy },
       { punctureRow with item := .punctureFluid .huhner }]
    sedimentFacts := fun p paired =>
      if hp : microscopyRow = p then
        if hb : paired = false then
          some ⟨microscopyContext, hp, rfl, congrArg some hb.symm, by
            subst p
            exact ⟨rfl, trivial, .inl rfl, .inl rfl, .inl rfl, rfl⟩⟩
        else none
      else none
    punctureFluidFacts := fun p =>
      if h : p.item = .huhner then
        some (⟨{ item := .huhner }, h.symm, D004.huhner_eligible⟩, .urineFecal)
      else none }

example : (microscopyAndPuncture.withoutAdditions none).map Breakdown.execution =
    some [7, 36, 25, 20] := by decide

private def flowRow : Performance UrineSediment.Method :=
  { id := 5, site := urineDaySite, item := .flow, specimen := some 3, simultaneous := some 2 }

private def flowMeasurements : List (Performance UrineSediment.FlowComponent) :=
  [UrineSediment.FlowComponent.redCells, .whiteCells, .epithelialCells, .casts, .bacteria].map
    (fun component => { flowRow with item := component })

private def flowContext (paired : Bool) : UrineSediment.Context :=
  { sedimentContext flowRow with
    indication := some .medicallyNecessaryOnExamination
    location := some .directInHouse
    d017 := some .noCombinedPerformance
    otherSedimentPerformed := some paired
    chosenSedimentMethod := some .flow
    flowMeasurements }

private theorem flowInScope (paired : Bool) : UrineSediment.InScope .flow (flowContext paired) := by
  refine ⟨rfl, trivial, .inl rfl, ?_, .inl rfl, ?_⟩
  · cases paired
    · exact .inl rfl
    · exact .inr ⟨rfl, rfl⟩
  · intro component
    refine ⟨{ flowRow with item := component }, ?_, rfl, rfl⟩
    cases component <;> simp [flowContext, flowMeasurements]

private def pairedSediment : Input :=
  { microscopyAndPuncture with
    rows := microscopyAndPuncture.rows ++ [{ flowRow with item := .sediment .flow }]
    sedimentFacts := fun p paired =>
      if hp : flowRow = p then
        some ⟨flowContext paired, hp, rfl, rfl, hp ▸ flowInScope paired⟩
      else microscopyAndPuncture.sedimentFacts p paired }

private def flowDay : Input :=
  { (confirmOutside
    (confirmInactive pairedSediment ["primary/D017/note/unnumbered/1"])
    "notice/D002/paragraph/5" [([3, 5], [5])]) with sedimentPaired := some true }

example :
    pairedSediment.groups = none ∧
      flowDay.groups.map (List.map ChoiceGroup.members) = some [[3, 5]] ∧
      (flowDay.prepare none).isNone ∧
      (flowDay.withoutAdditions (some [5])).map Breakdown.execution = some [7, 24, 25, 20] := by decide

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site := urineDaySite, item := .specialUrine .transferrin, simultaneous := some 1 },
       { id := 2, site := urineDaySite, item := .specialUrine .albuminQuantitative, simultaneous := some 1 }]
    let c := { urineDayBase with rows }
    c.groups.map (List.map ChoiceGroup.members) = some [[1, 2]] ∧
      ({ c with rows := rows.map fun r => { r with simultaneous := none } } : Input).groups.isNone := by decide

private def sensitivityRow : Performance D004Tumor.Item :=
  { id := 6, site := urineDaySite, item := .sensitivity, specimen := some 5 }

private def sensitivityContext : D004Tumor.Classified :=
  { test := { performance := sensitivityRow
              cancer := .breast
              purpose := .solidCancerDrugSelection
              method := some .hdra
              surgicalTissue := some true
              cytotoxicDrug := some true
              priorClaims := some { coverage := ⟨1, none, Period.through urineDaySite.date⟩
                                    entries := [], distinctIds := by simp } }
    branch := none }

private theorem sensitivityEligible : D004Tumor.Eligible sensitivityContext := by
  simp [D004Tumor.Eligible, D004Tumor.eligibilityRules, satisfies_cons, satisfies_nil,
    D004Tumor.geneRule, D004Tumor.hematologicRule, D004Tumor.egfrRule, D004Tumor.alkRule,
    D004Tumor.her2Rule, D004Tumor.brcaRule, D004Tumor.sensitivityRule, D004Tumor.cytotoxicRule,
    D004Tumor.lynchMsiRule, D004Tumor.drugAidRule, D004Tumor.otherSimpleRule,
    D004Tumor.complexRule, D004Tumor.branchRule]
  repeat' first | apply And.intro | exact True.intro | rfl | (intro h; contradiction)
  all_goals intro h
  · rcases h.1 with a | a | a <;> contradiction
  · exact ⟨by decide, rfl, ⟨.hdra, by simp, rfl⟩, rfl, rfl⟩
  · rfl
  · intro impossible
    cases impossible

private def sensitivityDay : Input :=
  let checked := confirmInactive urineAndStool
    ["notice/D004-2/paragraph/7", "notice/D004-2/paragraph/8", "notice/D004-2/paragraph/9",
     "notice/D004-2/paragraph/10", "notice/D004-2/paragraph/11",
     "notice/D006-22/paragraph/3", "notice/D006-24/paragraph/2"]
  { checked with
    rows := urineAndStool.rows ++ [{ sensitivityRow with item := .tumorTissue .sensitivity }]
    tumorSensitivityFacts := fun p =>
      if h : sensitivityRow = p then some (⟨sensitivityContext, h, sensitivityEligible⟩, .biochemicalII)
      else none }

example : (sensitivityDay.withoutAdditions none).map Breakdown.execution =
    some [7, 25, 2500] := by decide

private def chemistryRows (items : List BloodChemistry.Item) : List (Performance Item) :=
  items.zipIdx.map fun (i, j) =>
    { id := j + 10, site, item := .chemistry i, draw := some 1, simultaneous := some 1 }

private def electrolyteDay (items : List BloodChemistry.Item) : Input :=
  { base with
    rows := chemistryRows items
    electrolyteMeasurement := fun _ => some .independent }

example :
    ((electrolyteDay [.sodium]).prepare none).map Prod.snd = some [11] := by decide

example :
    ((electrolyteDay [.chloride]).prepare none).map Prod.snd = some [11] := by decide

example :
    ((electrolyteDay [.sodium, .chloride]).prepare none).map Prod.snd = some [11] := by decide

example :
    ((electrolyteDay [.sodium, .chloride, .potassium, .bun, .uricAcid]).prepare none).map
      Prod.snd = some [44] := by decide

example :
    ((electrolyteDay [.sodium, .chloride, .potassium, .bun, .uricAcid, .glucose]).prepare none).map
      Prod.snd = some [93] := by decide

private def gasComponentDay : Input :=
  { electrolyteDay [.sodium, .chloride, .potassium] with
    electrolyteMeasurement := fun id =>
      if id == 12 then some .independent else some .bloodGasComponent
    additions := { base.additions with selection := .rapid }
    rapid := fun id => some ⟨id, true, true, true, true, true⟩ }

example :
    (gasComponentDay.prepare none).map (fun (day, points) =>
      (points, day.judgment.points, day.additions.rapidCandidates [])) =
        some ([11], some 144, [12]) := by decide

example :
    ({ gasComponentDay with electrolyteMeasurement := fun _ => none }.prepare none).isNone =
      true := by decide

example :
    let c := { gasComponentDay with electrolyteMeasurement := fun _ => some .bloodGasComponent }
    (c.prepare none).map (fun (day, points) =>
      (points, day.judgment.points, day.additions.rapidCandidates [])) =
        some ([], some 0, []) := by decide

private def sodiumChlorideRapidDay : Input :=
  { electrolyteDay [.sodium, .chloride] with
    additions := { base.additions with selection := .rapid }
    rapid := fun _ => some ⟨1, true, true, true, true, true⟩ }

example :
    (sodiumChlorideRapidDay.prepare none).map (fun (day, points) =>
      (points, day.judgment.points, day.additions.rapidCandidates [])) =
        some ([11], some 144, [1]) := by decide

example :
    let c := { sodiumChlorideRapidDay with rows := chemistryRows [.chloride] }
    (c.prepare none).map (fun (day, _) => day.additions.rapidCandidates []) = some [1] := by decide

private def morphologyRow (id : Nat) (item : BloodMorphology.Item) : Performance Item :=
  { id, site, specimen := some 2, draw := some 1, item := .morphology {
      item
      counts := some [.redCells, .whiteCells, .hemoglobin, .hematocrit, .platelets]
      cellClasses := some [.lymphocyte, .monocyte, .neutrophil, .eosinophil, .basophil] } }

private def newlyListedRapidDay (items : List BloodChemistry.Item) : Input :=
  let context : BloodMorphology.Context :=
    { item := .esr, esrInHouse := some true, esrContracted := some false }
  let esr : Performance Item :=
    { id := 1, site, specimen := some 2, draw := some 1, item := .morphology context }
  { base with
    rows := esr :: chemistryRows items
    additions := { base.additions with selection := .rapid }
    rapid := fun id => some ⟨id, true, true, true, true, true⟩ }

private def newlyListedChemistry : List BloodChemistry.Item :=
  [.totalBilirubin, .alp, .cholinesterase, .triglycerides, .ld, .ck]

example :
    let c := newlyListedRapidDay newlyListedChemistry
    c.rows.all (fun row => c.rapidListed row.id == some true &&
      (c.rapidDesignation row.id).isNone) = true ∧
    (c.prepare none).map (fun (day, points) =>
      (points, day.judgment.day.tests.map (fun t => SpecimenJudgment.categoryFor t.test),
        day.additions.rapidCandidates [])) =
      some ([93, 9], some .hematological :: List.replicate 6 (some .biochemicalI),
        [1, 10, 11, 12, 13, 14, 15]) := by decide

example :
    let snapshot := fun n =>
      ((newlyListedRapidDay (newlyListedChemistry.take n)).prepare none).map
        (fun (day, points) =>
          (points, 10 * min 5 (day.additions.rapidCandidates []).length))
    snapshot 3 = some ([33, 9], 40) ∧
    snapshot 4 = some ([44, 9], 50) ∧
    snapshot 5 = some ([93, 9], 50) := by decide

example :
    let c := newlyListedRapidDay newlyListedChemistry
    (({ c with rows := c.rows.map fun (row : Performance Item) =>
      if row.id == 1 then
        { row with item := .morphology { item := .esr, esrInHouse := some true } }
      else row }).prepare none).isNone = true ∧
    (({ c with rows := c.rows.map fun (row : Performance Item) => { row with draw := none } }).prepare none).isNone = true := by
  decide

example :
    let c := newlyListedRapidDay
      [.totalBilirubin, .alp, .cholinesterase, .hdlCholesterol, .totalCholesterol, .ldlCholesterol]
    let c := { c with additions := { c.additions with selection := .none } }
    let confirmed := { c with cholesterolReading := some .simultaneous }
    (confirmed.prepare (some [13, 15])).isSome = true ∧
      (confirmed.prepare none).isNone = true ∧
      (c.prepare (some [13, 15])).isNone = true := by decide

private def newlyListedMissingHistory : Input :=
  let c := newlyListedRapidDay newlyListedChemistry
  { c with additions := { c.additions with priorRapidItems := none } }

example : ¬ newlyListedMissingHistory.Scope none := by
  rintro ⟨_, prep, execution, day, prepared, collected, confirmed⟩
  have history : (newlyListedMissingHistory.prepare none).map (fun (d, _) =>
      (d.additions.selection, d.additions.priorRapidItems)) = some (.rapid, none) := by decide
  rw [prepared] at history
  have facts : prep.additions.selection = .rapid ∧ prep.additions.priorRapidItems = none := by
    simpa using history
  obtain ⟨prior, priorConfirmed, _, _, _⟩ := confirmed.rapid facts.1
  rw [facts.2] at priorConfirmed
  contradiction

private def raw429 : Input :=
  { base with rows := morphologyRow 1 .completeBloodCount ::
      chemistryRows [.bun, .creatinine, .ast, .alt, .totalProtein, .albumin, .gammaGT, .uricAcid]
              collections := [{ item := .venousBlood, ageYears := 40 }] }

private def rawDifferential (principal : Nat := 1) : Input :=
  let urine : D000.Context :=
    ⟨⟨3, site, (), none, none, none, none⟩, some site.institution, some .strip, [.ph], some .direct⟩
  { (confirmOutside base "notice/D005/paragraph/3" [([1, 2], [principal])]) with
    rows := [morphologyRow 1 .eosinophilCount, morphologyRow 2 .automatedDifferential,
    { id := 3, site, item := .urine urine }] ++ chemistryRows [.bun, .uricAcid, .glucose, .ast, .alt] }

private def total (c : Input) (selected : Option (List Nat)) : Option Nat :=
  (c.withoutAdditions selected).map (·.total.specimenWithCollection)

example : total raw429 none = some 429 := by decide
example : total (rawDifferential 1) (some [1]) = some 405 := by decide
example : total (rawDifferential 2) (some [2]) = some 403 := by decide
example : total (rawDifferential 1) none = none := by decide

example : total { raw429 with rows := raw429.rows.map fun p => { p with draw := none } } none =
    none := by decide

example : total { raw429 with judgment := { raw429.judgment with day :=
    { raw429.judgment.day with performances := ⟨{ site.monthScope with patient := 4 }, []⟩ } } }
    none = none := by decide

/-- 二つの選択群と採血包括、D026、D400を同じ原実施日から評価する。 -/
private def twoGroups : Input :=
  let rows : List (Performance Item) :=
    [{ id := 20, site, item := .chemistry .calcium, draw := some 1, simultaneous := some 1 },
     { id := 21, site, item := .chemistry .ionizedCalcium, draw := some 1, simultaneous := some 1 }]
  { (rawDifferential 1) with
    rows := rawDifferential.rows ++ rows
    collections := raw429.collections }

example : (twoGroups.groups.map List.length, total twoGroups (some [1, 20])) =
    (some 2, some 445) := by decide

private def multiDivision : Input :=
  let coagulation := [D006.Item.antithrombinActivity, .pic, .dDimer, .tat, .prothrombinFragment]
  let hepatitis := [D013.Item.hbeAntigen, .hbeAntibody, .hcvAntibody]
  { twoGroups with rows := twoGroups.rows ++
      (coagulation.zipIdx.map fun (i, j) =>
        { id := j + 30, site, item := .coagulation i, draw := some 1, simultaneous := some 2 }) ++
      (hepatitis.zipIdx.map fun (i, j) =>
        { id := j + 40, site, item := .hepatitis i, draw := some 1 }) }

example :
    (multiDivision.groups.map List.length,
      (multiDivision.withoutAdditions (some [1, 20, 33])).map Breakdown.judgment,
      total multiDivision (some [1, 20, 33])) =
    (some 3, some 413, some 1479) := by decide

private def mixedRawDay : Input :=
  { (confirmOutside (confirmInactive urineAndStool ["notice/D008/paragraph/4"])
      "notice/D008/paragraph/16" [([70, 71], [70])]) with
    rows := urineAndStool.rows ++
      (multiDivision.rows.filter (fun p => p.id != 1 && p.id != 2)).map
        (fun p => { p with site := urineDaySite }) ++
      [{ id := 70, site := urineDaySite, item := .alpPag, draw := some 1 },
       { id := 71, site := urineDaySite, item := .endocrine .bap, draw := some 1 }]
    alpPaired := some true
    collections := raw429.collections }

example :
    (mixedRawDay.withoutAdditions (some [20, 33, 70])).map
      (fun r => (r.execution, r.judgment, r.collection, r.total.specimenWithCollection)) =
    some ([93, 26, 7, 25, 600, 290, 180], 447, [40], 1708) := by decide

private def leukemiaExample : Individual := by
  let c : D006Leukemia.D006_3.Context :=
    ⟨.minor, some .treatmentMonitoring, some .philadelphiaPositiveAll, some true⟩
  exact Individual.d006_3 c { id := 80, site := urineDaySite, item := .minor, draw := some 1 } .hematological
    (by simp [c, D006Leukemia.D006_3.Eligible, D006Leukemia.D006_3.majorInternationalRule,
      D006Leukemia.D006_3.majorQuantitativeRule, D006Leukemia.D006_3.minorRule]) rfl

private def cultureExample : Individual := by
  let p : Performance D018.Item :=
    { id := 82, site := urineDaySite, item := .bloodOrPuncture, specimen := some 82 }
  let c : D018.Context :=
    { performance := p, material := .cerebrospinal, method := .plannedIdentification
      targetExcludesMycobacteria := some true, generalCulture := true, anaerobicCulture := true
      fungalCulture := false, searchSelection := some ⟨[(p, .cerebrospinal)], none⟩ }
  refine Individual.d018 c ?_
  change Satisfies D018.eligibilityRules c ()
  simp only [D018.eligibilityRules, satisfies_cons, satisfies_nil]
  refine ⟨⟨rfl, Or.inl ⟨rfl, by decide⟩, ⟨rfl, fun h => by contradiction⟩, ?_⟩, fun _ => rfl,
    ⟨fun impossible => by contradiction, fun impossible => by contradiction⟩, trivial⟩
  exact ⟨⟨[(p, .cerebrospinal)], none⟩, rfl, by simp [c], Or.inl rfl⟩

private def sevenCategoryDay : Input :=
  let individuals := [leukemiaExample, cultureExample]
  { (confirmInactive mixedRawDay
      ["notice/D012/paragraph/12", "notice/D012/paragraph/30", "notice/D012/paragraph/32",
       "notice/D018/paragraph/1/e", "notice/D018/paragraph/1/u",
       "notice/ch2-part3-section4/general/3"]) with
    rows := mixedRawDay.rows ++
      [{ id := 81, site := urineDaySite, item := .endocrine .fsh, draw := some 1 }] ++ individuals.map (fun i =>
      { i.performance with item := .individual i.performance.item })
    individualFacts := fun id => individuals.find? (fun i => i.performance.id == id)
    individualStandalone := fun _ => some true
    collectionFactsConfirmed := fun id => if id == 83 then some true else none
    collectionRows := [({ id := 83, site := urineDaySite, specimen := some 82,
                          item := { item := .lumbarPuncture } }, 82)] }

example :
    (sevenCategoryDay.prepare (some [20, 33, 70])).map (fun (day, _) =>
      SpecimenJudgment.allCategories.filter day.judgment.day.hasTest) =
    some SpecimenJudgment.allCategories := by decide

example :
    (sevenCategoryDay.withoutAdditions (some [20, 33, 70])).map
      (fun r => (r.execution, r.judgment, r.collection, r.total.specimenWithCollection)) =
    some ([93, 26, 7, 25, 600, 290, 105, 180, 2520, 377], 841, [40, 312], 5416) := by decide

private theorem seven_category_scope : sevenCategoryDay.Scope (some [20, 33, 70]) := by
  refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
  · exact fun _ membership => List.all_eq_true.mp (by decide :
      sevenCategoryDay.rows.all (fun p => p.item.supported) = true) _ membership
  · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold SpecimenJudgment.DailyJudgment.Known
      decide
    · intro f h
      cases h
    · intro e h
      cases h
    · intro e h
      cases h
    · intro h
      cases h
    · intro h
      cases h

theorem seven_category_day_determines :
    ∃ r, sevenCategoryDay.Permits (some [20, 33, 70]) r ∧
      ∀ other, sevenCategoryDay.Permits (some [20, 33, 70]) other → other = r :=
  determines sevenCategoryDay (some [20, 33, 70]) seven_category_scope

private def generatedGroupsDay : Input :=
  let newRows : List (Performance Item) :=
    [{ id := 90, site := urineDaySite, item := .chemistry .hdlCholesterol, draw := some 2,
       simultaneous := some 3 },
     { id := 91, site := urineDaySite, item := .chemistry .totalCholesterol, draw := some 2,
       simultaneous := some 3 },
     { id := 92, site := urineDaySite, item := .chemistry .ldlCholesterol, draw := some 2,
       simultaneous := some 4 },
     { id := 93, site := urineDaySite, item := .hepatitis .hbcAntibody, draw := some 3,
       simultaneous := some 5 },
     { id := 94, site := urineDaySite, item := .hepatitis .hbcIgM, draw := some 3,
       simultaneous := some 5 },
     { id := 95, site := urineDaySite, item := .hepatitis .hbeAntigen, draw := some 3 },
     { id := 96, site := urineDaySite, item := .ketone .ketoneBodies },
     { id := 97, site := urineDaySite, item := .ketone .ketoneFractions }]
  { sevenCategoryDay with
    rows := sevenCategoryDay.rows ++ newRows
    cholesterolReading := some .day
    ketoneReading := some .day
    hepatitisCountReading := some .retained
    hepatitisReactivation := fun id => if id == 93 then some false else none }

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .rhFactor 1, specimen := some 1 },
       { id := 2, site, item := .rhFactor 2, specimen := some 1 },
       { id := 3, site, item := .rhFactor 1, specimen := some 2 }]
    (({ base with rows := rows }).withoutAdditions none).map Breakdown.execution =
      some [163, 163] := by decide

example :
    let row : Performance Item := { id := 1, site, item := .rhFactor 1 }
    (({ base with rows := [row] }).prepare none).isNone := by decide

example : total generatedGroupsDay (some [20, 33, 70, 90, 91, 93]) = some 5737 := by decide
example : total generatedGroupsDay (some [20, 33, 70, 91, 92, 94]) = some 5754 := by decide
-- D013の最初の包括境界。三実施から同時選択で一つを除いた二件を比較する。
example :
    let rows := generatedGroupsDay.rows.filter (fun row => [93, 94, 95].contains row.id)
    let c := { generatedGroupsDay with rows := rows }
    let choices : List GroupChoice := [⟨⟨D013.bundleNote.source, [93, 94], 1⟩, [93]⟩]
    c.extraBundlePoints choices = some [228] ∧
      ({ c with hepatitisCountReading := some .performed }).extraBundlePoints choices = some [290] :=
  by decide

example (g : D013.DrawGroup) (h : g.count = 2) (sum : g.standardSum = 228) :
    Satisfies D013.bundleRules g 228 ∧
      ¬ Satisfies D013.bundleRules g (SpecimenTests.groupedBase .hepatitis 3 g.standardSum) := by
  simp [D013.bundle_iff, h, sum, SpecimenTests.groupedBase]

example (g : D013.DrawGroup) (n : Nat) (h : n < 3) (k : g.count < 3) :
    SpecimenTests.groupedBase .hepatitis n g.standardSum =
      SpecimenTests.groupedBase .hepatitis g.count g.standardSum := by
  have hn4 : n ≠ 4 := by omega
  have hn3 : n ≠ 3 := by omega
  have hg4 : g.count ≠ 4 := by omega
  have hg3 : g.count ≠ 3 := by omega
  simp [SpecimenTests.groupedBase, show ¬ 5 ≤ n by omega, show ¬ 5 ≤ g.count by omega,
    hn4, hn3, hg4, hg3]

example :
    total { generatedGroupsDay with cholesterolReading := some .simultaneous }
      (some [20, 33, 70, 93]) = some 5755 := by decide
example :
    total { generatedGroupsDay with hepatitisCountReading := some .performed }
      (some [20, 33, 70, 90, 91, 93]) = some 5799 := by decide
example :
    total { generatedGroupsDay with cholesterolReading := none }
      (some [20, 33, 70, 90, 91, 93]) = none := by decide
example :
    total { generatedGroupsDay with hepatitisCountReading := none }
      (some [20, 33, 70, 90, 91, 93]) = none := by decide

example : (sevenCategoryDay.withoutAdditions none).isNone := by decide

example : ({ sevenCategoryDay with individualStandalone := fun _ => none }.withoutAdditions
    (some [20, 33, 70])).isNone := by decide

example :
    let rows := sevenCategoryDay.collectionRows.map (fun pair => (pair.1, 999))
    ({ sevenCategoryDay with collectionRows := rows }.withoutAdditions (some [20, 33, 70])).isNone :=
  by decide

example :
    let panel : D006Targeted.LungPanel.Context :=
      { performance := { id := 1, site, item := () } }
    let counterpart : Performance D006Targeted.LungPanel.Counterpart :=
      { id := 2, site, item := .tissue .drugAid .egfr .realTimePCR }
    let day := { base with
      rows := [{ panel.performance with item := .individual lungPanelTest },
        { counterpart with item := .tumorTissue .drugAid }]
      lungPanelTogether := [(panel, [counterpart])] }
    (day.groups.map (List.map ChoiceGroup.members),
      (day.prepare none).isNone) = (some [[1, 2]], true) := by decide

private def coreAntigenExample : Individual := by
  let p : Performance D013.Item :=
    { id := 98, site := urineDaySite, item := .hbcrAntigen, simultaneous := some 6 }
  let history : ClaimHistory D013.Item :=
    ⟨⟨{ p.site.monthScope with institution := none }, []⟩, by simp⟩
  let c : D013.Context :=
    { performance := p, specimen := some .serum, priorClaims := some history
      diagnosisOrResponsePurpose := some true, simultaneousHbvDna := some true
      mainWhenHbvDnaMeasured := some true }
  refine Individual.d013 c ?_
  simp [D013.Eligible, D013.eligibilityRules, satisfies_cons, satisfies_nil,
    D013.antigenMethod, D013.antibodyMethod, D013.reactivationScreen, D013.coreMethod,
    D013.hbCoreChoice, D013.haChoice, D013.serotype, D013.coreRelatedAntigen,
    D013.genotype, D013.Context.item, D013.SingleChoice, c, p]
  refine ⟨by decide, history, rfl, by decide⟩

private def coreDnaExample : Individual := by
  let p : Performance Unit :=
    { id := 99, site := urineDaySite, item := (), simultaneous := some 6 }
  let c : D023.OutpatientInput :=
    ⟨.hbv { performance := p, method := .pcr, considersReactivation := some false },
      true, .outpatient, none, none, none⟩
  refine Individual.d023 c { p with item := c.test } rfl ?_ ?_
  · simp [D023.OutpatientEligible, D023.OutpatientTest.Eligible, D023.OutpatientTest.tier,
      D023.OutpatientTest.rapidTarget, c]
    exact ⟨by simp, Or.inl rfl⟩
  · intro anchor h
    exact Option.some.inj h.symm

private def registeredGroupsDay (principal : Nat) : Input :=
  let added := [coreAntigenExample, coreDnaExample]
  let previous := confirmInactive generatedGroupsDay
    ["notice/D023/paragraph/2/a", "notice/D023/paragraph/5/a",
     "notice/D023/paragraph/16/u", "notice/D023/paragraph/39/i", "notice/D023-2/paragraph/1/i"]
  { previous with
    rows := previous.rows ++ added.map (fun i => { i.performance with item := .individual i.performance.item })
    individualFacts := fun id => (added.find? (·.performance.id == id)).orElse (fun _ =>
      previous.individualFacts id)
    selectionKeep := fun id => some (id == principal) }

example :
    (registeredGroupsDay 98).registeredChoices.map (List.map (·.selected)) = some [[98]] :=
  by decide

example :
    total (registeredGroupsDay 98) (some [20, 33, 70, 90, 91, 93]) = some 5983 := by decide

example :
    total (registeredGroupsDay 99) (some [20, 33, 70, 90, 91, 93]) = some 5993 := by decide

example :
    let c := registeredGroupsDay 98
    ({ c with selectionKeep := fun _ => none : Input }.registeredChoices).isNone = true := by decide

private def seriesExample (id : Nat) (series : Nat) : Individual := by
  let p : Performance Unit := { id, site, item := (), series := some series }
  let ctx : D021.Context := ⟨p, some [p]⟩
  have valid : D021.InScope ctx := by
    simp [D021.InScope, D021.indication, D021.OneInSeries, ctx, p, Performance.sameSeries,
      Performance.sameGroup]
  exact Individual.d021 ctx valid (by simpa [D021.rates, satisfies_cons, satisfies_nil,
    D021.rate, D021.InScope, D021.indication] using valid)

example :
    let assessed := seriesExample 2 3
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .individual D021.judgmentTest, series := some 3 },
       { id := 2, site, item := .individual D021.judgmentTest, series := some 3 }]
    let c := { base with
      rows := rows
      seriesConfirmed := fun key => key.identity == 3
      individualFacts := fun id => if id == 2 then some assessed else none
      individualStandalone := fun _ => some true }
    (c.groups.map (List.map ChoiceGroup.members),
      (c.withoutAdditions (some [2])).map Breakdown.execution,
      ({ c with seriesConfirmed := fun _ => false }.prepare (some [2])).isNone) =
      (some [[1, 2]], some [376], true) := by decide

example :
    let c := { base with rows :=
      [{ id := 1, site, item := .other ("D007", "procalcitoninQuantitative") },
       { id := 2, site, item := .other ("D007", "presepsin") }] }
    c.pendingOverlap = ["notice/D007/paragraph/48/i"] := by decide

example :
    let c := { base with rows :=
      [{ id := 1, site, item := .hepatitis .hbcAntibody, draw := some 1 },
       { id := 2, site, item := .hepatitis .hbcIgM, draw := some 1, simultaneous := some 3 }] }
    c.groups.isNone := by decide

private def rapidOnMixedDay : Input :=
  let designated := [10, 11, 20]
  { sevenCategoryDay with
    additions := { sevenCategoryDay.additions with selection := .rapid }
    rapidDesignation := fun id => some (if designated.contains id then some id else none)
    rapid := fun id => if designated.contains id then some ⟨id, true, true, true, true, true⟩
      else none }

example :
    (rapidOnMixedDay.prepare (some [20, 33, 70])).map
      (fun (day, _) => 10 * (day.additions.rapidCandidates []).length) = some 30 := by decide

-- D006-3とD018は別表に区分がなく、除外の確認入力を要しない。
example :
    let candidates : Day × List Nat → List Nat := fun (day, _) => day.additions.rapidCandidates []
    let selected := some [20, 33, 70]
    (({ rapidOnMixedDay with rapidDesignation := fun _ => none }.prepare selected).map candidates) =
      (rapidOnMixedDay.prepare selected).map candidates := by decide

private def rapidCapDay (ids : List Nat) : Input :=
  { rapidOnMixedDay with
    rapid := fun id => if ids.contains id then some ⟨id, true, true, true, true, true⟩
      else none }

example :
    let selected := some [20, 33, 70]
    let fallback := fun (id : Nat) => if id == 80 || id == 82 then some none else none
    let unconfirmed := { rapidOnMixedDay with rapidDesignation := fallback }
    (unconfirmed.prepare selected).map (fun (day, _) => day.additions.rapidCandidates []) =
      (rapidOnMixedDay.prepare selected).map (fun (day, _) => day.additions.rapidCandidates []) := by decide

example :
    let selected := some [20, 33, 70]
    let candidates := fun ids => ((rapidCapDay ids).prepare selected).map
      (fun (day, _) => let n := (day.additions.rapidCandidates []).length; (n, 10 * min 5 n))
    candidates [10, 11, 12, 13] = some (4, 40) ∧
      candidates [10, 11, 12, 13, 14, 20] = some (6, 50) := by decide

private def emergencyOnMixedDay : Input :=
  { sevenCategoryDay with
    additions := { sevenCategoryDay.additions with selection := .emergency }
    emergency := fun id => if id == 31 || id == 82 then some ⟨true, true, true, true, true, true⟩
      else none }

example :
    (emergencyOnMixedDay.prepare (some [20, 33, 70])).map
      (fun (day, _) => day.additions.emergencyTests.length) = some 2 := by decide

example : (mixedRawDay.withoutAdditions none).isNone := by decide

example : ({ mixedRawDay with collections :=
      [{ item := .venousBlood }, { item := .otherBlood }] }.withoutAdditions (some [20, 33, 70])).isNone :=
  by decide

example :
    let inpatient := { urineAndStool with judgment := { urineAndStool.judgment with status := .inpatient } }
    (inpatient.withoutAdditions none).isNone := by decide

example :
    (multiDivision.prepare (some [1, 20, 33])).map (fun (day, _) =>
      SpecimenJudgment.allCategories.filter day.judgment.day.hasTest) =
    some [.hematological, .biochemicalI, .immunological] := by decide

example : total { multiDivision with judgment := { multiDivision.judgment with day :=
    { multiDivision.judgment.day with performances := ⟨{ site.monthScope with patient := 4 }, []⟩ } } }
    (some [1, 20, 33]) = none := by decide

example : total { multiDivision with judgment := { multiDivision.judgment with day :=
    { multiDivision.judgment.day with claims := ⟨⟨{ site.monthScope with patient := 4 }, []⟩, by simp⟩ } } }
    (some [1, 20, 33]) = none := by decide

example : total { multiDivision with rows := multiDivision.rows.map fun p =>
    if p.id == 30 then { p with draw := none } else p } (some [1, 20, 33]) = none := by decide

example : total multiDivision none = none := by decide

example : total { multiDivision with rows := multiDivision.rows ++
    [{ id := 99, site, item := .other ("D015", "specificIge") }] } (some [1, 20, 33]) =
    none := by decide

example :
    let rows : List (Performance Item) := (List.range 14).map fun i =>
      { id := i, site, item := .specificIge (some i), draw := some 1 }
    (({ base with rows } : Input).withoutAdditions none).map Breakdown.execution =
      some [1430] := by decide

example :
    let row : Performance Item := { id := 1, site, item := .specificIge none, draw := some 1 }
    total { base with rows := [row] } none = none := by decide

private def markerDay : Input :=
  let checked := confirmInactive base ["notice/D001/paragraph/4/i", "notice/D008/paragraph/4"]
  { checked with
    markerAssessment := fun _ => some ⟨true, false⟩
    markerEpisode := fun p => some ⟨Period.day p.site.date,
      ⟨⟨⟨p.site.patient, none, Period.month p.site.date.month⟩, []⟩, by simp⟩⟩
    markerPlannedManagement := fun _ => some false
    rows :=
    [{ id := 1, site, item := .endocrine .fsh, draw := some 1 },
     { id := 2, site, item := .endocrine .lh, draw := some 1 },
     { id := 3, site, item := .endocrine .cortisol, draw := some 1 },
     { id := 4, site, item := .tumorMarker ⟨3, 0⟩, draw := some 1 },
     { id := 5, site, item := .tumorMarker ⟨4, 0⟩, draw := some 1 }] }

example : (markerDay.withoutAdditions none).map Breakdown.execution = some [410, 230] := by decide

example : total markerDay none = some 784 := by decide

private def viralTiterDay (rows : List (Performance Item)) : Input :=
  { (confirmInactive base ["notice/D023/paragraph/2/a", "notice/D023/paragraph/5/a"]) with
    rows, viralTreatmentNecessary := fun _ => some true }

private def immunologyDay : Input :=
  let rows : List (Performance Item) :=
    [{ id := 1, site, item := .rhFactor 1, specimen := some 1 },
     { id := 2, site, item := .viralTiter .rubella, specimen := some 2 },
     { id := 3, site, item := .autoantibody .rnpQuant },
     { id := 4, site, item := .specificIge (some 1), draw := some 3 }]
  { (confirmInactive (viralTiterDay rows) ["notice/D014/paragraph/1", "notice/D014/paragraph/7/i"]) with
    autoantibodyDayConfirmed := true }

example : total immunologyDay none = some 640 := by decide

private theorem immunology_day_scope : immunologyDay.Scope none := by
  refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
  · exact fun _ membership => List.all_eq_true.mp (by decide :
      immunologyDay.rows.all (fun p => p.item.supported) = true) _ membership
  · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold SpecimenJudgment.DailyJudgment.Known
      decide
    · intro f h
      cases h
    · intro e h
      cases h
    · intro e h
      cases h
    · intro h
      cases h
    · intro h
      cases h

theorem immunology_day_determines :
    ∃ r, immunologyDay.Permits none r ∧ ∀ other, immunologyDay.Permits none other → other = r :=
  determines immunologyDay none immunology_day_scope

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .viralTiter .rubella, specimen := some 1 },
       { id := 2, site, item := .viralTiter .rubella, specimen := some 1 },
       { id := 3, site, item := .viralTiter .measles, specimen := some 1 }]
    ((viralTiterDay rows).withoutAdditions none).map Breakdown.execution =
      some [158] := by decide

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .classTiter .rubella .igm, specimen := some 1 },
       { id := 2, site, item := .classTiter .measles .igg, specimen := some 1 },
       { id := 3, site, item := .classTiter .mumps .igg, specimen := some 1 }]
    ((viralTiterDay rows).withoutAdditions none).map Breakdown.execution =
      some [400] := by decide

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .autoantibody .rnpQuant },
       { id := 2, site, item := .autoantibody .smQuant },
       { id := 3, site, item := .autoantibody .ssbQuant }]
    (({ (confirmInactive base ["notice/D014/paragraph/1", "notice/D014/paragraph/7/i"]) with
      rows, autoantibodyDayConfirmed := true } : Input).withoutAdditions none).map
      Breakdown.execution = some [490] ∧
    total { base with rows } none = none := by decide

example :
    let rows : List (Performance Item) :=
      [{ id := 1, site, item := .alpPag, draw := some 1 },
       { id := 2, site, item := .endocrine .bap, draw := some 1 }]
    let c := { (confirmOutside (confirmInactive base ["notice/D008/paragraph/4"])
      "notice/D008/paragraph/16" [([1, 2], [1])]) with rows, alpPaired := some true }
    let bap := confirmOutside c "notice/D008/paragraph/16" [([1, 2], [2])]
    c.groups.map (List.map ChoiceGroup.members) = some [[1, 2]] ∧
      (c.withoutAdditions (some [1])).map Breakdown.execution = some [180] ∧
      (bap.withoutAdditions (some [2])).map Breakdown.execution = some [D008.Item.bap.points] ∧
      total { c with alpPaired := none } (some [1]) = none := by decide

private theorem raw429_scope : raw429.Scope none := by
  refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
  · exact fun _ membership => List.all_eq_true.mp (by decide :
      raw429.rows.all (fun p => p.item.supported) = true) _ membership
  · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold SpecimenJudgment.DailyJudgment.Known
      decide
    · intro f h
      cases h
    · intro e h
      cases h
    · intro e h
      cases h
    · intro h
      cases h
    · intro h
      cases h

theorem raw429_determines :
    ∃ r, raw429.Permits none r ∧ ∀ other, raw429.Permits none other → other = r :=
  determines raw429 none raw429_scope

private def susceptibilityExample : Individual := by
  let row : Performance D019.Item := { id := 1, site, item := .two }
  let c : D019.Context := {
    performance := row, speciesCount := 2,
    routineAntimicrobialNonSusceptibility := some true,
    needsRepeatForMultidrugResistantTreatment := some true,
    testPerformedOnDetectedOrganism := some true }
  apply Individual.d019 c
  refine ⟨rfl, ?_⟩
  simp only [D019.eligibilityRules, satisfies_cons, satisfies_nil]
  refine ⟨Or.inr ⟨rfl, rfl⟩, rfl, ?_, ?_, trivial⟩
  · change D019.Item.two = .resistance → _
    intro h
    cases h
  · change D019.Item.two = .combination → _
    intro h
    cases h

private def mycobacterialExample : Individual := by
  let row : Performance D020.Item := { id := 2, site, item := .liquid, simultaneous := some 3 }
  let c : D020.Context := {
    performance := row, liquidMedium := some true,
    detection := some .redoxDye, collection := some [row], selected := some [row] }
  refine Individual.d020 c ?_ ((D020.legacy_iff _ _).mpr rfl)
  have collection : D020.collectionLimit.holds c () :=
    D020.collectionFromReading_sound (c := c) (rows := [row]) (reading := some .pairwise) rfl
  simp only [D020.InScope, satisfies_cons, satisfies_nil]
  refine ⟨collection, ?_, ?_, trivial⟩
  · change _ → D020.Liquid c
    exact fun _ => ⟨rfl, by simp [c]⟩
  · change D020.Item.liquid = .other → D020.Other c
    intro h
    cases h

private def yeastExample : Individual := by
  let c : D019Yeast.Context :=
    { performance := { id := 4, site, item := () }
      deepMycosis := some true, isolatedCausativeOrganism := some .candida }
  apply Individual.d019_2 c <;>
    simp [D019Yeast.InScope, D019Yeast.indication, D019Yeast.rates, D019Yeast.rate,
      satisfies_cons, satisfies_nil, c]

private def mixedDrugExample : Individual := by
  let c : D022.Context :=
    { performance := { id := 5, site, item := () }
      method := .mixedDrugResistance, agents := [1, 2, 3, 4] }
  apply Individual.d022 c
  · have enough : 4 ≤ c.quantity := by decide
    simp only [D022.InScope, satisfies_cons, satisfies_nil]
    exact ⟨enough, enough, fun _ => enough, trivial⟩
  · simp only [D022.rates, satisfies_cons, satisfies_nil]
    exact ⟨rfl, trivial⟩

private def breathExample : Individual := by
  let c : D023Other.Context :=
    { performance := { id := 6, site, item := .breath }, pyloriNotificationSatisfied := some true }
  apply Individual.d023_2 c
  simp only [D023Other.InScope, D023Other.eligibilityRules, satisfies_cons, satisfies_nil]
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_⟩, ?_, trivial⟩ <;>
    (intro h; first | rfl | cases h)

private def lymphocyteExample : Individual := by
  let c : D016.Context :=
    { performance := { id := 7, site, item := .tSubset, series := some 7 }
      investigatesImmunodeficiency := some true, otherSelected := some [] }
  apply Individual.d016 c
  simp [D016.Eligible, D016.eligibilityRules, satisfies_cons, satisfies_nil, D016.seriesRule,
    D016.SeriesUnit, D016.surfaceRule, D016.lstBranches, D016.lstMethod, D016.gpiRule,
    D016.Context.item, D016.Item.number, c]

private def microscopySeriesExample : Individual := by
  let row : Performance D017.Item :=
    { id := 8, site, item := .specializedMicroscopy, specimen := some 8, series := some 8 }
  let c : D017.Context :=
    { performance := row, material := some .sputum,
      examinesBacteriaOrProtozoaOrSimilar := some true, concentrationSmear := some true,
      sediment := some .noCombinedPerformance, selectedInExamination := some [row],
      sameCauseSuspectedAcrossSites := some false }
  have scope : D017.InScope c := by
    simp [D017.InScope, D017.eligibilityRules, satisfies_cons, satisfies_nil, D017.materialRule,
      D017.oneExamination, D017.causativeSite, D017.Context.suppressed, D017.SmearKnown,
      D017.Context.item, c, row]
  exact Individual.d017 c 65 35 scope ((D017.legacy_iff _ _ scope false rfl).mpr rfl)

private def organismDay : Input :=
  let checked := [susceptibilityExample, mycobacterialExample, seriesExample 3 5,
    yeastExample, mixedDrugExample, breathExample, lymphocyteExample, microscopySeriesExample]
  let day := confirmInactive base
    ["notice/D023-2/paragraph/1/i", "notice/D023-2/paragraph/4/i", "notice/D017/paragraph/2", "notice/D017/paragraph/4"]
  { day with
    rows := checked.map fun i => { i.performance with item := .individual i.performance.item }
    individualFacts := fun id => checked.find? (·.performance.id == id)
    individualStandalone := fun id => some ((checked.map (·.performance.id)).contains id)
    susceptibilitySpecies := fun id => if id == 1 then some [10, 20, 20] else none
    mycobacterialGroup := fun id => if id == 2 then some 3 else none
    mycobacterialReading := fun group => if group == 3 then some .pairwise else none
    seriesConfirmed := fun k => [5, 7, 8].contains k.identity }

example :
    (organismDay.withoutAdditions none).map Breakdown.execution =
      some [240, 315, 376, 165, 415, 70, 185, 100] ∧
      ({ organismDay with mycobacterialReading := fun _ => none }.prepare none).isNone ∧
      ({ organismDay with susceptibilitySpecies := fun _ => none }.prepare none).isNone := by decide

example : total organismDay none = some 2160 := by decide

example : (total microscopyAndPuncture none, total flowDay (some [5]), total sensitivityDay none) =
    (some 122, some 110, some 2710) := by decide

private theorem early_division_scopes :
    microscopyAndPuncture.Scope none ∧ flowDay.Scope (some [5]) ∧ sensitivityDay.Scope none := by
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
    · intro row member
      exact (List.all_eq_true (p := fun p : Performance Item => p.item.supported)).mp
        (by decide) row member
    · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · unfold SpecimenJudgment.DailyJudgment.Known
        decide
      · intro f h
        cases h
      · intro e h
        cases h
      · intro e h
        cases h
      · intro h
        cases h
      · intro h
        cases h

theorem microscopy_day_determines :
    ∃ r, microscopyAndPuncture.Permits none r ∧
      ∀ other, microscopyAndPuncture.Permits none other → other = r :=
  determines microscopyAndPuncture none early_division_scopes.1

theorem flow_day_determines :
    ∃ r, flowDay.Permits (some [5]) r ∧ ∀ other, flowDay.Permits (some [5]) other → other = r :=
  determines flowDay (some [5]) early_division_scopes.2.1

theorem sensitivity_day_determines :
    ∃ r, sensitivityDay.Permits none r ∧ ∀ other, sensitivityDay.Permits none other → other = r :=
  determines sensitivityDay none early_division_scopes.2.2

private theorem additional_division_scopes :
    markerDay.Scope none ∧ (registeredGroupsDay 99).Scope (some [20, 33, 70, 90, 91, 93]) := by
  constructor
  all_goals
    refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
    · intro row member
      exact (List.all_eq_true (p := fun p : Performance Item => p.item.supported)).mp
        (by decide) row member
    · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
      · unfold SpecimenJudgment.DailyJudgment.Known
        decide
      · intro f h
        cases h
      · intro e h
        cases h
      · intro e h
        cases h
      · intro h
        cases h
      · intro h
        cases h

theorem marker_day_determines :
    ∃ r, markerDay.Permits none r ∧ ∀ other, markerDay.Permits none other → other = r :=
  determines markerDay none additional_division_scopes.1

theorem registered_day_determines :
    let day := registeredGroupsDay 99
    let selected := some [20, 33, 70, 90, 91, 93]
    ∃ r, day.Permits selected r ∧ ∀ other, day.Permits selected other → other = r :=
  determines (registeredGroupsDay 99) _ additional_division_scopes.2

private theorem organism_day_scope : organismDay.Scope none := by
  refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
  · exact fun _ membership => List.all_eq_true.mp (by decide :
      organismDay.rows.all (fun p => p.item.supported) = true) _ membership
  · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
    · unfold SpecimenJudgment.DailyJudgment.Known
      decide
    · intro f h
      cases h
    · intro e h
      cases h
    · intro e h
      cases h
    · intro h
      cases h
    · intro h
      cases h

theorem organism_day_determines :
    ∃ r, organismDay.Permits none r ∧ ∀ other, organismDay.Permits none other → other = r :=
  determines organismDay none organism_day_scope

example :
    let c := rawDifferential 1
    (({ c with outsideSelection := fun _ => none }.prepare (some [1])).isNone,
      (c.prepare (some [2])).isNone,
      total c (some [1])) = (true, true, some 405) := by decide


/-! 工程3a-4oの合成入力。各日の履歴・区分別適格性・採否を固定する。 -/

private def mixedTiterDay : Input :=
  { (viralTiterDay
      [{ id := 1, site, item := .viralTiter .rubella, specimen := some 1 },
       { id := 2, site, item := .classTiter .measles .igg, specimen := some 2 }]) with
    selectionReading := fun _ => some .specimen }

private def cotestedTiterDay : Input :=
  { (viralTiterDay
      [{ id := 1, site, item := .viralTiter .rubella, specimen := some 1 },
       { id := 2, site, item := .classTiter .rubella .igg, specimen := some 1 },
       { id := 3, site, item := .classTiter .rubella .igm, specimen := some 1 }]) with
    selectionReading := fun _ => some .specimen
    selectionKeep := fun id => some (id == 2) }

private def classTiterDay : Input :=
  viralTiterDay [{ id := 1, site, item := .classTiter .rubella .igg, specimen := some 1 }]

private inductive PanelBoundaryItem where
  | colorectalHer2 | braf | microsatellite | ras | metEx14 | ntrk | lungHer2

private def panelContext (sample : PanelBoundaryItem) : D006PlasmaPanel.Context :=
  let (id, item, cancer) : Nat × D006PlasmaPanel.Item × D006PlasmaPanel.Cancer :=
    match sample with
    | .colorectalHer2 => (1, .colorectalHer2, .colorectal)
    | .metEx14 => (2, .metEx14, .lung)
    | .braf => (3, .braf, .colorectal)
    | .microsatellite => (4, .microsatellite, .colorectal)
    | .ras => (5, .ras, .colorectal)
    | .ntrk => (6, .ntrk, .lung)
    | .lungHer2 => (7, .lungHer2, .lung)
  { performance := {
      id
      site := site
      item
      draw := some 1 }
    cancer := some cancer
    sample := some (if item == .metEx14 then .plasma else .blood)
    testedPatient := some site.patient
    detailedDiagnosis := some true
    treatmentSelection := some true
    antineoplasticSelection := some true
    ngs := some true
    difficult := fun t => if [.tissueMetEx14, .colorectalTissueBraf, .tissueMicrosatellite,
        .colorectalTissueRas, .tissueNtrk, .lungTissueHer2].contains t then some true else none
    performedTogether := fun _ => some false
    history := some ⟨⟨⟨site.patient, none, Period.through site.date⟩, []⟩, by simp⟩ }

private theorem panel_eligible (sample : PanelBoundaryItem) : D006PlasmaPanel.Eligible (panelContext sample) := by
  cases sample <;>
    simp [D006PlasmaPanel.Eligible, D006PlasmaPanel.eligibilityRules, satisfies_cons, satisfies_nil,
      D006PlasmaPanel.generalRule, D006PlasmaPanel.ros1Paragraph, D006PlasmaPanel.ros1Method,
      D006PlasmaPanel.ros1Difficulty, D006PlasmaPanel.alkParagraph, D006PlasmaPanel.alkMethod,
      D006PlasmaPanel.alkDifficulty, D006PlasmaPanel.alkPathology, D006PlasmaPanel.metEx14Paragraph,
      D006PlasmaPanel.metEx14Method, D006PlasmaPanel.metEx14Difficulty, D006PlasmaPanel.ntrkParagraph,
      D006PlasmaPanel.ntrkMethod, D006PlasmaPanel.ntrkDifficulty, D006PlasmaPanel.ntrkBrca,
      D006PlasmaPanel.rasParagraph, D006PlasmaPanel.rasMethod, D006PlasmaPanel.brafParagraph,
      D006PlasmaPanel.brafMethod, D006PlasmaPanel.brafDifficulty, D006PlasmaPanel.colorectalHer2Paragraph,
      D006PlasmaPanel.lungHer2Paragraph, D006PlasmaPanel.lungHer2Method, D006PlasmaPanel.lungHer2Difficulty,
      D006PlasmaPanel.microsatelliteParagraph, D006PlasmaPanel.microsatelliteMethod,
      D006PlasmaPanel.microsatelliteDifficulty, D006PlasmaPanel.msiBrca,
      D006PlasmaPanel.otherSolidHer2Paragraph, D006PlasmaPanel.esr1Paragraph, D006PlasmaPanel.rasDifficulty,
      D006PlasmaPanel.rasPlasma, D006PlasmaPanel.NgsSelection, D006PlasmaPanel.DifficultAndSeparate,
      D006PlasmaPanel.colorectalRasRoute, D006PlasmaPanel.BrcaCancer,
      D006PlasmaPanel.prior, panelContext, count, Snapshot.select, History.Scope.Covers, Period.Within, site]

private def surveyedIndividuals (checked : List Individual) (confirmations : List String) : Input :=
  { (confirmInactive base confirmations) with
    rows := checked.map fun i => { i.performance with item := .individual i.performance.item }
    individualFacts := fun id => checked.find? (·.performance.id == id)
    individualStandalone := fun id => if checked.any (·.performance.id == id) then some true else none }

private def glycatedAlbuminExample : Individual := by
  let row : Performance GlycemicTests.AlbuminMethod := { id := 91, site, item := .enzymatic }
  let month : GlycemicTests.Month :=
    ⟨[⟨row.id, .glycatedAlbumin (some row.item)⟩], some .none⟩
  let selected : GlycemicTests.Selection := ⟨row.id, none⟩
  exact Individual.glycatedAlbumin row month selected
    ((GlycemicTests.selected_iff _ _ _ _).mpr rfl)

example :
    let c := surveyedIndividuals [glycatedAlbuminExample] []
    c.rapidListed 91 = some true ∧
      ({ c with individualFacts := fun _ => none }).rapidListed 91 = none := by decide

private def glycemicDay (exception : GlycemicTests.Exception)
    (selection : GlycemicTests.Selection) : Input :=
  let a1c : Performance Unit := { id := 90, site, item := () }
  let albumin : Performance GlycemicTests.Item :=
    { id := 91, site, item := .glycatedAlbumin (some .enzymatic) }
  let month : GlycemicMonth :=
    ⟨site.patient, site.institution, site.date.month,
      ⟨[⟨90, .a1c⟩, ⟨91, albumin.item⟩, ⟨92, .anhydroglucitol⟩], some exception⟩,
      selection⟩
  { base with
    rows := [{ a1c with item := .individual Individual.hemoglobinA1cTest },
      { albumin with item := .individual Individual.glycatedAlbuminTest }]
    individualFacts := fun id =>
      if id == a1c.id then Individual.hemoglobinA1c a1c month
      else if id == albumin.id then Individual.assessGlycemic albumin month
      else none
    individualStandalone := fun _ => some true
    additions := { base.additions with selection := .rapid }
    rapid := fun id => some ⟨id, true, true, true, true, true⟩ }

private def glycemicSummary (c : Input) : Option (List Nat × Option Nat × List Nat) :=
  (c.prepare none).map fun (day, points) =>
    (points, day.judgment.points, day.additions.rapidCandidates [])

example : glycemicSummary (glycemicDay .none ⟨91, none⟩) =
    some ([55], some 144, [91]) := by decide

example : glycemicSummary (glycemicDay .none ⟨90, none⟩) =
    some ([49], some 125, [90]) := by decide

example : glycemicSummary (glycemicDay .clozapine ⟨91, some 90⟩) =
    some ([49, 55], some 269, [90, 91]) := by decide

example :
    let c := glycemicDay .none ⟨91, none⟩
    glycemicSummary { c with individualFacts := fun id =>
      if id == 90 then none else c.individualFacts id } = none := by decide

example :
    let c := glycemicDay .none ⟨91, none⟩
    let other := glycemicDay .none ⟨90, none⟩
    glycemicSummary { c with individualFacts := fun id =>
      if id == 90 then other.individualFacts id else c.individualFacts id } = none := by decide

example : glycemicSummary (glycemicDay .none ⟨92, none⟩) =
    some ([], some 0, []) := by decide

example :
    let c := glycemicDay .none ⟨91, none⟩
    let row : Performance Unit := { id := 90, site, item := () }
    let previous : GlycemicMonth :=
      ⟨site.patient, site.institution, ⟨2026, 8⟩,
        ⟨[⟨90, .a1c⟩], some .none⟩, ⟨90, none⟩⟩
    glycemicSummary { c with individualFacts := fun id =>
      if id == 90 then Individual.hemoglobinA1c row previous else c.individualFacts id } =
        none := by decide

private def confirmedPanelDay (measurements : List Individual) (confirmations : List String) : Input :=
  { (surveyedIndividuals measurements confirmations) with
    plasmaDrawCoverage := fun key =>
      if key == (site, 1) then some (measurements.filterMap fun i =>
        i.plasmaMeasurement.map (·.val.assessment.performance)) else none }

private def syntheticPanelDay (items : List PanelBoundaryItem) : Input :=
  confirmedPanelDay (items.map fun item => Individual.d006_27 (panelContext item) (panel_eligible item))
    ["notice/D006-27/paragraph/3/e", "notice/D006-27/paragraph/5/e",
     "notice/D006-27/paragraph/6/e", "notice/D006-27/paragraph/10/u"]

private def panelDay : Input := syntheticPanelDay [.colorectalHer2, .metEx14]

private def granulocyteExample (functionTest : Bool) : Individual := by
  let c : D016.Context :=
    { performance := {
        id := if functionTest then 1 else 2
        site := site
        item := if functionTest then .granulocyteFunction else .granulocyteScreen
        series := some 1 }
      procedure := some (if functionTest then .chemotaxis else .inkPhagocytosis)
      otherSelected := some [] }
  apply Individual.d016 c
  cases functionTest <;>
    simp [D016.Eligible, D016.eligibilityRules, satisfies_cons, satisfies_nil, D016.seriesRule,
      D016.SeriesUnit, D016.surfaceRule, D016.lstBranches, D016.lstMethod, D016.gpiRule,
      D016.Context.item, D016.Item.number, c]

private def granulocyteDay : Input :=
  { (surveyedIndividuals [granulocyteExample true, granulocyteExample false] []) with
    seriesConfirmed := fun key => key.identity == 1 }

private def geneticExam : D006Genetic.Examination :=
  { performance := ⟨1, site, 1, some 1, some 1, none, none⟩
    suspected := some true, group := some ⟨.a, .simple⟩, method := some .pcr
    repeatPeriod := some (Period.through site.date) }

private def secondGeneticExam : D006Genetic.Examination :=
  { geneticExam with
    performance := { geneticExam.performance with id := 2, item := 2 }
    group := some ⟨.i, .complex⟩ }

private def geneticBundle : D006Genetic.Context :=
  { principal := geneticExam, item := .simple, application := .multiple [secondGeneticExam]
    privacyGuidance := some true, geneticGuideline := some true
    priorPerformances := some ⟨⟨site.patient, none, Period.through site.date⟩, []⟩
    principalConfirmed := some true, bundleFacilityComplies := some true
    bundleFacilityNotified := some true, bundleGuideline := some true, bundleNecessary := some true }

private theorem genetic_bundle_eligible : D006Genetic.Eligible geneticBundle := by
  simp [D006Genetic.Eligible, geneticBundle, geneticExam, secondGeneticExam,
    D006Genetic.DesignatedDiseaseFacility, D006Genetic.Context.exams, D006Genetic.BundleFacilityAndDraw,
    D006Genetic.Listed, D006Genetic.RepeatCondition, D006Genetic.BranchApplies, D006Genetic.Grade,
    D006Genetic.BundleIndication, D006Genetic.priorCount, Snapshot.select, History.Scope.Covers,
    Period.Within, D006Genetic.BranchCondition, Performance.sameDraw, Performance.sameGroup, site]
  all_goals first | rfl | exact ⟨.pcr, by simp, rfl⟩

section
deriving instance DecidableEq for History.Period, History.Scope, History.Snapshot
deriving instance DecidableEq for D006Genetic.DiseaseGroup, D006Genetic.Examination,
  D006Genetic.Application, D006Genetic.Context

private def geneticBundleDay : Input :=
  let exams := [geneticExam, secondGeneticExam]
  { (confirmOutside base "primary/D006-4/note/2" [([1, 2], [1, 2])]) with
    rows := exams.map fun e => { e.performance with item := .geneticDisease e.performance.item }
    geneticExamination := fun p =>
      if h : geneticExam.performance = p then some ⟨geneticExam, h⟩
      else if h : secondGeneticExam.performance = p then some ⟨secondGeneticExam, h⟩
      else none
    geneticContext := fun draw => if draw == 1 then some geneticBundle else none
    geneticPrincipal := fun draw => if draw == 1 then some 1 else none
    geneticEligible := fun ctx =>
      if h : geneticBundle = ctx then some ⟨h ▸ genetic_bundle_eligible⟩ else none }

attribute [-instance] instDecidableEqPeriod instDecidableEqScope instDecidableEqSnapshot
  instDecidableEqDiseaseGroup instDecidableEqExamination instDecidableEqApplication
  instDecidableEqContext

end


private def tissueExample (complex : Bool) : D004Tumor.Classified :=
  { branch := some (if complex then .complexSolid else .drugColorectal)
    test := { performance := {
                id := if complex then 2 else 1
                site := site
                item := if complex then .complex else .drugAid
                draw := some 1 }
              cancer := .colorectal
              assay := some (if complex then .ntrkFusion else .ras)
              method := some (if complex then .ngs else .realTimePCR)
              purpose := .tumorDiagnosisAndTreatmentSelection
              patientIsSubject := some true, tumorCells := some true, approvedReagent := some true
              priorClaims := some ⟨⟨⟨site.patient, none, Period.through site.date⟩, []⟩, by simp⟩
              monthlySelection := some {
                survey := ⟨site.monthScope, []⟩
                scopeInstitution := some site.institution
                principal := fun _ _ => none } } }

private theorem tissue_eligible (complex : Bool) : D004Tumor.Eligible (tissueExample complex) := by
  cases complex <;> refine ⟨?_, ?_, ?_, ?_, ?_⟩
  case false.refine_1 | true.refine_1 =>
    simp only [D004Tumor.eligibilityRules, satisfies_cons, satisfies_nil]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    · intro _
      exact ⟨rfl, rfl, by decide, ⟨rfl, Or.inl rfl⟩, by
        intro h
        exact nomatch h.2.1⟩
    · intro _
      exact ⟨_, rfl, [], rfl, .inr rfl, by simp⟩
    · intro h
      exact nomatch h.2.1
    · intro h
      exact nomatch h.2.1
    · intro h
      exact nomatch h.2.1
    · intro h
      exact (by decide : D004Tumor.Cancer.colorectal ∉
        [.ovarianClearCell, .otherOvarian, .prostate]) h.1 |>.elim
    · intro h
      cases h
    · intro h
      cases h
    · intro h
      exact nomatch h.1
  all_goals
    first
    | (intro h; contradiction)
    | (intro _
       exact ⟨⟨.drugColorectal, rfl, rfl⟩, .inl rfl, ⟨.realTimePCR, by simp, rfl⟩⟩)
    | (intro _
       exact ⟨⟨.complexSolid, rfl, rfl⟩, .inl rfl, .inl ⟨.ngs, by simp, rfl⟩⟩)
    | (intro b hb
       have eq := (Option.some.inj hb).symm
       subst b
       first
       | exact ⟨rfl, .ras, by simp, rfl⟩
       | exact ⟨rfl, .ntrkFusion, by simp, rfl⟩)

private def tissueGroup : D004Tumor.Group :=
  ⟨(tissueExample false).test.performance, .colorectal, [tissueExample false, tissueExample true]⟩

private theorem tissue_group_valid : tissueGroup.Valid := by
  refine ⟨by simp [tissueGroup], by decide, by decide, ?_⟩
  intro c hc
  simp only [tissueGroup, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · exact ⟨tissue_eligible false, rfl, rfl, rfl⟩
  · exact ⟨tissue_eligible true, rfl, rfl, rfl⟩

private def tissueDay : Input :=
  let rows := tissueGroup.tests.map (·.test.performance)
  { (confirmInactive base
      ["notice/D004-2/paragraph/7", "notice/D004-2/paragraph/8", "notice/D004-2/paragraph/9",
       "notice/D004-2/paragraph/10", "notice/D004-2/paragraph/11",
       "notice/D006-22/paragraph/3", "notice/D006-24/paragraph/2"]) with
    rows := rows.map fun p => { p with item := .tumorTissue p.item }
    tumorTissueGroup := fun ps =>
      if h : rows = ps then some ⟨tissueGroup, tissue_group_valid, h⟩ else none }

private def syntheticClaims {α : Type} (period : Period) : ClaimHistory α :=
  ⟨⟨⟨site.patient, none, period⟩, []⟩, by simp⟩

private def syntheticMonth : History.Scope :=
  ⟨site.patient, none, .month site.date.month⟩

-- 日付・履歴の閉じた等式は決定手続で評価し、定義等式は反射律で閉じる。
local macro "synthetic_eq " ctx:ident : tactic =>
  `(tactic| first | (unfold $ctx:ident; decide) | rfl)

open D006Leukemia.D006_2 in
private def leukemiaRearrangementExample : Individual := by
  let c : D006Leukemia.D006_2.Context :=
    { site := site, method := some .lcr, facilityComplies := some true
      managementII_III_IVNotified := some true
      priorClaims := some { coverage := ⟨1, none, Period.month site.date.month⟩
                            entries := [], distinctIds := List.nodup_nil }
      monthlySelection := some {
        scopeInstitution := some site.institution
        survey := ⟨site.monthScope, []⟩
        principal := fun _ _ => none } }
  exact Individual.d006_2 c { id := 2, site, item := () } .hematological (by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c)⟩, ⟨⟨.lcr, by simp, (by synthetic_eq c)⟩,
      (by synthetic_eq c)⟩,
      ⟨_, (by synthetic_eq c), [], (by synthetic_eq c), .inr (by synthetic_eq c), by simp⟩⟩) (by synthetic_eq c)

open D006Chromosome in
private def chorionicChromosomeExample : Individual := by
  let c : D006Chromosome.Context :=
    { site, item := .chorionic
      fishUsed := some false, miscarriageChorionicTest := some true, bandingUsed := some true
      facilityComplies := some true, facilityNotified := some true
      priorSpontaneousMiscarriage := some true, miscarriageSurgery := some true
      giemsaBanding := some true }
  exact Individual.d006_5 c { id := 5, site, item := .chorionic } (by
    simp [D006Chromosome.Eligible, c, FishFrequency,
      ChorionicProcedure]) (by synthetic_eq c) (by synthetic_eq c)

open D006GeneTests.Immune in
private def immuneRearrangementExample : Individual := by
  let c : D006GeneTests.Immune.Context :=
    { site, method := some .pcr, disease := some .malignantLymphoma, purpose := some .diagnosis
      sixMonthWindow := some ⟨(⟨⟨⟨2026, 4⟩, ⟨0, by decide⟩⟩, site.date, by decide⟩ : Period),
        syntheticClaims ⟨⟨⟨2026, 4⟩, ⟨0, by decide⟩⟩, site.date, by decide⟩⟩
      monthlySelection := some ⟨⟨⟨site.patient, none, Period.month site.date.month⟩, []⟩, none,
        fun _ _ => none⟩ }
  exact Individual.d006_6 c { id := 6, site, item := () } (by
    refine ⟨⟨⟨.pcr, by simp, (by synthetic_eq c)⟩, ⟨.malignantLymphoma, by simp, (by synthetic_eq c)⟩,
      (by synthetic_eq c), (by synthetic_eq c)⟩, ?_⟩
    exact ⟨_, (by synthetic_eq c), [], (by synthetic_eq c), Or.inl (by synthetic_eq c),
      by simp⟩) (by synthetic_eq c)

open D006GeneTests.Ugt in
private def ugtPolymorphismExample : Individual := by
  let c : D006GeneTests.Ugt.Context :=
    { site, irinotecanCandidate := some true, purpose := some .doseDetermination,
      method := some .invader, beforeTreatmentDecision := some true,
      decisionWindow := some ⟨Period.through site.date, syntheticClaims (Period.through site.date)⟩ }
  exact Individual.d006_7 c { id := 7, site, item := () } (by
    exact ⟨(by synthetic_eq c), (by synthetic_eq c), Or.inl (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c)⟩) (by synthetic_eq c)

open D006GeneTests.Krt19 in
private def krt19Example : Individual := by
  let c : D006GeneTests.Krt19.Context :=
    { performance := ⟨8, site, .krt19, none, none, some 1, none⟩
      disease := some .breastCancer, nodalMetastasisEvident := some false
      excisedRegionalNode := some true, purpose := some .nodalDiagnosisAndTreatmentPlanning
      method := some .osna, seriesPeriod := some (Period.day site.date)
      priorPerformances := some ⟨⟨site.patient, some site.institution, Period.day site.date⟩, []⟩
      priorClaims := some ⟨⟨⟨site.patient, some site.institution, Period.day site.date⟩, []⟩, by simp⟩ }
  exact Individual.d006_8 c (by
    exact ⟨(by synthetic_eq c), ⟨.breastCancer, by simp, (by synthetic_eq c)⟩, (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩)

open D006GeneTests.Wt1 in
private def wt1Example : Individual := by
  let c : D006GeneTests.Wt1.Context :=
    { site, method := some .realtimeRtPcr, disease := some .acuteMyeloidLeukemia
      purpose := some .followup
      priorClaims := some (syntheticClaims (.month site.date.month)) }
  exact Individual.d006_9 c { id := 9, site, item := () } (by
    exact ⟨(by synthetic_eq c), ⟨.acuteMyeloidLeukemia, by simp, (by synthetic_eq c)⟩,
      Or.inr (by synthetic_eq c), (by synthetic_eq c)⟩) (by synthetic_eq c)

private def ccr4Example : Individual :=
  Individual.d006_10 ⟨some true, some .noSamePurpose, none⟩ { id := 10, site, item := () }
    ⟨rfl, Or.inl rfl⟩

open D006GeneTests.Fusion in
private def fusionGeneExample : Individual := by
  let c : D006GeneTests.Fusion.Context :=
    { site, fishUsed := some true, secondaryEosinophiliaExcluded := some true
      diagnosis := some .hypereosinophilicSyndrome, treatmentPlanning := some true
      priorClaims := some ⟨⟨⟨site.patient, none, Period.through site.date⟩, []⟩, by simp⟩ }
  exact Individual.d006_11 c { id := 11, site, item := () } (by
    exact ⟨(by synthetic_eq c), (by synthetic_eq c), Or.inr (by synthetic_eq c), (by synthetic_eq c),
      Or.inl (by synthetic_eq c)⟩) rfl

open D006GeneTests.Egfr in
private def plasmaEgfrExample : Individual := by
  let c : D006GeneTests.Egfr.Context :=
    { performance := ⟨12, site, .initialSelection, some 1, none, none, none⟩
      plasma := some true, method := some .realtimePcr, lungCancer := some true
      tissueTestingMedicallyDifficult := some true
      priorClaims := some (syntheticClaims (Period.through site.date))
      priorPerformances := some ⟨syntheticMonth, []⟩
      monthlySelection := some ⟨⟨syntheticMonth, []⟩, none, fun _ _ => none⟩ }
  have prior : priorInMonth c = some 0 := by dsimp only [c]; decide
  refine Individual.d006_12 c ⟨2100, 2100⟩ ?_ (by simp [scheduled, prior, points])
  refine ⟨⟨0, prior⟩, ⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl, ?_⟩, ?_⟩
  · dsimp only [c]
    decide
  · exact ⟨_, rfl, ⟨[], by dsimp only [c]; decide, Or.inl rfl, by simp⟩, by simp [c]⟩

open D006GeneTests.ResidualDisease in
private def residualDiseaseExample : Individual := by
  let c : D006GeneTests.ResidualDisease.Context :=
    { performance := ⟨13, site, .identification, none, none, none, none⟩
      episode := some .initial, episodePeriod := some (Period.day site.date)
      pcr := some true, acuteLymphoblasticLeukemia := some true, purpose := some .diagnosticSupport
      diagnosedOrRelapsed := some true, rearrangementIdentified := some true, primerPrepared := some true
      facilityComplies := some true, facilityNotified := some true
      priorClaims := some ⟨⟨⟨site.patient, none, Period.day site.date⟩, []⟩, by simp⟩ }
  exact Individual.d006_13 c (by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c)⟩, ⟨(by synthetic_eq c), (by synthetic_eq c),
      Or.inl (by synthetic_eq c)⟩,
      fun _ => ⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩,
        by simp [Monitoring, c]⟩)

open D006Oncology.Flt3 in
private def flt3Example : Individual := by
  let c : D006Oncology.Flt3.Context :=
    { site, aml := some true, acutePromyelocyticLeukemia := some false, specimen := some .boneMarrow
      pcr := some true, capillaryElectrophoresis := some true, antineoplasticSelection := some true
      itdEvaluated := some true, tkdEvaluated := some true
      priorClaims := some (syntheticClaims (Period.through site.date)), monthlySelection := some ⟨⟨syntheticMonth, []⟩, none, fun _ _ => none⟩ }
  exact Individual.d006_14 c { id := 14, site, item := () } (by
    refine ⟨⟨(by synthetic_eq c), (by synthetic_eq c), Or.inl (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      Or.inl (by synthetic_eq c)⟩, ?_⟩
    exact ⟨_, (by synthetic_eq c), [], (by synthetic_eq c), Or.inl (by synthetic_eq c),
      by simp⟩) (by synthetic_eq c)

open D006Oncology.Bladder in
private def bladderGeneExample : Individual := by
  let c : D006Oncology.Bladder.Context :=
    { performance := ⟨15, site, .bladderGeneTest, none, none, none, some 1⟩
      bladderCancer := some true, cis := some true, fishUsed := some true
      recurrenceDiagnosisSupport := some true
      surgery := some ⟨⟨site.patient, 1, ⟨⟨2025, 9⟩, ⟨21, by decide⟩⟩⟩,
        ⟨⟨2027, 9⟩, ⟨21, by decide⟩⟩, true⟩
      cystoscopy := some ⟨2, site, .cystoscopy, none, none, none, some 1⟩
      noRecurrenceFindings := some true, simultaneousCytology := some []
      priorClaims := some (syntheticClaims (Period.through site.date)) }
  exact Individual.d006_15 c (by
    refine ⟨⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), ?_, ?_, [], (by synthetic_eq c), by decide⟩, ?_⟩
    · exact ⟨_, (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), by decide, by decide⟩
    · exact ⟨_, (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩
    · exact ⟨[], (by synthetic_eq c), by simp⟩)

open D006Oncology.Jak2 in
private def jak2Example : Individual := by
  let c : D006Oncology.Jak2.Context :=
    { site, specimen := some .peripheralBlood, alleleSpecificQuantitativePcr := some true
      disease := some .primaryMyelofibrosis, diagnosticSupport := some true
      v617fFractionMeasured := some true, priorClaims := some (syntheticClaims (Period.through site.date))
      monthlySelection := some ⟨⟨syntheticMonth, []⟩, none, fun _ _ => none⟩ }
  exact Individual.d006_16 c { id := 16, site, item := () } (by
    refine ⟨⟨Or.inr (by synthetic_eq c), (by synthetic_eq c), ⟨.primaryMyelofibrosis, by simp,
      (by synthetic_eq c)⟩, (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩, ?_⟩
    exact ⟨_, (by synthetic_eq c), [], (by synthetic_eq c), Or.inl (by synthetic_eq c),
      by simp⟩) (by synthetic_eq c)

open D006Oncology.Pharmacogenetics in
private def apoeExample : Individual := by
  let c : D006Oncology.Pharmacogenetics.Context :=
    { site, item := .apoe, realtimePcr := some true
      drugIndicationIncludesEarlyAlzheimerProgression := some true, guidelinePatient := some true
      guidelineFacility := some true, decisionOnAlzheimerTreatment := some true
      priorClaims := some (syntheticClaims (Period.through site.date)) }
  exact Individual.d006_17 c { id := 17, site, item := .apoe }
    ⟨rfl, rfl, rfl, rfl, rfl, by dsimp only [c]; decide⟩ rfl rfl

open D006Oncology.Brca in
private def tumorBrcaExample : Individual := by
  let c : D006Oncology.Brca.Context :=
    { item := .tumorCells, specimen := some .tumorCells, method := some .nextGenerationSequencing
      disease := some .newlyDiagnosedAdvancedOvarian, purpose := some .antineoplasticSelection
      brca1Evaluated := some true, brca2Evaluated := some true
      facilityComplies := some true, facilityNotified := some true }
  exact Individual.d006_18 c { id := 18, site, item := .tumorCells } (by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c)⟩,
      fun _ => ⟨(by synthetic_eq c), (by synthetic_eq c), ⟨.newlyDiagnosedAdvancedOvarian,
        by simp [tumorDiseases], (by synthetic_eq c)⟩,
        (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩,
      by simp [Blood, c], by simp [Handbook, c]⟩) (by synthetic_eq c)

open D006Targeted.Corneal in
private def cornealDystrophyExample : Individual := by
  let c : D006Targeted.Corneal.Context :=
    { site, priorClaims := some (syntheticClaims (Period.through site.date)), facilityComplies := some true, facilityNotified := some true
      anteriorSegmentLesion := some true, clinicalDiagnosisOrSuspicion := some true
      treatmentPlanDecision := some true, privacyGuidanceFollowed := some true
      geneticTestingGuidelinesFollowed := some true }
  exact Individual.d006_20 c { id := 20, site, item := () } (by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩, ⟨(by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c)⟩, (by synthetic_eq c),
      (by synthetic_eq c)⟩) (by synthetic_eq c)

open D006Targeted.Viscoelastic in
private def viscoelasticExample : Individual := by
  let c : D006Targeted.Viscoelastic.Context :=
    { performance := { id := 21, site, item := (), series := some 2 }
      surgeryPhase := some ⟨1, .preoperative⟩, priorClaims := some (syntheticClaims (Period.through site.date))
      cardiovascularSurgery := some true, cardiopulmonaryBypass := some true
      purpose := some .assessNeedForBloodProducts, anesthesiaGuidanceFollowed := some true
      appropriateTransfusionManagement := some true }
  exact Individual.d006_21 c (by
    exact ⟨⟨2, (by synthetic_eq c)⟩, ⟨(by synthetic_eq c), (by synthetic_eq c), .assessNeedForBloodProducts,
      (by synthetic_eq c)⟩,
      ⟨⟨1, .preoperative⟩, (by synthetic_eq c), (by synthetic_eq c)⟩, (by synthetic_eq c), (by synthetic_eq c)⟩)

open D006Targeted.PlasmaRas in
private def plasmaRasExample : Individual := by
  let c : D006Targeted.PlasmaRas.Context :=
    { site, priorClaims := some (syntheticClaims (Period.through site.date)), colorectalCancer := some true, plasma := some true
      antineoplasticSelection := some true, highSensitivityDigitalPcr := some true
      flowCytometry := some true, tissueTestingMedicallyDifficult := some true
      tissueSurvey := some ⟨⟨site.patient, none, Period.month site.date.month⟩, []⟩ }
  exact Individual.d006_22 c { id := 22, site, item := () } (by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), 0, (by synthetic_eq c), Or.inl (by synthetic_eq c)⟩,
      ⟨_, (by synthetic_eq c), [], (by synthetic_eq c), by simp⟩⟩) (by synthetic_eq c)

open D006Targeted.HomologousRecombination in
private def homologousRecombinationExample : Individual := by
  let c : D006Targeted.HomologousRecombination.Context :=
    { site, priorClaims := some (syntheticClaims (Period.through site.date)), facilityComplies := some true, ovarianCancer := some true
      tumorTissue := some true, antineoplasticSelection := some true, nextGenerationSequencing := some true
      homologousRecombinationDeficiencyEvaluated := some true }
  exact Individual.d006_23 c { id := 23, site, item := () } (by
    exact ⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩) (by synthetic_eq c)

open D006Targeted.Cyp2c9 in
private def cyp2c9Example : Individual := by
  let c : D006Targeted.Cyp2c9.Context :=
    { site, priorClaims := some (syntheticClaims (Period.through site.date)), specimen := some .oralMucosa, purpose := some .siponimodDose
      secondaryProgressiveMultipleSclerosis := some true, realtimePcr := some true
      extractedGenomicDna := some true, cyp2c9Polymorphism := some true }
  exact Individual.d006_25 c { id := 25, site, item := () } (by
    exact ⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), ⟨.oralMucosa,
      (by synthetic_eq c)⟩, ⟨.siponimodDose, (by synthetic_eq c)⟩, (by synthetic_eq c)⟩) (by synthetic_eq c)

open D006Targeted.StructuralVariation in
private def structuralVariationExample : Individual := by
  let c : D006Targeted.StructuralVariation.Context :=
    { site, priorClaims := some (syntheticClaims (Period.through site.date)), facilityComplies := some true
      approvedDiagnosticReagent := some true, arrayCgh := some true, chromosomalGenomicDna := some true
      measuredCopyNumberChange := some true, measuredLossOfHeterozygosity := some true
      suspectedDisease := some .wagr, societyGuidelinesFollowed := some true }
  exact Individual.d006_26 c { id := 26, site, item := () } (by
    exact ⟨(by synthetic_eq c), ⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c)⟩, ⟨.wagr, (by synthetic_eq c)⟩,
      (by synthetic_eq c)⟩) (by synthetic_eq c)

open D004Methylation in
private def methylationExample : Individual :=
  let c : D004Methylation.Context :=
    { site, rasWildType := some true, unresectableForCure := some true
      advancedOrRecurrentColorectalCancer := some true
      approvedTreatmentSelectionReagent := some true, realTimePCR := some true
      methylationDetectedInTumorExtract := some true
      priorClaims := some (syntheticClaims (Period.through site.date)) }
  Individual.d004_3 c { id := 40, site, item := () } (by synthetic_eq c) .biochemicalII 2500
    ((satisfies_iff _ _).mpr ⟨(by synthetic_eq c), ⟨(by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c),
      (by synthetic_eq c)⟩⟩)

open D006Profiling in
private def solidProfilingExample : Individual := by
  let c : D006Profiling.Context :=
    { site, item := .solid, path := some .submission, specimen := some .solidCells
      facilityComplies := some true, facilityNotified := some true
      approvedOrCertifiedNgs := some true, coveredGenes := some 100, comprehensiveProfiling := some true
      atSubmission := some true, prior := some (syntheticClaims (Period.through site.date))
      noStandardTreatment := some true, likelyChemotherapyPerGuidelines := some true
      b011_5FromEarlierResult := some false, writtenConsentExplanation := some true
      privacyLawCompliance := some true, consentProcedureFollowed := some true
      ccAtSubmissionConsent := some false }
  have eligible : D006Profiling.Eligible c := by
    exact ⟨⟨(by synthetic_eq c), (by synthetic_eq c)⟩, ⟨(by synthetic_eq c), (by synthetic_eq c)⟩,
      Or.inr (Or.inl (by synthetic_eq c)), (by synthetic_eq c),
      Or.inl ⟨(by synthetic_eq c), (by synthetic_eq c), Or.inl ⟨(by synthetic_eq c),
        ⟨(by synthetic_eq c), ⟨(by synthetic_eq c), ⟨100, (by synthetic_eq c), by decide⟩,
          (by synthetic_eq c)⟩, Or.inl ⟨(by synthetic_eq c), (by synthetic_eq c)⟩⟩,
        ⟨Or.inl (by synthetic_eq c), (by synthetic_eq c)⟩⟩⟩⟩
  refine Individual.d006_19 c { id := 19, site, item := .solid } 44000 eligible
    (by synthetic_eq c) (by synthetic_eq c) ?_
  simp [rules, satisfies_cons, satisfies_nil, solidRate, hematologicRate, facilityRule,
    deductionRate, solidPathRule, solidRule, solidPatientRule, ccatProcedureRule, ccatDispositionRule,
    consentRule, solidDeductionRule, listedDeductionRule, hematologicPathRule, hematologicRule,
    hematologicConsentRule, c]
  exact ⟨eligible.1, eligible.2.2.2.2.elim
    (fun h => by rcases h.2.2 with h | h; exact h.2.1; cases h.1)
    (fun ⟨_, h, _⟩ => by cases h),
    eligible.2.2.2.2.elim
    (fun h => by rcases h.2.2 with h | h; exact h.2.2; cases h.1)
    (fun ⟨_, h, _⟩ => by cases h),
    eligible.2.1, eligible.2.2.1⟩

open D006Targeted.LungPanel in
private def lungPanelExample : Individual := by
  let component (n : Nat) (a : Assay) : Performance Assay :=
    { id := n, site, item := a, simultaneous := some 1 }
  let c : D006Targeted.LungPanel.Context :=
    { performance := { id := 24, site, item := (), simultaneous := some 1 }
      lungCancer := some true, tumorTissue := some true, realtimePcr := some true
      priorClaims := some (syntheticClaims (Period.through site.date)), performedTogether := some []
      components := some [component 101 .egfr, component 102 .ros1, component 103 .alk,
        component 104 .braf, component 105 .metEx14, component 106 .kras, component 107 .ret] }
  apply Individual.d006_24 c
  refine ⟨⟨(by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), (by synthetic_eq c), _,
    (by synthetic_eq c), ?_⟩, [], (by synthetic_eq c), by simp⟩
  intro a _
  cases a
  · exact ⟨component 101 .egfr, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 102 .ros1, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 103 .alk, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 104 .braf, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 105 .metEx14, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 106 .kras, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩
  · exact ⟨component 107 .ret, by simp, (by synthetic_eq c), (by synthetic_eq c)⟩

private def lateGeneContext (id : Nat) : D006Late.Context :=
  { performance := { id, site, item := .idh1 }
    claims := some (syntheticClaims (Period.through site.date))
    aml := some true, sample := some .marrow, method := some .realTimePcr
    assessesIdh1Variant := some true, assistsIvosidenibEligibility := some true }

open D006Late in
private def yDeletionExample : Individual := by
  let c : D006Late.Context :=
    { lateGeneContext 28 with
      performance := { (lateGeneContext 28).performance with item := .yDeletion }
      infertile := some true, assistedReproduction := some true, method := some .pcrRsso
      assessesTesticularSpermExtraction := some true, facilityComplies := some true
      relatedFacilityFilingConfirmed := some true }
  apply Individual.d006_28_to_31 c
  simp [Eligible, eligibilityRules, satisfies_cons, satisfies_nil, facilityRule, fertilityRule,
    breastRule, retinalRule, retinalDeviceRule, retinalApprovalRule, retinalCoverageRule,
    retinalGuidanceRule, idh1Rule, c, lateGeneContext, syntheticClaims, prior, count, Snapshot.select,
    History.Scope.Covers, Period.Within]

open D006Late in
private def breastRecurrenceExample : Individual := by
  let c : D006Late.Context :=
    { lateGeneContext 29 with
      performance := { (lateGeneContext 29).performance with item := .breastRecurrence }
      earlyInvasiveBreastCancer := some true, hormoneReceptorPositive := some true
      her2Negative := some true, nodes := some (.positive 3), sample := some .tumorTissue
      rnaGenesQuantified := some 21, assessesDistantRecurrence := some true
      determinesNeedForChemotherapy := some true }
  apply Individual.d006_28_to_31 c
  simp [Eligible, eligibilityRules, satisfies_cons, satisfies_nil, facilityRule, fertilityRule,
    breastRule, retinalRule, retinalDeviceRule, retinalApprovalRule, retinalCoverageRule,
    retinalGuidanceRule, idh1Rule, c, lateGeneContext, syntheticClaims, BreastRepeat, prior, count,
    Snapshot.select, History.Scope.Covers, Period.Within]

open D006Late in
private def retinalDystrophyExample : Individual := by
  let c : D006Late.Context :=
    { lateGeneContext 30 with
      performance := { (lateGeneContext 30).performance with item := .retinalDystrophy }
      suspectedRpe65Dystrophy := some true, sufficientViableRetinalCells := some true
      sample := some .blood, method := some .ngs, assistsVoretigeneEligibility := some true
      deviceApprovedOrCertified := some true, deviceEvaluatesListedGenes := some true
      followsIrdPanelGuideline := some true }
  apply Individual.d006_28_to_31 c
  simp [Eligible, eligibilityRules, satisfies_cons, satisfies_nil, facilityRule, fertilityRule,
    breastRule, retinalRule, retinalDeviceRule, retinalApprovalRule, retinalCoverageRule,
    retinalGuidanceRule, idh1Rule, c, lateGeneContext, syntheticClaims, prior, count, Snapshot.select,
    History.Scope.Covers, Period.Within]

open D006Late in
private def idh1Example : Individual := by
  apply Individual.d006_28_to_31 (lateGeneContext 31)
  simp [Eligible, eligibilityRules, satisfies_cons, satisfies_nil, facilityRule, fertilityRule,
    breastRule, retinalRule, retinalDeviceRule, retinalApprovalRule, retinalCoverageRule,
    retinalGuidanceRule, idh1Rule, lateGeneContext, syntheticClaims, prior, count, Snapshot.select,
    History.Scope.Covers, Period.Within]

open D010 in
private def aminoAcidExample : Individual := by
  let c : D010.Context :=
    { performance := { id := 10, site, item := .aminoAcidPerKind }
      loadMeasurements := [], aminoAcidKinds := some [1, 2, 3, 4] }
  apply Individual.d010 c 1116
  · simp only [Eligible, eligibilityRules, satisfies_cons, satisfies_nil]
    refine ⟨fun _ => ⟨[1, 2, 3, 4], (by synthetic_eq c), by decide, by decide, by decide⟩,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
    all_goals first | (intro m hm; simp [c] at hm) | (intro h; simp [c, Item.number] at h)
  · exact (legacy_iff ..).mpr ⟨(by synthetic_eq c), by intro xs _ h; cases h; decide⟩

private def leukemiaFollowupDay : Input :=
  surveyedIndividuals [leukemiaRearrangementExample, wt1Example, fusionGeneExample, residualDiseaseExample, idh1Example]
    ["notice/D004-2/paragraph/7"]

private def immuneTestingDay : Input :=
  surveyedIndividuals [immuneRearrangementExample, ugtPolymorphismExample, ccr4Example, apoeExample]
    ["notice/D004-2/paragraph/7", "notice/D006-10/paragraph/unnumbered"]

private def flt3Day : Input :=
  surveyedIndividuals [flt3Example] ["notice/D004-2/paragraph/7"]

private def jak2Day : Input :=
  surveyedIndividuals [jak2Example] ["notice/D004-2/paragraph/7"]

private def chorionicDay : Input := surveyedIndividuals [chorionicChromosomeExample] []

private def fertilityDay : Input := surveyedIndividuals [yDeletionExample] []

private def individualLabDay : Input :=
  surveyedIndividuals [methylationExample, aminoAcidExample, krt19Example, cornealDystrophyExample,
    cyp2c9Example, structuralVariationExample] ["notice/D007/paragraph/17/e"]

private def egfrDay : Input :=
  confirmedPanelDay [plasmaEgfrExample] ["notice/D004-2/paragraph/8", "notice/D006-24/paragraph/2"]

private def bladderDay : Input :=
  surveyedIndividuals [bladderGeneExample] ["notice/D006-15/paragraph/3"]

private def cancerGeneticsDay : Input :=
  surveyedIndividuals [tumorBrcaExample, homologousRecombinationExample, breastRecurrenceExample]
    ["notice/D004-2/paragraph/11", "notice/D006-27/paragraph/5/e", "notice/D006-27/paragraph/10/u"]

private def profilingDay : Input := surveyedIndividuals [solidProfilingExample] []

private def perioperativeDay : Input := surveyedIndividuals [viscoelasticExample] []

private def plasmaRasDay : Input :=
  surveyedIndividuals [plasmaRasExample] ["notice/D006-22/paragraph/3", "notice/D006-27/paragraph/6/e"]

private def lungPanelDay : Input :=
  surveyedIndividuals [lungPanelExample]
    ["notice/D004-2/paragraph/8", "notice/D004-2/paragraph/9", "notice/D006-24/paragraph/2"]

private def retinalDay : Input := surveyedIndividuals [retinalDystrophyExample] []

private def breakdownSummary (day : Input) (selected : Option (List Nat)) :
    Option (List Nat × Nat × List Nat × Nat) :=
  (day.withoutAdditions selected).map fun r =>
    (r.execution, r.judgment, r.collection, r.total.specimenWithCollection)

example : breakdownSummary classTiterDay none = some ([200], 144, [], 344) := by decide

example : breakdownSummary panelDay none = some ([7500], 100, [], 7600) := by decide

example : breakdownSummary granulocyteDay none = some ([200, 220], 144, [], 564) := by decide

example : breakdownSummary geneticBundleDay none = some ([5820], 100, [], 5920) := by decide

example : breakdownSummary tissueDay none = some ([7500], 100, [], 7600) := by decide

example : breakdownSummary leukemiaFollowupDay none =
    some ([2100, 2520, 3105, 3294, 2500], 100, [], 13619) := by decide

example : breakdownSummary immuneTestingDay none = some ([2362, 2004, 10000, 2274], 225, [], 16865) := by decide

example : breakdownSummary flt3Day none = some ([4200], 100, [], 4300) := by decide

example : breakdownSummary jak2Day none = some ([2504], 100, [], 2604) := by decide

example : breakdownSummary chorionicDay none = some ([4851], 100, [], 4951) := by decide

example : breakdownSummary fertilityDay none = some ([3770], 100, [], 3870) := by decide

example : breakdownSummary individualLabDay none =
    some ([2500, 1116, 2400, 1200, 1976, 8000], 244, [], 17436) := by decide

example : breakdownSummary egfrDay none = some ([2100], 100, [], 2200) := by decide

example : breakdownSummary bladderDay none = some ([1597], 100, [], 1697) := by decide

example : breakdownSummary cancerGeneticsDay none = some ([20200, 32200, 43500], 100, [], 96000) := by decide

example : breakdownSummary profilingDay none = some ([44000], 100, [], 44100) := by decide

example : breakdownSummary perioperativeDay none = some ([600], 125, [], 725) := by decide

example : breakdownSummary plasmaRasDay none = some ([7500], 100, [], 7600) := by decide

example : breakdownSummary lungPanelDay none = some ([12500], 100, [], 12600) := by decide

example : breakdownSummary retinalDay none = some ([23500], 100, [], 23600) := by decide

example : breakdownSummary microscopyAndPuncture none = some ([7, 36, 25, 20], 34, [], 122) := by decide

example : breakdownSummary markerDay none = some ([410, 230], 144, [], 784) := by decide

example : breakdownSummary (rawDifferential 1) (some [1]) =
    some ([93, 17, 26], 269, [], 405) := by decide

example : breakdownSummary flowDay (some [5]) =
    some ([7, 24, 25, 20], 34, [], 110) := by decide

example : breakdownSummary sensitivityDay none =
    some ([7, 25, 2500], 178, [], 2710) := by decide

example : breakdownSummary (registeredGroupsDay 99) (some [20, 33, 70, 90, 91, 93]) =
    some ([93, 34, 26, 7, 25, 600, 290, 105, 228, 180, 59, 2520, 377, 256],
      841, [40, 312], 5993) := by decide

example : breakdownSummary immunologyDay none =
    some ([163, 79, 144, 110], 144, [], 640) := by decide

example : breakdownSummary organismDay none =
    some ([240, 315, 376, 165, 415, 70, 185, 100], 294, [], 2160) := by decide

example :
    D004Tumor.simpleBundlePoints 1 = none ∧ D004Tumor.simpleBundlePoints 2 = some 4000 ∧
      D004Tumor.complexBundlePoints 1 = none ∧ D004Tumor.complexBundlePoints 2 = some 8000 :=
  by decide

example :
    let rows : List D006PlasmaPanel.Assessed :=
      ([D006PlasmaPanel.Item.metEx14, .ntrk].zipIdx).map fun (item, id) =>
        ⟨{ id, site, item := .panel item, draw := some 1 }, item.points⟩
    (D006PlasmaPanel.bundlePoints rows).higher = 8000 := by decide

-- D015は同じ採血、異なる抗原14種で上限を超える。
example :
    let rows : List (Performance Item) := (List.range 14).map fun id =>
      { id, site, item := .specificIge (some id), draw := some 1 }
    ({ base with rows }).extraBundlePoints [] = some [1430] := by decide

-- D014は同日の対象三項目で包括に切り替わる。
example :
    let items : List D014.Item := [.rnpQuant, .smQuant, .ssbQuant]
    let rows : List (Performance Item) := items.zipIdx.map fun (item, id) =>
      { id, site, item := .autoantibody item }
    ({ base with rows, autoantibodyDayConfirmed := true }).extraBundlePoints [] = some [490] := by decide

-- D012項46の異なる三対象。同時併測の採否を固定した後の包括式を検査する。
example :
    let targets := [D012.Target.rubella, .measles, .mumps]
    let rows : List (Performance Item) := targets.zipIdx.map fun (target, id) =>
      { id, site, item := .classTiter target .igg, specimen := some 1 }
    ({ base with rows }).extraBundlePoints [] = some [400] := by decide

private structure SyntheticDay where
  input : Input
  selected : Option (List Nat) := none
  scope : input.Scope selected

local macro "synthetic_scope" : tactic =>
  `(tactic|
    (refine ⟨?_, _, _, _, rfl, rfl, ?_⟩
     · intro row member
       exact (List.all_eq_true (p := fun p : Performance Item => p.item.supported)).mp
         (by decide) row member
     · refine ⟨rfl, ⟨rfl, rfl, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
       · unfold SpecimenJudgment.DailyJudgment.Known
         decide
       all_goals intros; contradiction))

private theorem rawDifferential_scope : (rawDifferential 1).Scope (some [1]) := by synthetic_scope

private theorem mixedTiterDay_scope : mixedTiterDay.Scope none := by synthetic_scope

private theorem cotestedTiterDay_scope : cotestedTiterDay.Scope none := by synthetic_scope

example : breakdownSummary mixedTiterDay none = some ([79, 200], 144, [], 423) := by decide

example : breakdownSummary cotestedTiterDay none = some ([200], 144, [], 344) := by decide

example : breakdownSummary { cotestedTiterDay with selectionKeep := fun id => some (id == 1) }
    none = some ([79], 144, [], 223) := by decide

private theorem classTiterDay_scope : classTiterDay.Scope none := by
  synthetic_scope

private theorem panelDay_scope : panelDay.Scope none := by
  synthetic_scope

private theorem granulocyteDay_scope : granulocyteDay.Scope none := by
  synthetic_scope

private theorem geneticBundleDay_scope : geneticBundleDay.Scope none := by
  synthetic_scope

private theorem tissueDay_scope : tissueDay.Scope none := by
  synthetic_scope

private theorem leukemiaFollowupDay_scope : leukemiaFollowupDay.Scope none := by
  synthetic_scope

private theorem immuneTestingDay_scope : immuneTestingDay.Scope none := by
  synthetic_scope

private theorem flt3Day_scope : flt3Day.Scope none := by
  synthetic_scope

private theorem jak2Day_scope : jak2Day.Scope none := by
  synthetic_scope

private theorem chorionicDay_scope : chorionicDay.Scope none := by
  synthetic_scope

private theorem fertilityDay_scope : fertilityDay.Scope none := by
  synthetic_scope

private theorem individualLabDay_scope : individualLabDay.Scope none := by
  synthetic_scope

private theorem egfrDay_scope : egfrDay.Scope none := by
  synthetic_scope

private theorem bladderDay_scope : bladderDay.Scope none := by
  synthetic_scope

private theorem cancerGeneticsDay_scope : cancerGeneticsDay.Scope none := by
  synthetic_scope

private theorem profilingDay_scope : profilingDay.Scope none := by
  synthetic_scope

private theorem perioperativeDay_scope : perioperativeDay.Scope none := by
  synthetic_scope

private theorem plasmaRasDay_scope : plasmaRasDay.Scope none := by
  synthetic_scope

private theorem lungPanelDay_scope : lungPanelDay.Scope none := by
  synthetic_scope

private theorem retinalDay_scope : retinalDay.Scope none := by
  synthetic_scope

/-- 既存の合成日で、実際に使われた包括成分を prepare の経路から取り出す。 -/
example : ((raw429.confirmDay none).map fun (_, e) => e.bundles.filterMap fun b =>
    match b with
    | .chemistry xs => some (xs.length, b.points)
    | _ => none) = some [(8, 99)] := by decide

example : ((markerDay.confirmDay none).map fun (_, e) => e.bundles.filterMap fun b =>
    match b with
    | .endocrine xs => some (xs.length, b.points)
    | _ => none) = some [(3, 410)] := by decide

example : ((geneticBundleDay.confirmDay none).map fun (_, e) => e.bundles.filterMap fun b =>
    match b with
    | .genetic ctx => match ctx.val.application with
      | .single => none
      | .multiple others => some (others.length + 1, b.points)
    | _ => none) = some [(2, 5820)] := by decide

example : ((multiDivision.confirmDay (some [1, 20, 33])).map
    fun (_, e) => e.bundles.map DailyBundle.points) = some [93, 600, 290] := by decide

-- 3a-4rの合成日から必要性の確認を除くと、項11の79点を返さず保留する。
example :
    let unconfirmed := { mixedTiterDay with viralTreatmentNecessary := fun _ => none }
    unconfirmed.prepare none = none ∧ ¬ unconfirmed.Scope none := by
  have held : ({ mixedTiterDay with viralTreatmentNecessary := fun _ => none }).prepare none =
      none := by rfl
  refine ⟨held, ?_⟩
  rintro ⟨_, prep, execution, day, prepared, _⟩
  rw [held] at prepared
  contradiction

private def repeatedViralTiterDay : Input :=
  viralTiterDay
    [{ id := 1, site, item := .viralTiter .rubella, specimen := some 1 },
     { id := 2, site, item := .viralTiter .rubella, specimen := some 1 },
     { id := 3, site, item := .viralTiter .measles, specimen := some 1 }]

private def viralBundlePoint? : DailyBundle → Option Nat
  | .viral g h => some (DailyBundle.viral g h).points
  | _ => none

-- 三測定を二対象に統合し、日次の158点が区分規則の一意解になる。
example : ∃ raw execution g, ∃ assessed : D012.ViralGroup.Assessed g,
    repeatedViralTiterDay.confirmDay none = some (raw, execution) ∧
    DailyBundle.viral g assessed ∈ execution.bundles ∧
    158 ∈ execution.points ∧ Satisfies D012.viralRules g 158 ∧
    ∀ other, Satisfies D012.viralRules g other → other = 158 := by
  have scope : repeatedViralTiterDay.Scope none := by synthetic_scope
  obtain ⟨raw, execution, computed, certified⟩ :=
    scope_viral_bundle_points repeatedViralTiterDay none scope
  have projected : (repeatedViralTiterDay.confirmDay none).map
      (fun (_, e) => e.bundles.filterMap viralBundlePoint?) = some [158] := by decide
  rw [computed] at projected
  have listed : execution.bundles.filterMap viralBundlePoint? = [158] :=
    Option.some.inj projected
  have member : 158 ∈ execution.bundles.filterMap viralBundlePoint? := by simp [listed]
  obtain ⟨bundle, inDay, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [viralBundlePoint?] at point
  rename_i g assessed
  obtain ⟨p, inExecution, rate, unique⟩ := certified g assessed inDay
  have equal : p = 158 :=
    ((D012.viral_legacy_iff _ _).mp rate).trans point
  subst p
  exact ⟨raw, execution, g, assessed, computed, inDay, inExecution, rate, unique⟩

private def autoantibodyBundlePoint? : DailyBundle → Option Nat
  | .autoantibody g h => some (DailyBundle.autoantibody g h).points
  | _ => none

private def autoantibodyBoundaryDay (n : Nat) : Input :=
  let items := [D014.Item.rnpQuant, .smQuant, .ssbQuant].take n
  { confirmInactive base ["notice/D014/paragraph/1", "notice/D014/paragraph/7/i"] with
    rows := items.zipIdx.map fun (item, id) => { id, site, item := .autoantibody item }
    autoantibodyDayConfirmed := true }

private theorem autoantibody_boundary (c : Input) (p : Nat) (scope : c.Scope none)
    (points : (c.confirmDay none).map
      (fun (_, e) => e.bundles.filterMap autoantibodyBundlePoint?) = some [p]) :
    ∃ raw e, ∃ g : D014.BundleGroup, ∃ h : g.Assessed,
      c.confirmDay none = some (raw, e) ∧ DailyBundle.autoantibody g h ∈ e.bundles ∧
      p ∈ e.points ∧ Satisfies D014.bundleRules g p ∧
      ∀ other, Satisfies D014.bundleRules g other → other = p := by
  obtain ⟨raw, e, output, certified⟩ := scope_autoantibody_bundle_points c none scope
  rw [output] at points
  have listed : e.bundles.filterMap autoantibodyBundlePoint? = [p] := Option.some.inj points
  have member : p ∈ e.bundles.filterMap autoantibodyBundlePoint? := by simp [listed]
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [autoantibodyBundlePoint?] at point
  rename_i g assessed
  obtain ⟨q, paid, rate, unique⟩ := certified g assessed included
  have eq : q = p := ((D014.bundle_iff _ _).mp rate).trans point
  subst q
  exact ⟨raw, e, g, assessed, output, included, paid, rate, unique⟩

-- 1件の個別点数と、2件・3件の両方の包括境界。
example := autoantibody_boundary (autoantibodyBoundaryDay 1) 144 (by synthetic_scope) (by decide)
example := autoantibody_boundary (autoantibodyBoundaryDay 2) 320 (by synthetic_scope) (by decide)
example := autoantibody_boundary (autoantibodyBoundaryDay 3) 490 (by synthetic_scope) (by decide)

example : ({ autoantibodyBoundaryDay 3 with autoantibodyDayConfirmed := false }).prepare none =
    none := by rfl

private def coagulationBoundaryDay (n : Nat) : Input :=
  let items := [D006.Item.pic, .dDimer, .tat, .prothrombinFragment].take n
  { base with rows := items.zipIdx.map fun (item, id) =>
      { id, site, item := .coagulation item, draw := some 1, simultaneous := some id } }

private def coagulationBundlePoint? : DailyBundle → Option Nat
  | .coagulation g h => some (DailyBundle.coagulation g h).points
  | _ => none

private theorem coagulation_boundary (c : Input) (p : Nat) (scope : c.Scope none)
    (points : (c.confirmDay none).map
      (fun (_, e) => e.bundles.filterMap coagulationBundlePoint?) = some [p]) :
    ∃ raw e, ∃ g : D006.DrawGroup, ∃ h : g.Valid,
      c.confirmDay none = some (raw, e) ∧ DailyBundle.coagulation g h ∈ e.bundles ∧
      p ∈ e.points ∧ ∃ r, Satisfies D006.drawRules g r ∧ r.total = p ∧
        ∀ other, Satisfies D006.drawRules g other → other = r := by
  obtain ⟨raw, e, output, certified⟩ := scope_coagulation_bundle_points c none scope
  rw [output] at points
  have listed : e.bundles.filterMap coagulationBundlePoint? = [p] := Option.some.inj points
  have member : p ∈ e.bundles.filterMap coagulationBundlePoint? := by simp [listed]
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [coagulationBundlePoint?] at point
  rename_i g valid
  obtain ⟨q, paid, r, solved, total, unique⟩ := certified g valid included
  have eq : q = p := (total.symm.trans ((D006.draw_satisfies_iff _ _).mp solved).2.2.2).trans point
  rw [eq] at paid total
  exact ⟨raw, e, g, valid, output, included, paid, r, solved, total, unique⟩

example := coagulation_boundary (coagulationBoundaryDay 2) 277 (by synthetic_scope) (by decide)
example := coagulation_boundary (coagulationBoundaryDay 3) 530 (by synthetic_scope) (by decide)
example := coagulation_boundary (coagulationBoundaryDay 4) 530 (by synthetic_scope) (by decide)

example :
    let day : Input := coagulationBoundaryDay 4
    ({ day with rows := day.rows.map fun (row : Performance Item) =>
      if row.id = 3 then { row with simultaneous := none } else row }).prepare none =
        none := by rfl

-- ウを日、イを検体で読むと、別検体の同一ウイルスIgG・IgMをともに採用できる。
private def splitClassTiterDay : Input :=
  { cotestedTiterDay with
    rows := cotestedTiterDay.rows.map fun row =>
      if row.id = 3 then { row with specimen := some 2 } else row
    selectionReading := fun clause =>
      if clause == D012.viralClassChoice.id then some .day else some .specimen
    selectionKeep := fun id => some (id != 1) }

example : breakdownSummary splitClassTiterDay none = some ([200, 200], 144, [], 544) := by decide

private def hepatitisBundlePoint? : DailyBundle → Option Nat
  | .hepatitis g reading assessed => some (DailyBundle.hepatitis g reading assessed).points
  | _ => none

private theorem hepatitis_boundary (c : Input) (selected : Option (List Nat)) (p : Nat)
    (scope : c.Scope selected)
    (points : (c.confirmDay selected).map
      (fun (_, e) => e.bundles.filterMap hepatitisBundlePoint?) = some [p]) :
    ∃ raw e g reading, ∃ assessed : HepatitisCounting.Assessed g reading,
      c.confirmDay selected = some (raw, e) ∧ DailyBundle.hepatitis g reading assessed ∈ e.bundles ∧
      p ∈ e.points ∧ Satisfies D013.splitBundleRules (g.split reading) p ∧
      ∀ other, Satisfies D013.splitBundleRules (g.split reading) other → other = p := by
  obtain ⟨raw, e, output, certified⟩ := scope_hepatitis_bundle_points c selected scope
  rw [output] at points
  have listed : e.bundles.filterMap hepatitisBundlePoint? = [p] := Option.some.inj points
  have member : p ∈ e.bundles.filterMap hepatitisBundlePoint? := by simp [listed]
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [hepatitisBundlePoint?] at point
  rename_i g reading assessed
  obtain ⟨q, paid, rate, unique⟩ := certified g reading assessed included
  have eq : q = p := ((D013.split_bundle_iff _ _).mp rate).trans point
  subst q
  exact ⟨raw, e, g, reading, assessed, output, included, paid, rate, unique⟩

private def hepatitisBoundaryDay (n : Nat) : Input :=
  let items : List D013.Item := [.hbeAntigen, .hbeAntibody, .hcvAntibody, .hbcIgM, .haIgM]
  { base with rows := (items.take n).zipIdx.map fun (item, id) =>
      { id, site, item := .hepatitis item, draw := some 1 } }

private def hepatitisSelectionDay (n : Nat) (reading : HepatitisCountReading) : Input :=
  { base with
    rows := ((generatedGroupsDay.rows.filter fun row => [93, 94, 95].contains row.id).take n)
    hepatitisCountReading := some reading
    hepatitisReactivation := generatedGroupsDay.hepatitisReactivation }

example := hepatitis_boundary (hepatitisBoundaryDay 2) none 196 (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisBoundaryDay 3) none 290 (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisBoundaryDay 4) none 360 (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisBoundaryDay 5) none 425 (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisSelectionDay 3 .retained) (some [93]) 228
  (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisSelectionDay 3 .performed) (some [93]) 290
  (by synthetic_scope) (by decide)
example := hepatitis_boundary (hepatitisSelectionDay 2 .performed) (some [93]) 130
  (by synthetic_scope) (by decide)

-- 二実施・一採用の成功日で、旧規則の実施群の解と日次の点数を比較する。
example :
    ((hepatitisSelectionDay 2 .performed).confirmDay (some [93])).map (fun (_, e) =>
      e.bundles.filterMap fun
        | .hepatitis g .performed assessed =>
          some (g.performedGroup.count, g.retainedGroup.count,
            SpecimenTests.groupedBase .hepatitis g.performedGroup.count g.performedGroup.standardSum,
            (DailyBundle.hepatitis g .performed assessed).points)
        | _ => none) = some [(2, 1, 276, 130)] := by decide

example :
    let day : Input := hepatitisSelectionDay 2 .performed
    ({ day with hepatitisCountReading := none }).prepare (some [93]) = none ∧
    ({ day with hepatitisReactivation := fun _ => none }).prepare (some [93]) = none ∧
    ({ day with rows := day.rows.map fun (row : Performance Item) => { row with draw := none } }).prepare (some [93]) =
      none ∧
    ({ day with rows := day.rows.map fun (row : Performance Item) =>
      if row.id = 93 then { row with simultaneous := none } else row }).prepare (some [93]) =
      none := by decide

private def reactivationScreenDay : Input :=
  let items : List D013.Item := [.hbsAntigen, .hbsAntibody, .hbcAntibody]
  { base with
    rows := items.zipIdx.map fun (item, id) =>
      { id, site, item := .hepatitis item, draw := some 1, simultaneous := some 1 }
    hepatitisReactivation := fun _ => some true
    hepatitisScreenSurveyConfirmed := fun _ => some true
    hepatitisScreenClaims := some ⟨⟨⟨site.patient, none, Period.through site.date⟩, []⟩, by simp⟩ }

example := hepatitis_boundary reactivationScreenDay none 290 (by synthetic_scope) (by decide)

example :
    let day := reactivationScreenDay
    let outsideScreening : Input := { day with
      hepatitisReactivation := fun _ => some false
      hepatitisScreenSurveyConfirmed := fun _ => none
      hepatitisScreenClaims := none }
    (outsideScreening.withoutAdditions none).map Breakdown.execution = some [290] ∧
    ({ day with hepatitisReactivation := fun _ => none }).prepare none = none ∧
    ({ day with hepatitisScreenSurveyConfirmed := fun _ => none }).prepare none = none ∧
    ({ day with hepatitisScreenClaims := none }).prepare none = none := by decide

example :
    let day := reactivationScreenDay
    let priorSite : Site := { site with institution := 10, date := ⟨⟨2026, 8⟩, ⟨0, by decide⟩⟩ }
    let prior : Sanri.History.Claim D013.Item := ⟨99, priorSite, .hbcAntibody, none⟩
    let history : ClaimHistory D013.Item :=
      ⟨⟨⟨site.patient, none, Period.through site.date⟩, [prior]⟩, by simp⟩
    let limitedHistory : ClaimHistory D013.Item := ⟨⟨site.monthScope, []⟩, by simp⟩
    ({ day with hepatitisScreenClaims := some history }).prepare none = none ∧
    ({ day with hepatitisScreenClaims := some limitedHistory }).prepare none = none ∧
    ({ day with rows := day.rows.map fun (row : Performance Item) =>
      if row.id == 0 then { row with simultaneous := some 2 } else row }).prepare none = none :=
  by decide

private def mixedCollectionDay (reading : SpecimenCollection.D400Reading) : Input :=
  { mixedRawDay with
    collections := [{ item := .venousBlood, ageYears := 40 }, { item := .otherBlood, ageYears := 40 }]
    d400Reading := some reading }

example :
    let selected := some [20, 33, 70]
    total (mixedCollectionDay .perItem) selected = some 1714 ∧
    total (mixedCollectionDay (.perDivision .venous)) selected = some 1708 ∧
    total (mixedCollectionDay (.perDivision .other)) selected = some 1674 := by decide

example := determines_with_bundle_points (mixedCollectionDay .perItem) (some [20, 33, 70])
  (by synthetic_scope)

private def classBundlePoint? : DailyBundle → Option Nat
  | .classTiter g cotests assessed => some (DailyBundle.classTiter g cotests assessed).points
  | _ => none

private theorem class_boundary (c : Input) (p : Nat) (scope : c.Scope none)
    (points : (c.confirmDay none).map (fun (_, e) => (e.bundles.filterMap classBundlePoint?).contains p) =
      some true) :
    ∃ raw e g cotests, ∃ assessed : D012.ClassGroup.SplitAssessed g cotests,
      c.confirmDay none = some (raw, e) ∧ DailyBundle.classTiter g cotests assessed ∈ e.bundles ∧
      p ∈ e.points ∧ Satisfies D012.classGroupRules g p ∧
      ∀ other, Satisfies D012.classGroupRules g other → other = p := by
  obtain ⟨raw, e, output, certified⟩ := scope_class_titer_bundle_points c none scope
  rw [output] at points
  have member := List.contains_iff_mem.mp (Option.some.inj points)
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [classBundlePoint?] at point
  rename_i g cotests assessed
  obtain ⟨q, paid, rate, unique⟩ := certified g cotests assessed included
  have eq : q = p := ((D012.class_group_legacy_iff _ _).mp rate).trans point
  subst q
  exact ⟨raw, e, g, cotests, assessed, output, included, paid, rate, unique⟩

private def classBoundaryDay (n : Nat) : Input :=
  let targets := [D012.Target.rubella, .measles, .mumps].take n
  viralTiterDay (targets.zipIdx.map fun (target, id) =>
    { id, site, item := .classTiter target .igg, specimen := some 1 })

example := class_boundary cotestedTiterDay 200 cotestedTiterDay_scope (by decide)
example := class_boundary splitClassTiterDay 200 (by synthetic_scope) (by decide)
example : (splitClassTiterDay.confirmDay none).map
    (fun (_, e) => e.bundles.filterMap classBundlePoint?) = some [200, 200] := by decide
example := class_boundary (classBoundaryDay 1) 200 (by synthetic_scope) (by decide)
example := class_boundary (classBoundaryDay 2) 400 (by synthetic_scope) (by decide)
example := class_boundary (classBoundaryDay 3) 400 (by synthetic_scope) (by decide)

example : ({ cotestedTiterDay with selectionReading := fun _ => none }).prepare none = none ∧
    ({ cotestedTiterDay with selectionKeep := fun _ => none }).prepare none = none := by decide

-- ウの候補群をイにも使うと、分割日の採用済みIgG・IgMはイを満たさない。
example :
    (do
      let choices ← splitClassTiterDay.directedChoices
      let ctx ← splitClassTiterDay.rows[1]?.bind Item.titerContext
      let groups := splitClassTiterDay.classCotests choices ctx
      return (decide (D012.ClassCotests.Assessed ctx groups),
        decide (D012.ClassCotests.Assessed ctx ⟨groups.viral, groups.viral⟩))) =
      some (true, false) := by decide

private def panelBundlePoint? : DailyBundle → Option Nat
  | .panel draw xs assessed => some (DailyBundle.panel draw xs assessed).points
  | _ => none

private theorem panel_boundary (c : Input) (p : Nat) (scope : c.Scope none)
    (points : (c.confirmDay none).map (fun (_, e) => e.bundles.filterMap panelBundlePoint?) =
      some [p]) :
    ∃ raw e draw xs, ∃ assessed : D006PlasmaPanel.Draw.Assesses draw xs,
      c.confirmDay none = some (raw, e) ∧ DailyBundle.panel draw xs assessed ∈ e.bundles ∧
      p ∈ e.points ∧ ∃ r, Satisfies D006PlasmaPanel.bundleRules xs r ∧ r.total = p ∧
      ∀ other, Satisfies D006PlasmaPanel.bundleRules xs other → other = r := by
  obtain ⟨raw, e, output, certified⟩ := scope_plasma_panel_bundle_points c none scope
  rw [output] at points
  have listed : e.bundles.filterMap panelBundlePoint? = [p] := Option.some.inj points
  have member : p ∈ e.bundles.filterMap panelBundlePoint? := by simp [listed]
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [panelBundlePoint?] at point
  rename_i draw xs assessed
  obtain ⟨q, paid, r, solved, total, unique⟩ := certified draw xs assessed included
  have eq : q = p := total.symm.trans
    ((congrArg D006PlasmaPanel.DrawPoints.total ((D006PlasmaPanel.bundle_iff _ _).mp solved)).trans point)
  rw [eq] at paid total
  exact ⟨raw, e, draw, xs, assessed, output, included, paid, r, solved, total, unique⟩

example := panel_boundary (syntheticPanelDay [.colorectalHer2]) 2500 (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.colorectalHer2, .braf]) 4000 (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.colorectalHer2, .braf, .microsatellite]) 6000
  (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.colorectalHer2, .braf, .microsatellite, .ras]) 8000
  (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.metEx14]) 5000 (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.metEx14, .ntrk]) 8000 (by synthetic_scope) (by decide)
example := panel_boundary (syntheticPanelDay [.metEx14, .ntrk, .lungHer2]) 12000
  (by synthetic_scope) (by decide)

example : ({ panelDay with plasmaDrawCoverage := fun _ => none }).prepare none = none ∧
    ({ panelDay with plasmaDrawCoverage := fun _ => some [] }).prepare none = none := by decide

example : ({ markerDay with markerAssessment := fun _ => none }).prepare none = none ∧
    ({ markerDay with markerAssessment := fun _ => some ⟨false, false⟩ }).prepare none = none ∧
    ({ markerDay with markerEpisode := fun _ => none }).prepare none = none ∧
    ({ markerDay with markerPlannedManagement := fun _ => none }).prepare none = none ∧
    ({ markerDay with markerPlannedManagement := fun _ => some true }).prepare none = none := by decide

-- 確認済み履歴があっても、診断期又は暦月の算定記録があればこの経路は成立しない。
example :
    let withClaim := fun (kind : D009.ClaimKind) => { markerDay with
      markerEpisode := fun p => some ⟨Period.day p.site.date,
        ⟨⟨⟨p.site.patient, none, Period.month p.site.date.month⟩,
          [{ id := 99, site := p.site, item := kind }]⟩, by simp⟩⟩ }
    (withClaim .diagnosticEpisode).prepare none = none ∧
      (withClaim .management).prepare none = none := by decide

private def markerBundlePoint? : DailyBundle → Option Nat
  | .marker g eligible => some (DailyBundle.marker g eligible).points
  | _ => none

example : ∃ raw e g, ∃ eligible : D009.Bundle.Eligible g,
    markerDay.confirmDay none = some (raw, e) ∧ DailyBundle.marker g eligible ∈ e.bundles ∧
    230 ∈ e.points ∧ Satisfies D009.bundleRules g.items 230 ∧
    ∀ other, Satisfies D009.bundleRules g.items other → other = 230 := by
  obtain ⟨raw, e, output, certified⟩ :=
    scope_marker_bundle_points markerDay none additional_division_scopes.1
  have points : (markerDay.confirmDay none).map
      (fun (_, e) => e.bundles.filterMap markerBundlePoint?) = some [230] := by decide
  rw [output] at points
  have listed : e.bundles.filterMap markerBundlePoint? = [230] := Option.some.inj points
  have member : 230 ∈ e.bundles.filterMap markerBundlePoint? := by simp [listed]
  obtain ⟨bundle, included, point⟩ := List.mem_filterMap.mp member
  cases bundle <;> simp [markerBundlePoint?] at point
  rename_i g eligible
  obtain ⟨q, paid, rate, unique⟩ := certified g eligible included
  have eq : q = 230 := ((D009.bundle_iff _ _).mp rate).trans point
  subst q
  exact ⟨raw, e, g, eligible, output, included, paid, rate, unique⟩

private def coverageDays : List SyntheticDay :=
  [⟨rawDifferential 1, some [1], rawDifferential_scope⟩,
   ⟨microscopyAndPuncture, none, early_division_scopes.1⟩,
   ⟨flowDay, some [5], early_division_scopes.2.1⟩,
   ⟨sensitivityDay, none, early_division_scopes.2.2⟩,
   ⟨registeredGroupsDay 99, some [20, 33, 70, 90, 91, 93], additional_division_scopes.2⟩,
   ⟨markerDay, none, additional_division_scopes.1⟩,
   ⟨immunologyDay, none, immunology_day_scope⟩,
   ⟨organismDay, none, organism_day_scope⟩,
   ⟨classTiterDay, none, classTiterDay_scope⟩,
   ⟨mixedTiterDay, none, mixedTiterDay_scope⟩,
   ⟨cotestedTiterDay, none, cotestedTiterDay_scope⟩,
   ⟨panelDay, none, panelDay_scope⟩,
   ⟨granulocyteDay, none, granulocyteDay_scope⟩,
   ⟨geneticBundleDay, none, geneticBundleDay_scope⟩,
   ⟨tissueDay, none, tissueDay_scope⟩,
   ⟨leukemiaFollowupDay, none, leukemiaFollowupDay_scope⟩,
   ⟨immuneTestingDay, none, immuneTestingDay_scope⟩,
   ⟨flt3Day, none, flt3Day_scope⟩,
   ⟨jak2Day, none, jak2Day_scope⟩,
   ⟨chorionicDay, none, chorionicDay_scope⟩,
   ⟨fertilityDay, none, fertilityDay_scope⟩,
   ⟨individualLabDay, none, individualLabDay_scope⟩,
   ⟨egfrDay, none, egfrDay_scope⟩,
   ⟨bladderDay, none, bladderDay_scope⟩,
   ⟨cancerGeneticsDay, none, cancerGeneticsDay_scope⟩,
   ⟨profilingDay, none, profilingDay_scope⟩,
   ⟨perioperativeDay, none, perioperativeDay_scope⟩,
   ⟨plasmaRasDay, none, plasmaRasDay_scope⟩,
   ⟨lungPanelDay, none, lungPanelDay_scope⟩,
   ⟨retinalDay, none, retinalDay_scope⟩]

theorem coverage_days_determine :
    ∀ fixture ∈ coverageDays,
      ∃ r, fixture.input.Permits fixture.selected r ∧
        ∀ other, fixture.input.Permits fixture.selected other → other = r :=
  fun fixture _ => determines fixture.input fixture.selected fixture.scope

private def Item.constructorName : Item → String
  | .urine _ => "urine"
  | .specialUrine _ => "specialUrine"
  | .sediment _ => "sediment"
  | .fecal _ => "fecal"
  | .punctureFluid _ => "punctureFluid"
  | .tumorTissue _ => "tumorTissue"
  | .morphology _ => "morphology"
  | .chemistry _ => "chemistry"
  | .ketone _ => "ketone"
  | .coagulation _ => "coagulation"
  | .endocrine _ => "endocrine"
  | .geneticDisease _ => "geneticDisease"
  | .alpPag => "alpPag"
  | .tumorMarker _ => "tumorMarker"
  | .rhFactor _ => "rhFactor"
  | .hepatitis _ => "hepatitis"
  | .specificIge _ => "specificIge"
  | .viralTiter _ => "viralTiter"
  | .classTiter _ _ => "classTiter"
  | .autoantibody _ => "autoantibody"
  | .individual _ => "individual"
  | .other _ => "other"

example (key : SpecimenSelectionInventory.ItemKey) : (Item.other key).supported = false := rfl

private def coverageRows : List (Performance Item) :=
  coverageDays.flatMap (·.input.rows)

example : (coverageRows.map (·.item.constructorName)).eraseDups.isPerm
    ["urine", "specialUrine", "sediment", "fecal", "punctureFluid", "tumorTissue", "morphology",
      "chemistry", "ketone", "coagulation", "endocrine", "geneticDisease", "alpPag", "tumorMarker",
      "rhFactor", "hepatitis", "specificIge", "viralTiter", "classTiter", "autoantibody",
      "individual"] = true := by decide

example : (coverageRows.map (·.item.division)).eraseDups.isPerm
    (["D000", "D001", "D002", "D002-2", "D003", "D004", "D004-2", "D004-3", "D005", "D006",
      "D007", "D008", "D009", "D010", "D011", "D012", "D013", "D014", "D015", "D016",
      "D017", "D018", "D019", "D019-2", "D020", "D021", "D022", "D023", "D023-2"] ++
      ((List.range 30).map (· + 2)).map (divisionName 6)) = true := by decide

private def bundleWitness (entry : BundleEntry) (day : Input) : Bool :=
  day.rows.any fun row =>
    entry.accepts row.item && Input.needsBundle row &&
      (day.bundleAssignment row).any (·.route == entry.route)

theorem bundle_inventory_has_witnesses :
    bundleInventory.all (fun entry => coverageDays.any (fun day => bundleWitness entry day.input)) =
      true := by decide

example : tissueGroup.simple.length = 1 ∧ tissueGroup.complex.length = 1 ∧
    (geneticBundleDay.geneticAssessments.map (List.map Individual.points)) = some [5820] := by decide

example :
    let both := { mixedTiterDay with selectionReading := fun _ => none }
    (both.prepare none).isNone := by decide

example :
    let both := { cotestedTiterDay with selectionKeep := fun _ => none }
    (both.prepare none).isNone := by decide

end

end Sanri.MedicalFee.SpecimenRawDay
