import Sanri.SpecimenNoticeGeneral8
import Sanri.D003

namespace Sanri.MedicalFee.SpecimenGeneral8Connections

open Sanri.Logic Sanri.History Sanri.SpecimenNoticeGeneral8

inductive Family where
  | fecalHemoglobin | urineHcg | nonUrineHcg
  deriving DecidableEq

def Family.division : Family → String
  | .fecalHemoglobin => "D003"
  | .urineHcg => "D001"
  | .nonUrineHcg => "D008"

inductive FecalMethod where
  | qualitative | quantitative
  deriving DecidableEq

def FecalMethod.documentedMethod : FecalMethod → D003.HemoglobinMethod
  | .qualitative => .immunochromatography
  | .quantitative => .quantitativeGoldColloid

def FecalMethod.item : FecalMethod → UrineFecalTests.Fecal
  | .qualitative => .hemoglobinQualitative
  | .quantitative => .hemoglobin

def modeHcgItem : Mode → D008.Item
  | .qualitative => .hcgQualitative
  | .semiquantitative => .hcgSemiquantitative
  | .quantitative => .hcgQuantitative

def Family.Method : Family → Type
  | .fecalHemoglobin => FecalMethod
  | .urineHcg | .nonUrineHcg => Mode

def Family.mode : (family : Family) → family.Method → Mode
  | .fecalHemoglobin, .qualitative => .qualitative
  | .fecalHemoglobin, .quantitative => .quantitative
  | .urineHcg, method | .nonUrineHcg, method => method

/-- 同一検体で併施したと確認した一族の実施IDと検査方式。 -/
structure ConfirmedGroup (family : Family) where
  specimen : Nat
  examinations : List (Nat × family.Method)

def ConfirmedGroup.tests {family : Family} (g : ConfirmedGroup family) : List Test :=
  g.examinations.map fun (id, method) => ⟨id, g.specimen, family.division, family.mode method⟩

def ConfirmedGroup.Permits {family : Family} (g : ConfirmedGroup family)
    (billed : Nat → Prop) : Prop :=
  qualitativeQuantitativeRule.holds g.tests (billed ∘ Test.occurrence)

private theorem sameGroup_of_members {family : Family} {g : ConfirmedGroup family}
    {a b : Test} (ha : a ∈ g.tests) (hb : b ∈ g.tests) : sameGroup a b := by
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨⟨_, _⟩, _, rfl⟩ := List.mem_map.mp hb
  exact ⟨rfl, rfl⟩

theorem permits_main {family : Family} {g : ConfirmedGroup family} (billed : Nat → Prop)
    (main : Test) (member : main ∈ g.tests)
    (onlyMain : ∀ test ∈ g.tests, billed test.occurrence ↔ test = main) :
    g.Permits billed :=
  fun _ ha _ _ _ _ =>
    ⟨main, member, sameGroup_of_members ha member, fun test ht _ => onlyMain test ht⟩

theorem excludes_both {family : Family} {g : ConfirmedGroup family} {billed : Nat → Prop}
    (h : g.Permits billed) {a b : Test} (ha : a ∈ g.tests) (hb : b ∈ g.tests)
    (different : a.mode ≠ b.mode) : ¬ (billed a.occurrence ∧ billed b.occurrence) := by
  rintro ⟨ba, bb⟩
  obtain ⟨main, _, _, selected⟩ := h a ha b hb (sameGroup_of_members ha hb) different
  have ea := (selected a ha (sameGroup_of_members ha ha)).mp ba
  have eb := (selected b hb (sameGroup_of_members ha hb)).mp bb
  exact different (congrArg Test.mode (ea.trans eb.symm))

theorem fecal_item_of_method (c : D003.Context) (points : Nat)
    (hemoglobin : D003.HemoglobinItem c.performance.item)
    (qualitative : D003.qualitativeRule.holds c points)
    (quantitative : D003.quantitativeRule.holds c points) (method : FecalMethod)
    (identified : c.hemoglobinMethod = some method.documentedMethod) :
    c.performance.item = method.item := by
  cases method
  · exact (qualitative hemoglobin).2 identified
  · exact quantitative hemoglobin identified

theorem permits_selected_id {family : Family} {g : ConfirmedGroup family}
    (unique : (g.examinations.map Prod.fst).Nodup)
    {id : Nat} (member : id ∈ g.examinations.map Prod.fst)
    (keep : Nat → Prop)
    (selection : ∀ other ∈ g.examinations.map Prod.fst, keep other ↔ other = id) :
    g.Permits keep := by
  obtain ⟨⟨_, method⟩, present, rfl⟩ := List.mem_map.mp member
  apply permits_main _ ⟨_, g.specimen, _, family.mode method⟩ (List.mem_map_of_mem present)
  intro test ht
  obtain ⟨⟨other, otherMethod⟩, inside, rfl⟩ := List.mem_map.mp ht
  rw [selection other (List.mem_map_of_mem inside)]
  constructor
  · intro eq
    obtain ⟨i, hi, atI⟩ := List.mem_iff_getElem.mp inside
    obtain ⟨j, hj, atJ⟩ := List.mem_iff_getElem.mp present
    have same : i = j := (unique.getElem_inj
      (hi := by simpa using hi) (hj := by simpa using hj)).mp
      (by simpa [List.getElem_map, atI, atJ] using eq)
    subst j
    rw [atI] at atJ
    cases atJ
    rfl
  · exact congrArg Test.occurrence

/-- D008で算定する一つの検査と同じ併施調査から、採用対象を含む通則8群へ射影する。
通則8群の主検査がD008側の採用対象と同じ場合の包含。 -/
theorem nonUrine_hcg_of_choice (c : D008.Context) (s : D008.Survey)
    (sample : D008.Sample) (_nonUrine : sample ≠ .urine) (_sampleConfirmed : c.sample = some sample)
    (method : Mode) (item : c.performance.item = modeHcgItem method)
    (survey : c.together = some s) (choice : D008.hcgChoiceRule.holds c ())
    (active : 1 < s.kindCount (D008.endocrineGroup
      [.hcgBeta, .hcgQualitative, .hcgQuantitative, .hcgSemiquantitative]))
    (g : ConfirmedGroup .nonUrineHcg)
    (main : (c.performance.id, method) ∈ g.examinations)
    (unique : ∀ a ∈ g.examinations, ∀ b ∈ g.examinations, a.1 = b.1 → a = b)
    (included : ∀ (id : Nat) (m : Mode), (id, m) ∈ g.examinations →
      ∃ p ∈ s.performed, p.id = id ∧ p.item = .endocrine (modeHcgItem m) sample) :
    g.Permits (· ∈ s.charged) := by
  have applicable : c.performance.item ∈
      [D008.Item.hcgBeta, .hcgQualitative, .hcgQuantitative, .hcgSemiquantitative] := by
    rw [item]
    cases method <;> decide
  obtain ⟨actual, evidence, _, valid⟩ := choice applicable
  have eq := Option.some.inj (survey.symm.trans evidence)
  subst actual
  have selected := valid.resolve_left (show ¬ s.kindCount _ ≤ 1 from Nat.not_le.mpr active)
  let principal : Test := ⟨c.performance.id, g.specimen, "D008", method⟩
  apply permits_main _ principal (List.mem_map_of_mem main)
  intro test ht
  obtain ⟨⟨id, m⟩, inside, rfl⟩ := List.mem_map.mp ht
  obtain ⟨p, hp, pid, kind⟩ := included id m inside
  have recognized : D008.endocrineGroup
      [.hcgBeta, .hcgQualitative, .hcgQuantitative, .hcgSemiquantitative] p.item = true := by
    rw [kind]
    cases m <;> rfl
  constructor
  · intro billed
    have same := (selected.2 p hp recognized) (pid ▸ billed)
    have samePair := unique _ inside _ main (pid.symm.trans same)
    rw [samePair]
    rfl
  · intro eq
    exact (congrArg Test.occurrence eq).symm ▸ selected.1

theorem urine_hcg_pair_excludes_both (specimen first second : Nat) (a b : Mode)
    (different : a ≠ b) {keep : Nat → Prop}
    (h : (⟨specimen, [(first, a), (second, b)]⟩ :
      ConfirmedGroup .urineHcg).Permits keep) : ¬ (keep first ∧ keep second) :=
  excludes_both h (a := ⟨first, specimen, "D001", a⟩) (b := ⟨second, specimen, "D001", b⟩)
    (List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self) different

theorem fecal_pair_excludes_both (specimen first second : Nat) {keep : Nat → Prop}
    (h : (⟨specimen, [(first, .qualitative), (second, .quantitative)]⟩ :
      ConfirmedGroup .fecalHemoglobin).Permits keep) : ¬ (keep first ∧ keep second) :=
  excludes_both h (a := ⟨first, specimen, "D003", .qualitative⟩)
    (b := ⟨second, specimen, "D003", .quantitative⟩)
    (List.mem_cons_self) (List.mem_cons_of_mem _ List.mem_cons_self) (show Mode.qualitative ≠ .quantitative by decide)

/-- HCG-βの実施ID 3 は三方式への射影の外。
二方式が発動しても、その主検査とHCG-βの両方を採用できる反例。 -/
theorem hcg_beta_pair_is_unconstrained :
    let g : ConfirmedGroup .nonUrineHcg := ⟨0, [(1, .qualitative), (2, .quantitative)]⟩
    let billed := fun id : Nat => id = 1 ∨ id = 3
    g.Permits billed ∧ billed 1 ∧ billed 3 ∧ ¬ billed 2 := by
  dsimp only
  refine ⟨permits_selected_id (id := 1) (by decide) (by decide) _ ?_, by decide⟩
  intro id member
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> decide

end Sanri.MedicalFee.SpecimenGeneral8Connections
