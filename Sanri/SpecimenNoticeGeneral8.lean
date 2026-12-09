import Sanri.Logic

/-!
# 検査通知の第3部通則8

定性・半定量・定量の併施を扱う。入力の一覧は併せて行ったと確認した
検査に限る。検体と告示区分は確認済み入力とし、結果は所定点数の
採否だけを表す。原文は対象物質の同一性を明記しない。同じ検査の方式違いに
当たるかの判断は入力の確認に委ね、この定義では検査しない。スクリーニング検査とその他の検査の一連は未形式化。
区分別規則への射影は SpecimenGeneral8Connections に置く。
-/

namespace Sanri.SpecimenNoticeGeneral8
open Sanri.Logic

inductive Mode where
  | qualitative | semiquantitative | quantitative
  deriving DecidableEq

structure Test where
  occurrence : Nat
  specimen : Nat
  division : String
  mode : Mode
  deriving DecidableEq

def sameGroup (first second : Test) : Prop :=
  first.specimen = second.specimen ∧ first.division = second.division

instance (first second : Test) : Decidable (sameGroup first second) :=
  inferInstanceAs (Decidable (first.specimen = second.specimen ∧ first.division = second.division))

/-- 同一検体・同一区分で異なる方式が併施された群から主検査を一つ選ぶ。
異なる区分や検体の採否に、この群の選択は及ばない。 -/
def qualitativeQuantitativeRule : Rule (List Test) (Test → Prop) where
  id := "notice/ch2-part3/general/8"
  source := {
    kind := .notification
    identifier := "保医発0305第6号・別添1"
    edition := "令和8年度改定・2026-10-07訂正後"
    location := "PDF 327頁、第2章第3部通則8"
    verification := .checkedAgainstSource
    url := some "https://www.mhlw.go.jp/content/12400000/001757385.pdf"
  }
  holds tests billed :=
    ∀ first ∈ tests, ∀ second ∈ tests,
      sameGroup first second → first.mode ≠ second.mode →
        ∃ main ∈ tests, sameGroup first main ∧
          ∀ test ∈ tests, sameGroup first test → (billed test ↔ test = main)

private def first : Test := ⟨0, 0, "synthetic-1", .qualitative⟩
private def second : Test := ⟨1, 0, "synthetic-1", .quantitative⟩
private def anotherDivision : Test := { second with division := "synthetic-2" }
private def anotherSpecimen : Test := { second with specimen := 1 }

private theorem permits_either_main (main : Test) (member : main ∈ [first, second]) :
    qualitativeQuantitativeRule.holds [first, second] (· = main) := by
  intro a ha _ _ _ _
  refine ⟨main, member, ?_, fun _ _ _ => Iff.rfl⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl <;> rcases member with rfl | rfl <;> decide

theorem selection_is_nonvacuous :
    qualitativeQuantitativeRule.holds [first, second] (· = first) ∧
    qualitativeQuantitativeRule.holds [first, second] (· = second) ∧
    ¬ qualitativeQuantitativeRule.holds [first, second] (fun _ => True) := by
  refine ⟨permits_either_main first (by simp), permits_either_main second (by simp), ?_⟩
  intro h
  obtain ⟨main, _, _, onlyMain⟩ := h first (by simp) second (by simp) (by decide) (by decide)
  have hfirst := (onlyMain first (by simp) (by decide)).mp trivial
  have hsecond := (onlyMain second (by simp) (by decide)).mp trivial
  exact (by decide : first ≠ second) (hfirst.trans hsecond.symm)

theorem different_divisions_may_both_be_billed :
    qualitativeQuantitativeRule.holds [first, anotherDivision] (fun _ => True) := by
  intro a ha b hb hg hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact False.elim (hd rfl) | exact False.elim ((by decide : ¬ sameGroup _ _) hg)

theorem different_specimens_may_both_be_billed :
    qualitativeQuantitativeRule.holds [first, anotherSpecimen] (fun _ => True) := by
  intro a ha b hb hg hd
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    first | exact False.elim (hd rfl) | exact False.elim ((by decide : ¬ sameGroup _ _) hg)

end Sanri.SpecimenNoticeGeneral8
