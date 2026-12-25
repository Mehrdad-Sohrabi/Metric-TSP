import Reservations.PathReleased
import Reservations.PathLocalMenus

/-! # Actual kept labels and tests for the selected independent set -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

def Internal (J : Finset (Piece n)) (e : Label n) :=
  ∃ U ∈ J, ∃ V ∈ J, U ≠ V ∧ e ∈ betweenEdges U V

structure BlockKit (q : Schedule R R.children) (J : Finset (Piece n)) (G : Edges n)
    (K : Kit n) : Prop where
  clean : Clean K
  odd : OddAfter G K
  location : ∀ e ∈ K.1, Internal J e
  witness : ∀ t ∈ K.2, t.shore ∈ J ∧ t.shore ∈ q.ordinary
  connect : ∀ A : Piece n, Passed A K → Whole A J → ∀ U ∈ J, ∀ V ∈ J, See A U = See A V

namespace OnTree
variable {q} (h : q.OnTree H J l)
include h
theorem internal (he : e ∈ H) : Internal J (l e) := by
  obtain ⟨U,hu,V,hv,ha,_,hl⟩ := h.occurrence he
  exact ⟨U,hu,V,hv,ha.ne,hl⟩

theorem plain (G : Edges n) : q.BlockKit J G (copies H l,0) := by
  have a : ∀ i ∈ copies H l, ∃ e ∈ H, l e = i := fun _ hi => mem_copies.mp hi
  refine ⟨clean_no_test ?_,no_test _ _,?_,by simp,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := a _ hi
    exact h.safe he
  · intro i hi
    obtain ⟨e,he,rfl⟩ := a _ hi
    exact h.internal he
  exact fun _ hp ha => h.regular ha fun e he => hp.1 _ (mem_copies.mpr ⟨e,he,rfl⟩)

end OnTree

namespace BlockChoice.Release
variable {q} {a : q.BlockChoice H J ok} (z : a.Release)
   (l : Label q.final.card → Label n)

def rule (U : Piece n) : Rule n :=
  ⟨U,offers U ((q.neighbors U).erase (a.before U)),l (z.take U)⟩

def kit : Kit n := (copies z.left l,a.selected.val.map (z.rule l))

theorem rule_mem {r} : r ∈ (z.kit l).2 ↔ ∃ U ∈ a.selected, z.rule l U = r := by
  simp only [kit,Multiset.mem_map,mem_val]

theorem edge_mem {i} : i ∈ (z.kit l).1 ↔ ∃ e ∈ z.left, l e = i := mem_copies

variable {l} (tree : q.OnTree H J l)
include tree

theorem backup (hu : U ∈ a.selected) : (z.rule l U).backup ∈ (z.rule l U).menu := by
  have h := a.system.interior U hu
  have ha : a.after U ∈ J := (mem_erase.mp h.right.1).2
  have hm : a.after U ∈ q.neighbors U := mem_filter.mpr ⟨q.blocks.sub _ tree.member ha,h.right.2⟩
  exact mem_offers.mpr ⟨_,mem_erase.mpr ⟨h.different.symm,hm⟩,
    tree.label_pair (z.link _ hu).1 (z.link _ hu).2⟩

theorem valid (hj : J ∈ q.cyclic) (par : ∀ U ∈ a.selected, Even (crossings U G)) :
    q.BlockKit J G (z.kit l) := by
  refine ⟨⟨?_,?_⟩,?_,?_,?_,?_⟩
  · intro i hi
    obtain ⟨e,he,rfl⟩ := (z.edge_mem l).mp hi
    exact tree.safe (z.kept he)
  · intro r hr
    obtain ⟨U,hu,rfl⟩ := (z.rule_mem l).mp hr
    exact tree.safe (z.link U hu).1
  · intro r hr
    obtain ⟨U,hu,rfl⟩ := (z.rule_mem l).mp hr
    change Odd (crossings U (G + copies z.left l))
    rw [crossed,z.crossings_one tree hu]
    exact (par _ hu).add_odd odd_one
  · intro i hi
    obtain ⟨e,he,rfl⟩ := (z.edge_mem l).mp hi
    exact tree.internal (z.kept he)
  · intro r hr
    obtain ⟨U,hu,rfl⟩ := (z.rule_mem l).mp hr
    exact ⟨a.member hu,(a.eligible _ hu).1⟩
  intro A hp ha
  apply a.joins hj tree.forest (See A)
  constructor
  · intro U _ V _ edge hu hv
    obtain ⟨e,he,hm⟩ := OnTree.realizes edge
    exact tree.agree ha e he hm (hp.1 _ ((z.edge_mem l).mpr ⟨_,z.keep he hm hu hv,rfl⟩))
  intro U hu
  have hh := hp.2 _ ((z.rule_mem l).mpr ⟨U,hu,rfl⟩)
  obtain ⟨i,he,hc⟩ := Rule.obtains _ hh (z.backup tree hu)
  obtain ⟨V,hv,hV,hadj,h⟩ := q.see_offer tree.member (a.member hu) (a.eligible _ hu).1 ha
    ((q.neighbors U).erase (a.before U)) (erase_subset _ _) he hc
  exact ⟨V,hV,hadj,(mem_erase.mp hv).1,h⟩

theorem fee (hu : U ∈ a.selected) :
    Rule.fee c x (z.rule l U) = c (l (z.take U))*(1-q.testCredit U (a.before U)) := by
  have hi := a.system.interior U hu
  have hb : a.before U ∈ J := (mem_erase.mp hi.flip.right.1).2
  have hm : a.before U ∈ q.neighbors U :=
    mem_filter.mpr ⟨q.blocks.sub _ tree.member hb,hi.flip.right.2⟩
  exact congrArg (c (l (z.take U)) * ·) (q.test_fee (q.blocks.sub _ tree.member hi.inside) hm)

theorem paid (high : ∀ i, c i ≤ w i) :
    Charge w c x (z.kit l) + R.price*a.credit ≤ ∑ e ∈ H, w (l e) := by
  rw [kit,charge_indexed,z.sum_split (fun i => w (l i)),add_assoc]
  refine add_le_add le_rfl ?_
  rw [BlockChoice.credit,mul_sum,← sum_add_distrib]
  apply sum_le_sum
  intro U hu
  rw [z.fee tree hu]
  linarith only [high (l (z.take U)),mul_le_mul_of_nonneg_right (tree.valid (z.link _ hu).1)
    (a.positive _ hu).le]

end BlockChoice.Release

end Reservations.Bands.Region.Schedule
