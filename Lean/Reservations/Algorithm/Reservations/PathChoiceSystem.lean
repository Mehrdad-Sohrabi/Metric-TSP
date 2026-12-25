import Reservations.PathTrialEdges

/-! # Simultaneous choice in a block, conditional on incoming parity -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

variable (H : Labels q.final.card) (J : Finset (Piece n))

structure BlockChoice (q : Schedule R R.children) (H : Labels q.final.card) (J : Finset (Piece n))
    (ok : Piece n → Prop) where
  selected : Finset (Piece n)
  before : Piece n → Piece n
  after : Piece n → Piece n
  system : Candidates R.graph (q.indexed H) J selected before after
  free : Sparse R.graph selected
  eligible : ∀ U ∈ selected, U ∈ q.ordinary ∧ ok U
  positive : ∀ U ∈ selected, 0 < q.testCredit U (before U)
  exactCredit : ∀ U ∈ selected, q.prize H J U = q.testCredit U (before U)
  ordered : (∑ U ∈ J, if ok U then q.prize H J U else 0) ≤
    3 * ∑ U ∈ selected, q.testCredit U (before U)

theorem choose_system (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J))
    (ok : Piece n → Prop) : Nonempty (q.BlockChoice H J ok) := by
  let S := J.filter (fun U => ok U ∧ 0 < q.prize H J U)
  have ex : ∀ U ∈ S, ∃ V T, U ∈ q.ordinary ∧
      Interior R.graph (q.indexed H) J U V T ∧ Testable R.graph (q.indexed H) J U V T ∧
      q.prize H J U = q.testCredit U V := by
    intro U hu
    obtain ⟨V,hv,hc⟩ := q.positive_prize hx (mem_filter.mp hj).1 (mem_filter.mp hu).2.2
    obtain ⟨_,ho,W,ha,ht⟩ := q.options_mem.mp hv
    exact ⟨V,W,ho,ha,ht,hc⟩
  choose! p t hp using ex
  have sys : Candidates R.graph (q.indexed H) J S p t :=
    ⟨fun _ hu => (hp _ hu).2.1,fun _ hu => (hp _ hu).2.2.1⟩
  obtain ⟨D,hd,hg,hb,_⟩ := q.local_third hj h sys (q.prize H J)
  have good (U : Piece n) (hu : U ∈ D) := (hp _ (hd hu)).2.2.2
  refine ⟨D,p,t,sys.restrict hd,hg,
    fun _ hu => ⟨(hp _ (hd hu)).1,(mem_filter.mp (hd hu)).2.1⟩,
    fun _ hu => (good _ hu) ▸ (mem_filter.mp (hd hu)).2.2,good,?_⟩
  rw [← sum_congr rfl good]
  refine le_trans (le_of_eq ?_) hb
  rw [show S = J.filter (fun U => ok U ∧ 0 < q.prize H J U) from rfl,sum_filter]
  apply sum_congr rfl
  intro U _
  have h0 := q.prize_nn H J U
  by_cases hu : ok U
  · by_cases hp : 0 < q.prize H J U
    · rw [ite_eq_left hu,ite_eq_left (And.intro hu hp)]
    rw [ite_eq_left hu,ite_eq_right (fun h => hp h.2),le_antisymm (le_of_not_gt hp) h0]
  rw [ite_eq_right hu,ite_eq_right (fun h => hu h.1)]

namespace BlockChoice
variable {q H J} {ok : Piece n → Prop} (a : q.BlockChoice H J ok)

def credit := ∑ U ∈ a.selected, q.testCredit U (a.before U)

theorem retained (hx : x ∈ subtourLP n) (hj : J ∈ q.blocks.blocks)
    {B : Labels q.final.card} (hb : B ⊆ q.trialEdges H J) :
    (∑ e ∈ B, (1-q.cap e)) ≤ q.blockLosses J +
      (∑ U ∈ J, if ok U then 0 else q.prize H J U) + 3*a.credit := by
  have split : (∑ U ∈ J, q.prize H J U) =
      (∑ U ∈ J, if ok U then 0 else q.prize H J U) +
      ∑ U ∈ J, if ok U then q.prize H J U else 0 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun U _ => by split <;> simp
  rw [add_assoc]
  refine (q.tested_le hx hj hb).trans (add_le_add le_rfl ?_)
  rw [split]
  exact add_le_add le_rfl a.ordered

theorem joins (hj : J ∈ q.cyclic) (h : Forest H (q.blockEdges J)) (f : Piece n → Prop)
    (hf : Survives R.graph (q.indexed H) J a.selected a.before a.after f) :
    ∀ U ∈ J, ∀ V ∈ J, f U = f V :=
  a.system.connected (mem_filter.mp hj).2 (q.indexed_le (h.sub.trans (q.block_sub J)))
    (q.block_spanning (mem_filter.mp hj).1 h) a.free hf

end BlockChoice

end Reservations.Bands.Region.Schedule
