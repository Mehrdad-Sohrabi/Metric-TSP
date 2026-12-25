import Reservations.SoftTodayGraph

/-!
# Charging a lost minimum on the real repair menu

Use the minimum over all soft neighbors which remain after removing
the blocked center. At most one such neighbor can be removed at a
witness. The charge for losing the bonus is due only if the removed
neighbor had the minimum price.
-/
noncomputable section
namespace Reservations.Bands.Residual
open Finset Classical RecursiveTSP.Price.Exposure SimpleGraph Paths.Coupling
open Paths.Polygon.Problem
set_option maxHeartbeats 3800000
set_option maxRecDepth 7000
set_option linter.unusedSectionVars false
variable {V : Type} [DecidableEq V] {G H : SimpleGraph V}
  {W J : Finset V} {p t : V → V} {i j k : V}

namespace Candidates

structure Menu (G H : SimpleGraph V) (W : Finset V) (p t : V → V) where
  weight : V → ℝ
  tag : V → V → ℝ
  mass : V → V → ℝ
  basic : V → V → ℝ
  connection : V → V → ℝ
  owns : V → V → Prop
  w_range : ∀ i ∈ W, 0 ≤ weight i ∧ weight i ≤ fh
  pre : ∀ i ∈ W, 0 ≤ tag i (p i) ∧ tag i (p i) ≤ ρ
  post : ∀ i ∈ W, 0 ≤ tag i (t i) ∧ tag i (t i) ≤ ρ
  tag_sym : ∀ i j, tag i j = tag j i
  basic_range : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → 0 ≤ basic i j ∧ basic i j ≤ ρ
  connection_range : ∀ i ∈ W, ∀ j ∈ W, G.Adj i j → 0 ≤ connection i j ∧ connection i j ≤ ρ
  basic_sym : ∀ i j, basic i j = basic j i
  connection_sym : ∀ i j, connection i j = connection j i
  contracted : ∀ i ∈ W, ∀ j ∈ W, H.Adj i j → ∀ k ∈ W, connection i k = connection j k
  zero : ∀ i ∈ W, ∀ j ∈ W, H.Adj i j → connection i j = 0
  directed : ∀ i ∈ W, ∀ j ∈ W, i = p j → j ≠ p i
  soft : ∀ i ∈ W, ∀ j ∈ W, owns i j → G.Adj i j ∧ ¬H.Adj i j
  once : ∀ i ∈ W, ∀ j ∈ W, ∀ k ∈ W, owns i j → owns i k → j = k
  nn : ∀ i ∈ W, ∀ j ∈ W, owns i j → 0 ≤ mass i j

namespace Menu
variable (M : Menu G H W p t)

def softSet (i : V) := W.filter (fun j => G.Adj i j ∧ ¬ H.Adj i j)
def minimum (i : V) :=
  (insert ρ ((softSet (G:=G) (H:=H) (W:=W) i).image (M.basic i))).min' (insert_nonempty _ _)

theorem low (hi : i ∈ W) : 0 ≤ M.minimum i := by
  refine le_min' _ _ _ fun z hz => ?_
  rcases mem_insert.mp hz with rfl|h
  · exact rho_nn
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact (M.basic_range i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2.1).1

theorem le_basic (hj : j ∈ W) (ij : G.Adj i j) (nh : ¬H.Adj i j) :
    M.minimum i ≤ M.basic i j :=
  min'_le _ _ (mem_insert_of_mem (mem_image_of_mem _ (mem_filter.mpr ⟨hj,ij,nh⟩)))

def gain (i : V) := max 0 (M.tag i (t i)-M.minimum i)

def bill (i : V) : Ticket := if hi : i ∈ W then
  ⟨M.weight i,M.tag i (p i),M.tag i (t i),M.gain i,p i ∈ W,
    M.w_range i hi,M.pre i hi,M.post i hi,
    le_max_left _ _,max_le (M.post i hi).1 (sub_le_self _ (M.low hi))⟩
  else ⟨0,0,0,0,False,⟨le_rfl,by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.fH)⟩,
    ⟨le_rfl,rho_nn⟩,⟨le_rfl,rho_nn⟩,⟨le_rfl,le_rfl⟩⟩

theorem weight_eq (hi : i ∈ W) : (M.bill i).w = M.weight i := by
  rw [bill,dite_eq_left hi]
theorem pre_eq (hi : i ∈ W) : (M.bill i).p = M.tag i (p i) := by
  rw [bill,dite_eq_left hi]
theorem post_eq (hi : i ∈ W) : (M.bill i).a = M.tag i (t i) := by
  rw [bill,dite_eq_left hi]
theorem gain_eq (hi : i ∈ W) : (M.bill i).b = M.gain i := by
  rw [bill,dite_eq_left hi]
theorem retained (hi : i ∈ W) : (M.bill i).retained ↔ p i ∈ W := by
  rw [bill,dite_eq_left hi]

def table : Table W G.Adj H.Adj where
  bill := M.bill
  own := M.owns
  z := M.mass
  π := M.basic
  y := M.connection
  soft := M.soft
  once := M.once
  mass := M.nn
  price := M.basic_range
  connection := M.connection_range
  psym := fun i _ j _ _ => M.basic_sym i j
  ysym := fun i _ j _ _ => M.connection_sym i j

theorem priced : Priced M.table p t where
  unique := M.directed
  middle := by
    intro i hi j hj eq
    exact (M.retained hj).mpr (eq ▸ hi)
  common := by
    intro i hi j hj h e
    change (M.bill i).a = (M.bill j).p
    rw [M.post_eq hi,M.pre_eq hj,← h,← e,M.tag_sym]
  lower := by
    intro i hi j hj e ne
    change (M.bill i).a-(M.bill i).b ≤ M.basic i j
    rw [M.post_eq hi,M.gain_eq hi]
    exact le_trans (sub_le_comm.mp (le_max_right (0:ℝ) _)) (M.le_basic hj e ne)
  contracted := M.contracted
  zero := M.zero

def remove (D : Finset V) (i : V) := D.filter (M.owns i)

def Permitted (D : Finset V) (r : V → ℝ) :=
  ∀ i ∈ D, ∀ j ∈ W, G.Adj i j → ¬H.Adj i j → j ∉ M.remove D i →
    M.tag i (t i) - M.basic i j ≤ r i

def loss (i j : V) := if M.owns i j ∧ M.basic i j ≤ ρ-M.gain i then
    bonus (M.weight i) (M.gain i) else 0

theorem loss_nn (hi : i ∈ W) (j : V) : 0 ≤ M.loss i j := by
  have h := (M.bill i).bonus_nn
  rw [M.weight_eq hi,M.gain_eq hi] at h
  rw [loss]
  split
  · exact h
  exact le_rfl

theorem fee_sum (hi : i ∈ W) (D : Finset V) :
    (∑ j ∈ D, M.table.fee i j) =
      μ*(∑ j ∈ M.remove D i, M.mass i j) + ∑ j ∈ D, M.loss i j := by
  rw [remove,sum_filter,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  change (if M.owns i j then (M.bill i).penalty (M.mass i j) (M.basic i j) else 0) = _
  simp only [Ticket.penalty,M.gain_eq hi,M.weight_eq hi,loss]
  by_cases h : M.owns i j <;> simp [h]

theorem rebate_loss {D : Finset V} {r : V → ℝ} (sub : D ⊆ W) (perm : M.Permitted D r)
    (hi : i ∈ D) (hn : 0 ≤ r i) :
    bonus (M.weight i) (M.gain i) ≤ bonus (M.weight i) (r i) + ∑ j ∈ D, M.loss i j := by
  have wi := sub hi
  have hw := sub_nonneg.mpr ((M.w_range i wi).2.trans fh_lt.le)
  have nn (j) (_ : j ∈ D) := M.loss_nn wi j
  by_cases h : M.gain i ≤ r i
  · exact (mul_le_mul_of_nonneg_left h hw).trans (le_add_of_nonneg_right (sum_nonneg nn))
  have hpos : 0 < M.gain i := hn.trans_lt (not_le.mp h)
  have hg : M.gain i = M.tag i (t i) - M.minimum i :=
    max_eq_right ((lt_max_iff.mp hpos).resolve_left (lt_irrefl _)).le
  have minimum_mem :
      M.minimum i ∈ insert ρ ((softSet (G:=G) (H:=H) (W:=W) i).image (M.basic i)) :=
    min'_mem _ _
  rcases mem_insert.mp minimum_mem with he|he
  · exact (h (by linarith only [hg,he,(M.post i wi).2,hn])).elim
  obtain ⟨j,hj,eq⟩ := mem_image.mp he
  obtain ⟨wj,adj,no⟩ := mem_filter.mp hj
  have hit : j ∈ M.remove D i := by
    by_contra hh
    exact h (hg.trans_le (by rw [← eq]; exact perm i hi j wj adj no hh))
  obtain ⟨dj,own⟩ := mem_filter.mp hit
  have hb : M.basic i j ≤ ρ-M.gain i := by linarith only [eq,hg,(M.post i wi).2]
  refine le_add_of_nonneg_of_le (mul_nonneg hw hn) ?_
  refine le_trans ?_ (single_le_sum nn dj)
  rw [loss,ite_eq_left ⟨own,hb⟩]

theorem physical_score {D : Finset V} {r : V → ℝ} (sub : D ⊆ W)
    (perm : M.Permitted D r) (hi : i ∈ D) (hn : 0 ≤ r i) :
    (M.bill i).score - (∑ j ∈ D, M.table.fee i j) ≤
      test (M.weight i) (M.tag i (t i)) (r i) - μ*(∑ j ∈ M.remove D i, M.mass i j) := by
  rw [Ticket.score,M.weight_eq (sub hi),M.post_eq (sub hi),M.gain_eq (sub hi),M.fee_sum (sub hi)]
  unfold test
  linarith only [M.rebate_loss sub perm hi hn]

theorem dispatch (a : Candidates G H J W p t) (b : Biconnected G J)
    (le : H ≤ G) (hc : connectedOn H J) :
    ∃ D ⊆ W, Sparse H D ∧ ∀ r : V → ℝ, M.Permitted D r → (∀ i ∈ D, 0 ≤ r i) →
      ζ*(∑ i ∈ W, M.weight i) ≤ (∑ i ∈ W, (M.bill i).credit) +
        (∑ i ∈ W, ∑ j ∈ W, M.table.rebate i j) +
        (∑ i ∈ D, (test (M.weight i) (M.tag i (t i)) (r i) -
          μ*(∑ j ∈ M.remove D i, M.mass i j))) := by
  obtain ⟨D,sub,sp,price⟩ := a.select_soft b le hc M.priced
  refine ⟨D,sub,sp,?_⟩
  intro r perm nonneg
  have eq : (∑ i ∈ W,(M.table.bill i).w) = ∑ i ∈ W, M.weight i :=
    sum_congr rfl fun _ hi => M.weight_eq hi
  rw [eq,← sum_sub_distrib] at price
  exact price.trans (add_le_add le_rfl (sum_le_sum fun i hi =>
    M.physical_score sub perm hi (nonneg _ hi)))

end Menu
end Candidates
end Reservations.Bands.Residual
#print axioms Reservations.Bands.Residual.Candidates.Menu.dispatch
