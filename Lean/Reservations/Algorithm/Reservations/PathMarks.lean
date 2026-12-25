import Reservations.PathHeavy
import Reservations.PathConfinement

/-!
# Marked terminals and their incident budgets
The full-list stopping condition yields the strict three-neighbor bound,
including the total mass of all other adjacencies. The exact parameter
column excludes a fourth usable neighbor at a marked terminal.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {U V : Piece n} {J L : Finset (Piece n)}

def delta (U : Piece n) (L : Finset (Piece n)) :=
  cutSum x U - 2 + 2*q.loss U + (∑ V ∈ L, surcharge x V) - (1-3*Incidence.paperPolicy.f)

def mark (U : Piece n) (L : Finset (Piece n)) :=
  1 - (2*q.loss U+(cutSum x U-2)+(∑ V ∈ L, surcharge x V))/(2*Incidence.paperPolicy.θ)

def D₀ := 3*Incidence.paperPolicy.f - 1 + 2*Incidence.paperPolicy.θ

theorem theta_pos : 0 < Incidence.paperPolicy.θ := by
  norm_num [Incidence.paperPolicy,Column.theta]

theorem delta_range : 0 < D₀ ∧ D₀ < (Column.h:ℝ) := by
  norm_num [D₀,Incidence.paperPolicy,Column.h,Column.theta,Column.f,Column.fH]

theorem mark_eq (U : Piece n) (L : Finset (Piece n)) :
    2*Incidence.paperPolicy.θ*q.mark U L = D₀-q.delta U L := by
  unfold mark D₀ delta
  have hh := theta_pos
  field_simp
  ring

theorem usable_neighbors (hj : J ⊆ q.final) (U : Piece n) :
    usable R.graph J U ⊆ q.neighbors U :=
  fun _ hv => mem_filter.mpr ⟨hj (mem_usable.mp hv).1,(mem_usable.mp hv).2.1⟩

theorem other_mass (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ⊆ q.final) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J)
    (he : cutSum x U - 2 ≤ Incidence.paperPolicy.y) (hl : q.loss U ≤ Incidence.paperPolicy.θ)
    (hL : L ⊆ usable R.graph J U) (h3 : L.card = 3) :
    (∑ V ∈ q.neighbors U \ L, pairSum x U V) < q.delta U L ∧ 0 < q.delta U L := by
  have hh : (∑ V ∈ L, (1-Incidence.paperPolicy.f-q.loss U-surcharge x V)) <
      ∑ V ∈ L, pairSum x U V := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
    exact fun V hV => (q.heavy hx hq hj hb hu hn he hl (hL hV)).1
  rw [sum_sub_distrib,sum_const,h3,nsmul_eq_mul,Nat.cast_ofNat] at hh
  have hm : (∑ V ∈ q.neighbors U, pairSum x U V) = cutSum x U - q.loss U := by
    unfold neighbors loss; ring
  have h1 : (∑ V ∈ q.neighbors U \ L, pairSum x U V) < q.delta U L := by
    rw [sum_sdiff_eq_sub (hL.trans (q.usable_neighbors hj U)),hm]
    unfold delta
    linarith only [hh]
  exact ⟨h1,lt_of_le_of_lt (sum_nonneg fun _ _ => pairSum_nonneg hx.1 _ _) h1⟩

theorem marked_degree (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : J ⊆ q.final) (hb : Biconnected R.graph J)
    (hu : U ∈ J) (hn : q.neighbors U ⊆ J)
    (he : cutSum x U - 2 ≤ Incidence.paperPolicy.y) (hl : q.loss U ≤ Incidence.paperPolicy.θ)
    (hL : L ⊆ usable R.graph J U) (h3 : L.card = 3) (hmark : 0 < q.mark U L) :
    usable R.graph J U = L := by
  refine Subset.antisymm (fun V hv => ?_) hL
  by_contra hh
  have hm := (q.other_mass hx hq hj hb hu hn he hl hL h3).1
  have hmem := mem_sdiff.mpr ⟨q.usable_neighbors hj U hv,hh⟩
  have ht := single_le_sum (f := pairSum x U) (fun _ _ => pairSum_nonneg hx.1 _ _) hmem
  obtain ⟨hA,hB⟩ := q.heavy hx hq hj hb hu hn he hl hv
  have hz := mul_pos (mul_pos (by norm_num : (0:ℝ) < 2) theta_pos) hmark
  rw [q.mark_eq] at hz
  linarith only [hm,ht,hA,hB,hz,delta_range.2,floor_bound (x := x) V]

theorem increment_budget (hx : x ∈ subtourLP n) (hv : V ∈ q.final)
    (hL : L ⊆ q.neighbors V) :
    (∑ U ∈ L, surcharge x V * (min 1 (pairSum x U V) / floor x V)) ≤
      surcharge x V * (cutSum x V / floor x V) := by
  have hp := delta_range.1.trans (delta_range.2.trans_le (floor_bound (x := x) V))
  rw [← mul_sum,← sum_div]
  refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hp.le) (surcharge_nn _)
  refine le_trans ?_ (q.link_budget hx hv)
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hL (f := pairSum x V)
    (fun _ _ _ => pairSum_nonneg hx.1 _ _))
  exact sum_le_sum fun U _ => (min_le_right _ _).trans_eq (pairSum_comm _ _ _)

end Reservations.Bands.Region.Schedule
