import Reservations.OptimalOffers
import Reservations.Density
/-!
# Reduction to positive rational subtour points for Theorem 1.1
The uniform feasible point has value 2/(n−1) on every nonloop edge.
A convex combination preserves the subtour constraints and rationality.
Only the cost of a best tour is used in passing to the limit, so the
laminar hierarchy and all discrete choices can vary with the perturbation.
-/
noncomputable section
namespace Reservations.Manuscript
open Finset TSPGap Topology Filter RecursiveTSP Grid Classical
set_option maxHeartbeats 2400000
variable {n : ℕ} {c x : Vec n}

def flat (n : ℕ) : Vec n := fun _ => 2 / ((n : ℝ) - 1)

theorem flat_pos (hn : 3 ≤ n) (e : Label n) : 0 < flat n e :=
  div_pos (by norm_num) (by have : (3:ℝ) ≤ n := by exact_mod_cast hn
                            linarith)

theorem flat_cut (S : Finset (Fin n)) : cutSum (flat n) S =
    (S.card : ℝ) * (n - (S.card:ℝ)) * (2 / ((n:ℝ)-1)) := by
  have h : S.card ≤ n := by simpa using card_le_univ S
  rw [cutSum_eq_pairSum]
  simp only [pairSum,flat,sum_const,nsmul_eq_mul,card_compl,Fintype.card_fin,Nat.cast_sub h]
  ring

theorem flat_feasible (hn : 3 ≤ n) : flat n ∈ subtourLP n := by
  have h : (3:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n-1 := by linarith
  refine ⟨fun e => (flat_pos hn e).le,fun v => ?_,?_⟩
  · rw [flat_cut,card_singleton,Nat.cast_one,one_mul,mul_div_cancel₀ _ pos.ne']
  intro S hs hp
  have hu : S.card < n := by
    have he := card_lt_card (show S ⊂ univ from ssubset_univ_iff.mpr hp)
    simpa using he
  have hi : (1:ℝ) ≤ (S.card:ℝ) := by exact_mod_cast (card_pos.mpr hs)
  have hl : (S.card:ℝ)+1 ≤ n := by exact_mod_cast hu
  rw [flat_cut,←mul_div_assoc,le_div_iff₀ pos]
  nlinarith [mul_nonneg (sub_nonneg.mpr hi) (show (0:ℝ) ≤ n - (S.card:ℝ) - 1 by linarith)]

def spreadLP (x : Vec n) (t : ℝ) : Vec n := fun e => (1-t)*x e+t*flat n e

theorem spread_feasible (hn : 3 ≤ n) (hx : x ∈ subtourLP n) {t : ℝ}
    (ht : 0 < t) (hu : t ≤ 1) : spreadLP x t ∈ subtourLP n ∧ ∀ e, 0 < spreadLP x t e := by
  have hy := flat_feasible hn
  have h : ∀ e, 0 < spreadLP x t e := fun e =>
    add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hu) (hx.1 e)) (mul_pos ht (flat_pos hn e))
  have eq (S : Finset (Fin n)) : cutSum (spreadLP x t) S =
      (1-t)*cutSum x S + t*cutSum (flat n) S := by
    simp only [spreadLP,cutSum,sum_add_distrib,mul_sum]
  refine ⟨⟨fun e => (h e).le,fun v => ?_,?_⟩,h⟩
  · rw [eq,hx.2.1,hy.2.1]
    ring
  intro S hs hp
  rw [eq]
  linarith only [mul_le_mul_of_nonneg_left (hx.2.2 S hs hp) (sub_nonneg.mpr hu),
    mul_le_mul_of_nonneg_left (hy.2.2 S hs hp) ht.le]

theorem spread_rational (rx : RationalData x) (t : ℚ) : RationalData (spreadLP x t) := by
  intro e
  obtain ⟨q,hq⟩ := rx e
  exact ⟨(1-t)*q+t*(2/(n-1)),by simp [spreadLP,flat,hq]⟩

theorem dense_tour (hn : 3 ≤ n) (r : ℝ) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (rx : RationalData x)
    (h : ∀ y : Vec n, y ∈ subtourLP n → RationalData y → (∀ e, 0 < y e) →
      TourAt c (r * lpCost c y)) : TourAt c (r * lpCost c x) := by
  let t : ℕ → ℝ := fun k => 1 / ((k:ℝ)+1)
  have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have lim (e : Label n) : Tendsto (fun k => spreadLP x (t k) e) atTop (𝓝 (x e)) := by
    have a : Tendsto (fun k => (1-t k)*x e + t k*flat n e) atTop
        (𝓝 ((1-0)*x e + 0*flat n e)) :=
      ((tendsto_const_nhds.sub ht).mul tendsto_const_nhds).add (ht.mul tendsto_const_nhds)
    simpa only [spreadLP,sub_zero,one_mul,zero_mul,add_zero] using a
  have bound : tourOpt c ≤ r * lpCost c x := by
    have hlim : Tendsto (fun k => r * lpCost c (spreadLP x (t k))) atTop (𝓝 (r * lpCost c x)) :=
      tendsto_const_nhds.mul (tendsto_finsetSum _ fun e _ => tendsto_const_nhds.mul (lim e))
    refine ge_of_tendsto hlim (Eventually.of_forall fun k => ?_)
    have pos : 0 < t k := by unfold t; positivity
    have ub : t k ≤ 1 := by unfold t; exact div_le_self (by norm_num) (by simp)
    obtain ⟨feas,positive⟩ := spread_feasible hn hx pos ub
    have rat : RationalData (spreadLP x (t k)) := by
      have htq : t k = ((1/((k:ℚ)+1) : ℚ) : ℝ) := by simp [t]
      rw [htq]
      exact spread_rational rx _
    exact tourOpt_le hc (h _ feas rat positive)
  obtain ⟨v,w,hw,he⟩ := optimal_tour (c:=c) hn
  exact ⟨v,w,hw,he.trans bound⟩

theorem positive_trials {D : Bands c x} {hx : x ∈ subtourLP n} (L : D.Schedules hx)
    (positive : ∀ e, 0 < x e) (i : Fin L.m) : 0 < (L.trial i).x := by
  change 0 < pairSum x (L.U i) (L.V i)
  exact sum_pos (fun u _ => sum_pos (fun v _ => positive _) (L.V_cell i).nonempty)
    (L.U_cell i).nonempty

#print axioms dense_tour
#print axioms positive_trials
end Reservations.Manuscript
