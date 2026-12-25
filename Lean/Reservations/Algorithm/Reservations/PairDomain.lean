import Reservations.SmallImprove

/-!
# Generalizing the second-order argument to mean 1.4

This extends the earlier bounds used at the two-pole threshold. The
coefficient of the marked term is still nonnegative, and the singleton
estimate allows child means up to 1.4.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Trees
open Reservations.Exterior.Trees.Count
open Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1200000
variable {Ω I : Type} [Fintype Ω]
variable {n : ℕ} {x : Vec (n+1)}

theorem pair_scalar_wide {M x y π c : ℝ} (he : y = M - x) (hx : 0 ≤ x)
    (hu : M ≤ 1.4) (hp : x * Real.exp (-x) ≤ π) (hc : c ≤ (π+x)/2*y) :
    x * F x M ≤ π - (1/2)*c := by
  have h := mul_le_mul_of_nonneg_right hp (by linarith : 0 ≤ 1 - (M-x)/4)
  rw [he] at hc
  unfold F
  linarith only [h,hc]

/-- Joint bound for a fixed low-mean sublist under arbitrary independent
    removals. X counts the exits of one child, Y all other exits in the list. -/
theorem pair_mean_wide (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (m : I → ℝ)
    (hm : ∀ i ∈ S, q.avg (fun z => (N z i:ℝ)) = m i)
    (hmass : (∑ i ∈ S, m i) ≤ 1.4)
    (anti : ∀ i ∈ S, Anti q (fun z => ∑ j ∈ S.erase i, N z j) (fun z => N z i))
    (trials : ∀ i ∈ S, Trials.IndependentSum q (fun z => N z i))
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i ∈ S, (1-r i) * (m i * F (m i) (∑ j ∈ S, m j))) ≤
      q.avg (fun z => hit S (N z) r) := by
  let y := fun i z => ∑ j ∈ S.erase i, N z j
  let Z := fun i z => yes (N z i)
  let W := fun i z => Z i z * (y i z:ℝ)
  have h0 (i) (hi : i ∈ S) : 0 ≤ m i := (hm i hi) ▸
    (show 0 ≤ q.avg (fun z => (N z i:ℝ)) from
      sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))
  have point (z : Ω) : ∑ i ∈ S, (1-r i)*(Z i z - (1/2)*W i z) ≤ hit S (N z) r :=
    pair_point S (N z) r hr
  have h := q.avg_mono point
  rw [q.avg_sum S (fun i z => (1-r i)*(Z i z - (1/2)*W i z))] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  have hM := single_le_sum h0 hi
  have hs : m i * Real.exp (-(m i)) ≤ q.avg (Z i) :=
    ((trials i hi).lower (hm i hi)).2 (by linarith only [hM,hmass])
  have hp : q.avg (W i) ≤ (q.avg (Z i)+m i)/2 * q.avg (fun z => (y i z:ℝ)) := by
    rw [← hm i hi]
    exact pair_bound q (fun z => N z i) (y i) (anti i hi)
  have he : q.avg (fun z => (y i z:ℝ)) = (∑ j ∈ S, m j)-m i := by
    simp only [y,Nat.cast_sum]
    rw [q.avg_sum (S.erase i) (fun j z => (N z j:ℝ)),← sum_erase_eq_sub hi]
    exact sum_congr rfl fun j hj => hm j (mem_erase.mp hj).2
  rw [q.avg_smul _ (fun z => Z i z-(1/2)*W i z),q.avg_sub (Z i) (fun z => (1/2)*W i z),
    q.avg_smul _ (W i)]
  exact mul_le_mul_of_nonneg_left (pair_scalar_wide he (h0 i hi) hmass hs hp) (sub_nonneg.mpr (hr i hi).2)

theorem graph_pairs_wide (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∑ i ∈ S, m i) ≤ 1.4 →
    (∑ i ∈ S, (1-r i) * (m i * F (m i) (∑ j ∈ S, m j))) ≤
      q.avg (fun z => hit S (fun j => total (D j) z) r) := by
  intro q m hmass
  refine pair_mean_wide q S (fun z j => total (D j) z) m (fun _ _ => rfl) hmass ?_
    (fun i _ => sampled_bernoulli P hx ν hν hP hp _) r hr
  intro i hi
  let B := (S.erase i).biUnion D
  have hb : B ⊆ cutEdges (P.image Fin.castSucc) := by
    intro e he
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact hd j (mem_erase.mp hj).2 h
  have hdis : Disjoint B (D i) := by
    refine disjoint_left.mpr fun e he he' => ?_
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp he
    exact disjoint_left.mp (dis j (mem_erase.mp hj).2 i hi (mem_erase.mp hj).1) h he'
  have ht : total B = fun z => ∑ j ∈ S.erase i, total (D j) z := by
    funext z
    exact count_union _ _ D (fun j hj k hk => dis j (mem_erase.mp hj).2 k (mem_erase.mp hk).2)
  rw [← ht]
  exact anti_counts P hx ν hν hP hp hb (hd i hi) hdis

end Reservations.Exterior.Single
