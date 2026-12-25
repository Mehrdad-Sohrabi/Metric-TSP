import Reservations.Thinning
import Reservations.BernRegion
import Reservations.Compete

/-!
# A sublist of children in the conditioned graph

The counts come from the actual restricted tree and the two root draws.
Disjoint sets of labels allow us to treat their sum as one marked count.
The elementary bound below settles the small-mean panel without a matrix
certificate. The cutoff is paid at the conditional means of these labels.
-/

noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Trees Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 900000

variable {I : Type} {n : ℕ} {x : Vec (n+1)} {Ω : Type} [Fintype Ω]

/-- A sample containing just one exit contributes exactly its survival
    probability. With two or more the lower bound is nonpositive. -/
theorem one_point (S : Finset I) (N : I → ℕ) (r : I → ℝ)
    (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    ∑ i ∈ S, (1-r i) * ((N i:ℝ) * (2-((∑ j ∈ S, N j : ℕ):ℝ))) ≤ hit S N r := by
  by_cases h2 : 2 ≤ ∑ j ∈ S, N j
  · refine le_trans (sum_nonpos ?_) (hit_nonneg S N r hr)
    intro i hi
    apply mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (hr i hi).2)
    exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr (by exact_mod_cast h2))
  by_cases hz : ∀ i ∈ S, N i = 0
  · rw [sum_eq_zero (fun i hi => by simp [hz i hi])]
    exact hit_nonneg S N r hr
  push Not at hz
  obtain ⟨i,hi,hne⟩ := hz
  have hs := add_sum_erase S N hi
  have he : (∑ j ∈ S, N j) = 1 := by omega
  have hn : N i = 1 := by omega
  have hu (j) (hj : j ∈ S) (hne : j ≠ i) : N j = 0 := by
    have hle : N j ≤ ∑ j ∈ S.erase i, N j :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hne,hj⟩)
    omega
  have hf : S.filter (fun j => N j = 1) = {i} := by
    ext j
    by_cases h : j = i
    · simp [h,hi,hn]
    · by_cases hj : j ∈ S
      · simp [hj,h,hu j hj h]
      · simp [hj,h]
  rw [sum_eq_single_of_mem i hi,hit,hf,prod_singleton,he,hn]
  · norm_num
  · intro j hj hh
    simp [hu j hj hh]

theorem count_union (G : RecursiveTSP.Pricing.Edges (n+1)) (S : Finset I)
    (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j)) :
    Exchange.count G (S.biUnion D) = ∑ i ∈ S, Exchange.count G (D i) := by
  induction G using Multiset.induction_on with
  | empty => simp [Exchange.count]
  | cons e G ih =>
    simp only [count_cons_label,ih,sum_add_distrib]
    congr 1
    by_cases he : e ∈ S.biUnion D
    · obtain ⟨i,hi,hi'⟩ := mem_biUnion.mp he
      rw [ite_eq_left he,sum_eq_single_of_mem i hi,ite_eq_left hi']
      intro j hj hne
      exact (ite_eq_right (disjoint_left.mp (hd i hi j hj hne.symm) hi'))
    · rw [ite_eq_right he]
      exact (sum_eq_zero (fun i hi => ite_eq_right (fun h => he (mem_biUnion.mpr ⟨i,hi,h⟩)))).symm

theorem marked_lower (q : Law Ω) (A B : Ω → ℕ) (h : Marked q A B) :
    q.avg (fun z => (A z:ℝ)) * (1 - q.avg (fun z => (B z:ℝ))) ≤
      q.avg (fun z => (A z:ℝ) * (2 - (B z:ℝ))) := by
  have hm := h (fun n => (n:ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  have he : q.avg (fun z => (A z:ℝ) - (A z:ℝ) * (2 - (B z:ℝ))) ≤
      q.avg (fun z => (A z:ℝ) * ((B z-1:ℕ):ℝ)) := by
    apply q.avg_mono
    intro z
    rcases Nat.eq_zero_or_pos (B z) with hz|hz
    · rw [hz]
      norm_num
      linarith only [Nat.cast_nonneg (α := ℝ) (A z)]
    · rw [Nat.cast_sub hz,Nat.cast_one]
      exact le_of_eq (by ring)
  rw [q.avg_sub (fun z => (A z:ℝ)) (fun z => (A z:ℝ) * (2-(B z:ℝ)))] at he
  linarith only [he,hm]

/-- The estimate is uniform in the deletion probabilities. -/
theorem elementary (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (M : Ω → ℕ)
    (heq : ∀ w, M w = ∑ i ∈ S, N w i)
    (hm : ∀ i ∈ S, Marked q (fun w => N w i) M)
    (r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1) :
    (∑ i ∈ S, (1-r i) * (q.avg (fun w => (N w i:ℝ)) * (1-q.avg (fun w => (M w:ℝ))))) ≤
      q.avg (fun w => hit S (N w) r) := by
  let f := fun i w => (N w i:ℝ) * (2-(M w:ℝ))
  have h : q.avg (fun w => ∑ i ∈ S, (1-r i) * f i w) ≤ q.avg (fun w => hit S (N w) r) := by
    apply q.avg_mono
    intro w
    unfold f
    rw [heq]
    exact one_point S (N w) r hr
  rw [q.avg_sum S (fun i w => (1-r i)*f i w)] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  rw [q.avg_smul _ (f i)]
  exact mul_le_mul_of_nonneg_left (marked_lower q _ _ (hm i hi)) (sub_nonneg.mpr (hr i hi).2)

/-- A stronger threshold than the paper's small-mean endpoint 0.20.
    Any target satisfying S ≤ p(1−M) and K ≥ 0 is covered. -/
theorem small_mean (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (M : Ω → ℕ)
    (heq : ∀ w, M w = ∑ i ∈ S, N w i)
    (hm : ∀ i ∈ S, Marked q (fun w => N w i) M)
    (p : ℝ) (hp : 0 ≤ p) (s k t r : I → ℝ) (hr : ∀ i ∈ S, 0 ≤ r i ∧ r i ≤ 1)
    (hs : ∀ i ∈ S, s i ≤ p * (1-q.avg (fun w => (M w:ℝ))))
    (hk : ∀ i ∈ S, 0 ≤ k i) :
    (∑ i ∈ S, q.avg (fun w => (N w i:ℝ)) * payment (s i) (k i) (t i) (r i)) ≤
      p * q.avg (fun w => hit S (N w) r) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (elementary q S N M heq hm r hr) hp)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  have hn : 0 ≤ q.avg (fun w => (N w i:ℝ)) :=
    sum_nonneg (fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))
  have h := mul_le_mul_of_nonneg_right (hs i hi) (sub_nonneg.mpr (hr i hi).2)
  have he := sub_le_self (s i * (1-r i)) (mul_nonneg (hk i hi) (le_max_left 0 (t i - r i)))
  exact (mul_le_mul_of_nonneg_left (he.trans h) hn).trans_eq (by ring)

open Trees.Conditioned

/-- The high-mean endpoint tests are the only ones left after the small
    panel. The conclusion applies to all deletion probabilities. -/
theorem from_high (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (s k t : I → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1)
    (hs : ∀ i ∈ S, s i ≤ 1.6) (hk : ∀ i ∈ S, 0 ≤ k i)
    (z : I → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1) :
    let q := draws P hx ν hp
    let p := exitMean x ν P
    let m := fun i => q.avg (fun w => (total (D i) w:ℝ))
    let N := fun w i => total (D i) w
    (∀ U ⊆ S, 0.20 < ∑ i ∈ U, m i → ∀ r : I → ℝ, (∀ i ∈ U, r i = 0 ∨ r i = t i) →
       (∑ i ∈ U, m i * payment (s i) (k i) (t i) (r i)) ≤ p * q.avg (fun w => hit U (N w) r)) →
    (∑ i ∈ S, m i * payment (s i-1/1000000) (k i) (t i) (z i)) ≤
      p * q.avg (fun w => if 21 < total (cutEdges (P.image Fin.castSucc)) w then 0
        else hit S (N w) z) := by
  intro q p m N high
  have hcut : 2 ≤ cutSum x (P.image Fin.castSucc) :=
    hx.2.2 _ (hP.image _) (fun h => last_not_mem P (h.symm ▸ mem_univ _))
  have p2 : 2 ≤ p := le_trans (by unfold excess; linarith only [hcut])
    (attachment_interval hx ν hν P hP he).1
  have p0 : 0 ≤ p := le_trans (by norm_num : (0:ℝ) ≤ 2) p2
  refine Single.cutoff q p p0 S N _ m s k t ht ?_
    (fun i hi => cutoff21 P hx ν hν hP hp he (hd i hi)) z hz
  intro U hu r hr
  by_cases hbig : 0.20 < ∑ i ∈ U, m i
  · exact high U hu hbig r hr
  let M := total (U.biUnion D)
  have hu' : U.biUnion D ⊆ cutEdges (P.image Fin.castSucc) := by
    intro e he
    obtain ⟨i,hi,he'⟩ := mem_biUnion.mp he
    exact hd i (hu hi) he'
  have ha (w : Triple n) : M w = ∑ i ∈ U, N w i :=
    count_union _ _ _ (fun i hi j hj => dis i (hu hi) j (hu hj))
  have hb (i) (hi : i ∈ U) : Marked q (fun w => N w i) M :=
    marked P hx ν hν hP hp _ _ (away_cut P (hd i (hu hi))) (away_cut P hu')
  have hc : q.avg (fun w => (M w:ℝ)) ≤ 0.20 := by
    rw [show (fun w => (M w:ℝ)) = (fun w => ∑ i ∈ U, (N w i:ℝ)) by
      funext w; rw [ha,Nat.cast_sum], q.avg_sum U (fun i w => (N w i:ℝ))]
    exact le_of_not_gt hbig
  refine small_mean q U N M ha hb p p0 s k t r ?_ ?_ (fun i hi => hk i (hu hi))
  · intro i hi
    rcases hr i hi with h|h
    · simp [h]
    · rw [h]
      exact ht i (hu hi)
  · intro i hi
    refine (hs i (hu hi)).trans ?_
    nlinarith only [hc,p2]

/-- In particular no matrix test is required for a region whose
    candidate sublist has conditional mean at most one fifth. -/
theorem small_cutoff (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (hp : 0 < ν.probEvent (InducesTreeOn P)) (he : excess x P < 2)
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (s k t : I → ℝ) (ht : ∀ i ∈ S, 0 ≤ t i ∧ t i ≤ 1)
    (hs : ∀ i ∈ S, s i ≤ 1.6) (hk : ∀ i ∈ S, 0 ≤ k i)
    (z : I → ℝ) (hz : ∀ i ∈ S, 0 ≤ z i ∧ z i ≤ 1) :
    let q := draws P hx ν hp
    let p := exitMean x ν P
    let m := fun i => q.avg (fun w => (total (D i) w:ℝ))
    let N := fun w i => total (D i) w
    (∑ i ∈ S, m i) ≤ 0.20 →
    (∑ i ∈ S, m i * payment (s i-1/1000000) (k i) (t i) (z i)) ≤
      p * q.avg (fun w => if 21 < total (cutEdges (P.image Fin.castSucc)) w then 0
        else hit S (N w) z) := by
  intro q p m N low
  apply from_high P hx ν hν hP hp he S D hd dis s k t ht hs hk z hz
  intro U hu hbig
  exfalso
  have h : ∑ i ∈ U, m i ≤ ∑ i ∈ S, m i :=
    sum_le_sum_of_subset_of_nonneg hu (fun i _ _ =>
      sum_nonneg fun w _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _))
  exact hbig.not_ge (h.trans low)

end Reservations.Exterior.Single
