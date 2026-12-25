import Reservations.SmallImprove

/-!
# A direct all-size singleton estimate

Divide one unit equally among present singletons, using the total
number of exits as an upper bound on the number of claimants.
For integer N, the affine lower bound on 1/N through k and k+1 is
valid at every positive integer. The integer k may be optimized
separately at each child. This gives a closed estimate for arbitrary
sublist size without invoking a matrix certificate.
-/
noncomputable section
namespace Reservations.Exterior.Single
open Finset TSPGap Trees Exchange
open Reservations.Exterior.Trees.Count
open Trees.Conditioned
open scoped Classical
set_option maxHeartbeats 1300000
variable {I Ω : Type} [Fintype Ω]

def share (b u : ℝ) (k : ℕ) :=
  (2*k*Real.exp (-b) - (Real.exp (-b)+1)/2*u) / (k*(k+1:ℝ))

def part (k : ℕ) (X Y : ℕ) :=
  (2*k*yes X - yes X*(Y:ℝ)) / (k*(k+1:ℝ))

theorem integer_line {k n : ℕ} :
    (n:ℝ) * (2*k+1-(n:ℝ)) ≤ (k:ℝ)*(k+1) := by
  rcases le_or_gt n k with h|h
  · have he : (n:ℝ) ≤ k := by exact_mod_cast h
    nlinarith only [mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (by linarith : (n:ℝ) ≤ k+1))]
  · have he : (k:ℝ)+1 ≤ n := by exact_mod_cast h
    nlinarith only [mul_nonneg (sub_nonneg.mpr he)
      (sub_nonneg.mpr (by linarith : (k:ℝ) ≤ n))]

variable [DecidableEq I]

theorem share_point (S : Finset I) (N : I → ℕ) (k : I → ℕ)
    (hk : ∀ i ∈ S, 1 ≤ k i) :
    (∑ i ∈ S, part (k i) (N i) (∑ j ∈ S.erase i, N j)) ≤ hit S N (fun _ => 0) := by
  let n := ∑ i ∈ S, N i
  let F := S.filter fun i => N i = 1
  let f := fun i => part (k i) (N i) (∑ j ∈ S.erase i,N j)
  have eq : ∑ i ∈ F, f i = ∑ i ∈ S, f i := by
    refine sum_subset (filter_subset _ _) fun i hi h => ?_
    have ne : N i ≠ 1 := fun he => h (mem_filter.mpr ⟨hi,he⟩)
    simp [f,part,yes,ne]
  change (∑ i ∈ S, f i) ≤ 1 - ∏ _ ∈ F, (0:ℝ)
  rw [← eq]
  rcases F.eq_empty_or_nonempty with h|h
  · simp [h]
  have hi : ∑ i ∈ F, N i ≤ n := sum_le_sum_of_subset (filter_subset _ _)
  have he : (∑ i ∈ F, N i) = F.card := by
    rw [sum_congr rfl (g := fun _ => 1) (fun i hi => (mem_filter.mp hi).2)]
    simp [F]
  rw [he] at hi
  have hn : 0 < (n:ℝ) := by exact_mod_cast (card_pos.mpr h).trans_le hi
  have hz : (∏ _ ∈ F, (0:ℝ)) = 0 := prod_eq_zero h.choose_spec rfl
  rw [hz,sub_zero]
  apply le_of_mul_le_mul_left _ hn
  rw [mul_sum,mul_one]
  calc
    _ ≤ ∑ _ ∈ F, (1:ℝ) := by
      refine sum_le_sum fun i hm => ?_
      obtain ⟨hi,hi'⟩ := mem_filter.mp hm
      have hp : 0 < (k i:ℝ) := by exact_mod_cast (hk i hi)
      have he : (n:ℝ) = 1 + (∑ j ∈ S.erase i,N j : ℕ) := by
        have h' := (add_sum_erase S N hi).symm
        rw [hi'] at h'
        exact_mod_cast h'
      unfold f part
      rw [← mul_div_assoc,div_le_iff₀ (by positivity),one_mul,yes,ite_eq_left hi']
      have hh := integer_line (n := n) (k := k i)
      rw [he] at hh ⊢
      linarith only [hh]
    _ ≤ _ := by simpa using (Nat.cast_le.mpr hi : (F.card:ℝ) ≤ n)

/-- Negative association is only used on a positive-count event and
the complementary number of exits. -/
theorem share_mean (q : Law Ω) (X Y : Ω → ℕ) (h : Anti q Y X) (tr : Trials.IndependentSum q X)
    {b u : ℝ} (hx : q.avg (fun w => (X w:ℝ)) ≤ b) (hb : b ≤ 1)
    (hy : q.avg (fun w => (Y w:ℝ)) ≤ u) (hu : u ≤ 4) {k : ℕ} (hk : 1 ≤ k) :
    q.avg (fun w => (X w:ℝ)) * share b u k ≤ q.avg (fun w => part k (X w) (Y w)) := by
  let m := q.avg (fun w => (X w:ℝ))
  let π := q.avg (fun w => yes (X w))
  have hm : 0 ≤ m := sum_nonneg fun i _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  have hπ : 0 ≤ π := sum_nonneg fun i _ =>
    mul_nonneg (q.nonneg _) (by simp only [yes]; split <;> simp)
  have hs : m * Real.exp (-b) ≤ π := by
    refine le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hx)) hm) ?_
    exact (tr.lower (m := m) rfl).2 (by unfold m; linarith)
  have hp : q.avg (fun w => yes (X w)*(Y w:ℝ)) ≤ (π+m)/2*u :=
    (pair_bound q X Y h).trans (mul_le_mul_of_nonneg_left hy (by positivity))
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hmul := mul_le_mul_of_nonneg_left hs (show 0 ≤ 2*(k:ℝ)-u/2 by linarith)
  have eq : q.avg (fun w => part k (X w) (Y w)) =
      (2*k*π - q.avg (fun w => yes (X w)*(Y w:ℝ))) / (k*(k+1:ℝ)) := by
    let f := fun w => 2*k*yes (X w) - yes (X w)*(Y w:ℝ)
    have hf : q.avg (fun w => part k (X w) (Y w)) = q.avg f / (k*(k+1:ℝ)) := by
      simp only [f,Law.avg,part,← mul_div_assoc,sum_div]
    rw [hf,q.avg_sub (fun w => 2*k*yes (X w)) (fun w => yes (X w)*(Y w:ℝ)),
      q.avg_smul _ (fun w => yes (X w))]
  rw [eq,share,← mul_div_assoc]
  change (m * _)/_ ≤ _
  exact div_le_div_of_nonneg_right (by linarith only [hmul,hp]) (by positivity)

theorem share_sum (q : Law Ω) (S : Finset I) (N : Ω → I → ℕ) (m b u : I → ℝ)
    (hm : ∀ i ∈ S, q.avg (fun z => (N z i:ℝ)) = m i)
    (hx : ∀ i ∈ S, m i ≤ b i) (hb : ∀ i ∈ S, b i ≤ 1)
    (hy : ∀ i ∈ S, ∑ j ∈ S.erase i, m j ≤ u i) (hu : ∀ i ∈ S, u i ≤ 4)
    (anti : ∀ i ∈ S, Anti q (fun z => ∑ j ∈ S.erase i, N z j) (fun z => N z i))
    (trials : ∀ i ∈ S, Trials.IndependentSum q (fun z => N z i))
    (k : I → ℕ) (hk : ∀ i ∈ S, 1 ≤ k i) :
    (∑ i ∈ S, m i * share (b i) (u i) (k i)) ≤ q.avg (fun z => hit S (N z) (fun _ => 0)) := by
  have h := q.avg_mono fun z => share_point S (N z) k hk
  rw [q.avg_sum S (fun i z => part (k i) (N z i) (∑ j ∈ S.erase i, N z j))] at h
  refine le_trans (sum_le_sum ?_) h
  intro i hi
  have he : q.avg (fun z => ((∑ j ∈ S.erase i, N z j : ℕ):ℝ)) ≤ u i := by
    simp only [Nat.cast_sum]
    rw [q.avg_sum (S.erase i) (fun j z => (N z j:ℝ))]
    exact (sum_congr rfl (fun j hj => hm j (mem_of_mem_erase hj))).trans_le (hy i hi)
  rw [← hm i hi]
  exact share_mean q _ _ (anti i hi) (trials i hi) ((hm i hi).trans_le (hx i hi))
    (hb i hi) he (hu i hi) (hk i hi)

variable {n : ℕ} {x : Vec (n+1)}

theorem graph_share (P : Finset (Fin n)) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (S : Finset I) (D : I → Finset (Edge (n+1)))
    (hd : ∀ i ∈ S, D i ⊆ cutEdges (P.image Fin.castSucc))
    (dis : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (D i) (D j))
    (b u : I → ℝ) (k : I → ℕ) (hk : ∀ i ∈ S, 1 ≤ k i) :
    let q := draws P hx ν hp
    let m := fun i => q.avg (fun z => (total (D i) z:ℝ))
    (∀ i ∈ S, m i ≤ b i) → (∀ i ∈ S, b i ≤ 1) →
    (∀ i ∈ S, ∑ j ∈ S.erase i, m j ≤ u i) → (∀ i ∈ S, u i ≤ 4) →
    (∑ i ∈ S, m i * share (b i) (u i) (k i)) ≤
      q.avg (fun z => hit S (fun j => total (D j) z) (fun _ => 0)) := by
  intro q m h1 h2 h3 h4
  refine share_sum q S (fun z i => total (D i) z) m b u
    (fun _ _ => rfl) h1 h2 h3 h4 ?_ (fun i _ => sampled_bernoulli P hx ν hν hP hp _) k hk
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
