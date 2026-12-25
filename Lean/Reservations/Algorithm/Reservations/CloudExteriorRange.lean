import Reservations.ExteriorLedger

/-! A finite version of the metric-ball argument. Peel off the smallest
positive radius and subtract its cut metric. This also treats zero-length
edges and arbitrary entries on the diagonal. -/
noncomputable section
namespace Reservations.Exterior.Trees
open TSPGap Finset
open scoped Classical
set_option maxHeartbeats 950000

private theorem potential_bound {n : ℕ} {x : Vec n} (hx : x ∈ subtourLP n)
    (u v : Fin n) (b : ℕ) (c : Vec n) (p : Fin n → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hu : p u = 0) (h : ∀ i j, p j - p i ≤ c s(i,j))
    (hb : (univ.filter fun i => 0 < p i).card ≤ b) :
    2 * p v ≤ lpCost c x := by
  induction b using Nat.strong_induction_on generalizing c p with
  | ind b ih =>
    have nn (i j : Fin n) : 0 ≤ c s(i,j) := by
      have h' := h j i
      rw [Sym2.eq_swap] at h'
      linarith only [h',h i j]
    by_cases hv : p v ≤ 0
    · apply (mul_nonpos_of_nonneg_of_nonpos (by norm_num : (0:ℝ) ≤ 2) hv).trans
      refine sum_nonneg fun e _ => mul_nonneg ?_ (hx.1 e)
      induction e using Sym2.ind with | _ i j => exact nn i j
    let A := univ.filter fun i => 0 < p i
    have va : v ∈ A := mem_filter.mpr ⟨mem_univ _,lt_of_not_ge hv⟩
    change A.card ≤ b at hb
    obtain ⟨z,hz,low⟩ := exists_min_image A p ⟨v,va⟩
    let m := p z
    have hm : 0 < m := (mem_filter.mp hz).2
    let S := univ.filter fun i => p i = 0
    have ms (i) : i ∈ S ↔ p i = 0 := by simp [S]
    have ge (i) (hi : i ∉ S) : m ≤ p i := low i (mem_filter.mpr
      ⟨mem_univ _,lt_of_le_of_ne (hp i) (fun e => hi ((ms i).mpr e.symm))⟩)
    have us : u ∈ S := (ms u).mpr hu
    have vs : v ∉ S := fun e => hv ((ms v).mp e).le
    have cut := hx.2.2 S ⟨u,us⟩ (fun eq => vs (eq.symm ▸ mem_univ _))
    let w := fun e => if e ∈ cutEdges S then m else 0
    let q := fun i => if i ∈ S then 0 else p i - m
    have hq (i) : 0 ≤ q i := by
      unfold q
      split
      · exact le_rfl
      · exact sub_nonneg.mpr (ge _ (by assumption))
    have lips (i j) : q j - q i ≤ (c-w) s(i,j) := by
      have hij := h i j
      have hji := h j i
      rw [Sym2.eq_swap] at hji
      by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;>
        simp only [q,Pi.sub_apply,w,mem_cutEdges_pair,hi,hj,ite_true,ite_false,
          not_true_eq_false,not_false_eq_true,true_and,and_false,false_and,or_false,false_or] <;>
        first | linear_combination hij | linarith only [hij,hji,(ms _).mp hi,ge _ hj] |
          linarith only [hij,hji,ge _ hi,(ms _).mp hj] | linarith only [hij,hji]
    have smaller : (univ.filter fun i => 0 < q i) ⊂ A := by
      refine (ssubset_iff_of_subset ?_).mpr ⟨z,hz,?_⟩
      · intro i hi
        have h' := (mem_filter.mp hi).2
        by_cases e : i ∈ S
        · simp [q,e] at h'
        · exact mem_filter.mpr ⟨mem_univ _,hm.trans_le (ge i e)⟩
      · simp [q,m]
    have sub := card_lt_card smaller
    have step := ih _ (lt_of_lt_of_le sub hb) (c-w) q hq (by simp [q,us]) lips le_rfl
    have eq : lpCost (c-w) x = lpCost c x - m * cutSum x S := by
      unfold lpCost cutSum
      simp only [Pi.sub_apply,sub_mul,sum_sub_distrib,w,ite_mul,zero_mul]
      rw [← sum_filter,mul_sum]
      congr 2
      ext e
      simp only [mem_filter]
      exact ⟨fun he => he.2, fun he => ⟨cutEdges_subset_edgeFinset'' S he,he⟩⟩
    rw [eq,show q v = p v - m by simp [q,vs]] at step
    linarith only [step,mul_le_mul_of_nonneg_left cut hm.le]
  
  
theorem edge_half {n : ℕ} {c x : Vec n} (hc : IsMetric c) (hx : x ∈ subtourLP n)
    {e : Edge n} (he : ¬e.IsDiag) : c e ≤ lpCost c x / 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    have ne : v ≠ u := fun h => he (by simp [h])
    let p := fun i => if i = u then 0 else c s(u,i)
    have pos (i) : 0 ≤ p i := by unfold p; split; exact le_rfl; exact hc.nonneg _
    have lips (i j) : p j - p i ≤ c s(i,j) := by
      by_cases hj : j = u
      · exact (sub_nonpos.mpr (by simpa [p,hj] using pos i : p j ≤ p i)).trans (hc.nonneg _)
      by_cases hi : i = u
      · simp [p,hi,hj]
      simp only [p,ite_eq_right hi,ite_eq_right hj]
      linarith only [hc.triangle u i j]
    have h := potential_bound hx u v _ c p pos (by simp [p]) lips le_rfl
    rw [show p v = c s(u,v) by simp [p,ne]] at h
    linarith only [h]

theorem sample_cost_half {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c)
    (hx : x ∈ subtourLP (n+1)) (unit : lpCost c x = 1) (T : Sample n) (i j : RootLabel n) :
    sampleCost c T i j + lpCost c x/2 ≤ (n:ℝ)+1 := by
  have small (e : Edge (n+1)) (h : ¬ e.IsDiag) : c e ≤ 1/2 := by
    simpa only [unit] using edge_half hc hx h
  have a : (∑ e ∈ T.val, internal c e) ≤ ∑ _ ∈ T.val, (1/2:ℝ) := by
    refine sum_le_sum fun e he => small _ ?_
    have h := (mem_treeFamily.mp T.property).1 e he
    induction e using Sym2.ind with
    | _ u v => simpa using h
  rw [sum_const,nsmul_eq_mul,(mem_treeFamily.mp T.property).2.1] at a
  have b (k : RootLabel n) := small k.val (mem_filter.mp (cutEdges_subset_edgeFinset'' _ k.property)).2
  have hm : ((n-1:ℕ):ℝ) ≤ n := Nat.cast_le.mpr (Nat.sub_le _ _)
  have hn : (1:ℝ) ≤ n := by
    obtain ⟨a,_,b,_,_⟩ := (mem_filter.mp i.property).2
    have h := i.property
    have g : ¬ i.val.IsDiag := (mem_filter.mp (cutEdges_subset_edgeFinset'' _ h)).2
    by_cases en : n = 0
    · subst n
      induction i with
      | mk e he =>
        induction e using Sym2.ind with
        | _ x y => exact False.elim (g (by simp))
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr en
  unfold sampleCost
  linarith only [unit,a,b i,b j,hm,hn]

end Reservations.Exterior.Trees
#print axioms Reservations.Exterior.Trees.sample_cost_half
