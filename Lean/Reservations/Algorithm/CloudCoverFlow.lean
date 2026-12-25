import TSPGap.Flow

/-! A polynomial-size extension for directed cut constraints.

Use one bipartite transportation problem per target. The two copies of
each vertex receive baseline capacity b and are linked by a diagonal
edge of capacity 2b. A cut separating any copy pair then has value at
least the target, and all remaining cuts are the original directed cuts. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix TSPGap Classical
set_option maxHeartbeats 2250000
set_option maxRecDepth 8000
variable {V : Type} [Fintype V] [DecidableEq V] {b : ℝ}
  {a : V → ℝ} {y : V → V → ℝ} {t : V}

def crossing (a : V → ℝ) (y : V → V → ℝ) (W : Finset V) :=
  (∑ j ∈ W, a j) + ∑ i ∈ Wᶜ, ∑ j ∈ W, y i j

def pad (b : ℝ) (y : V → V → ℝ) (i j : V) := y i j + if i=j then 2*b else 0

def left (b : ℝ) (a : V → ℝ) (i : V) := b + a i

def right (b : ℝ) (t j : V) := b + if t = j then b else 0

def goal (V : Type) [Fintype V] (b : ℝ) := (Fintype.card V:ℝ)*b + b

def Transport (b : ℝ) (a : V → ℝ) (y : V → V → ℝ) (t : V) (z : V → V → ℝ) :=
  IsFlow (pad b y) (left b a) (right b t) z ∧ flowTotal z = goal V b

theorem cut_formula (b : ℝ) (a : V → ℝ) (y : V → V → ℝ) (t : V) (A B : Finset V) :
    cutCap (pad b y) (left b a) (right b t) A B =
      ((Aᶜ.card:ℝ) + B.card + 2*((A \ B).card:ℝ))*b +
      (∑ i ∈ Aᶜ, a i) + (if t ∈ B then b else 0) +
      ∑ i ∈ A, ∑ j ∈ Bᶜ, y i j := by
  have split : ∑ i ∈ A, ∑ j ∈ Bᶜ, pad b y i j =
      (∑ i ∈ A, ∑ j ∈ Bᶜ, y i j) + ((A \ B).card:ℝ)*(2*b) := by
    have same : A.filter (fun i => i ∈ Bᶜ) = A \ B := by ext; simp
    simp only [pad,sum_add_distrib,sum_ite_eq]
    rw [←sum_filter,same,sum_const,nsmul_eq_mul]
  rw [cutCap,split]
  simp only [left,right,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq]
  ring

private theorem cross_count {A B : Finset V} (ne : A ≠ B) :
    Fintype.card V + 1 ≤ Aᶜ.card + B.card + 2*(A \ B).card := by
  have one := card_sdiff_add_card_inter A B
  have two := card_sdiff_add_card_inter B A
  rw [inter_comm B A] at two
  have all := card_compl_add_card A
  by_contra! low
  have e : A \ B = ∅ := card_eq_zero.mp (by omega)
  have f : B \ A = ∅ := card_eq_zero.mp (by omega)
  exact ne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp e) (sdiff_eq_empty_iff_subset.mp f))

theorem transport_of_cuts (hb : 0 ≤ b) (ha : ∀ i, 0 ≤ a i) (hy : ∀ i j, 0 ≤ y i j)
    (cuts : ∀ W, t ∈ W → b ≤ crossing a y W) :
    ∃ z, Transport b a y t z := by
  refine exists_flow_of_cut (y:=pad b y) (cA:=left b a) (cB:=right b t)
    (fun i j => add_nonneg (hy i j) (ite_nonneg (by positivity) le_rfl))
    (fun i => add_nonneg hb (ha i)) (fun i => add_nonneg hb (ite_nonneg hb le_rfl))
    (by unfold goal; positivity) ?_
  intro A B
  rw [cut_formula,goal]
  have h₁ := sum_nonneg (s:=Aᶜ) (fun i _ => ha i)
  have h₂ := sum_nonneg (s:=A) (fun i _ => sum_nonneg (s:=Bᶜ) (fun j _ => hy i j))
  by_cases ne : A = B
  · subst A
    rw [Finset.sdiff_self,card_empty,Nat.cast_zero,mul_zero,add_zero,←Nat.cast_add,card_compl_add_card]
    by_cases he : t ∈ B
    · rw [ite_eq_left he]
      linarith only [h₁,h₂]
    rw [ite_eq_right he]
    have hh := cuts Bᶜ (mem_compl.mpr he)
    rw [crossing,compl_compl] at hh
    linarith only [hh]
  have u : (Fintype.card V:ℝ) + 1 ≤ (Aᶜ.card:ℝ) + B.card + 2*((A \ B).card:ℝ) :=
    by exact_mod_cast cross_count ne
  have extra : 0 ≤ if t ∈ B then b else 0 := ite_nonneg hb le_rfl
  linarith only [mul_le_mul_of_nonneg_right u hb,h₁,h₂,extra]

theorem transport_cut {z : V → V → ℝ} (hz : Transport b a y t z)
    (W : Finset V) (ht : t ∈ W) : b ≤ crossing a y W := by
  let A := Wᶜ
  have row := sum_le_sum (s:=W) fun i _ => hz.1.row i
  have cols : (∑ i ∈ A, ∑ j ∈ A, z i j) ≤ ∑ j ∈ A, right b t j := by
    rw [sum_comm]
    exact sum_le_sum fun j _ => (sum_le_sum_of_subset_of_nonneg (subset_univ A)
      (fun i _ _ => hz.1.nonneg i j)).trans (hz.1.col j)
  have entries := sum_le_sum (s:=A) fun i _ =>
    sum_le_sum (s:=W) fun j _ => hz.1.le_cap i j
  have eq : (∑ i ∈ A, ∑ j ∈ A, z i j) + (∑ i ∈ A, ∑ j ∈ W, z i j) +
      (∑ i ∈ W, ∑ j, z i j) = goal V b := by
    rw [←sum_add_distrib]
    have sep (i) : (∑ j ∈ A, z i j) + (∑ j ∈ W, z i j) = ∑ j, z i j := by
      rw [add_comm]
      exact sum_add_sum_compl W (z i)
    simp only [sep]
    rw [add_comm,sum_add_sum_compl]
    exact hz.2
  have cut : goal V b ≤ cutCap (pad b y) (left b a) (right b t) A A := by
    rw [cutCap,show Aᶜ=W from compl_compl W]
    linarith only [eq,row,cols,entries]
  rw [cut_formula,Finset.sdiff_self,card_empty,Nat.cast_zero,mul_zero,add_zero,
      ←Nat.cast_add,card_compl_add_card,ite_eq_right (show t ∉ A from
        fun h => mem_compl.mp h ht),show Aᶜ = W from compl_compl W,goal] at cut
  unfold crossing
  change _ ≤ (∑ i ∈ W, a i) + ∑ i ∈ A, ∑ j ∈ W, y i j
  linarith only [cut]

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.transport_of_cuts
#print axioms Reservations.Paper.DirectedLP.transport_cut
