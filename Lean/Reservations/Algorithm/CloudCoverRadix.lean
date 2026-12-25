import Reservations.Hierarchy

/-! The multiplicity of any column at a covering optimum can be taken
in {0,1,2}. Distinct base-three digits select a unique configuration. -/
noncomputable section
namespace Reservations.Paper.DirectedLP
open Finset Matrix Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 7600
variable {C : Type} {m : ℕ} {r : C → ℕ} {c : C → ℤ}
  {x y z : C → ℝ}

def Digits (x : C → ℝ) : Prop := ∀ i, x i = 0 ∨ x i = 1 ∨ x i = 2

def radix (m : ℕ) (r : C → ℕ) (c : C → ℤ) (i : C) : ℤ :=
  3^m * c i + 3^(r i)

def decode (c : C → ℤ) (i : C) := (c i : ℝ)

def serial (r : C → ℕ) (i : C) := (3:ℝ)^(r i)

theorem Digits.bounds (h : Digits x) (i : C) : 0 ≤ x i ∧ x i ≤ 2 := by
  rcases h i with a|a|a <;> rw [a] <;> norm_num

theorem Digits.integer (h : Digits x) (i : C) : ∃ k : ℤ, x i = k := by
  rcases h i with a|a|a
  · exact ⟨0,by simp [a]⟩
  · exact ⟨1,by simp [a]⟩
  exact ⟨2,by simp [a]⟩

theorem Digits.step (hx : Digits x) (hy : Digits y) {i : C} (lt : x i < y i) :
    x i + 1 ≤ y i := by
  obtain ⟨a,ha⟩ := hx.integer i
  obtain ⟨b,hb⟩ := hy.integer i
  rw [ha,hb] at lt ⊢
  exact_mod_cast Int.add_one_le_of_lt ((Int.cast_lt (R:=ℝ)).mp lt)

variable [Fintype C]

theorem Digits.score (hx : Digits x) (c : C → ℤ) : ∃ a : ℤ, decode c ⬝ᵥ x = a := by
  choose k hk using hx.integer
  refine ⟨∑ i, c i * k i,?_⟩
  simp only [dotProduct,decode,hk,Int.cast_sum,Int.cast_mul]

theorem Digits.score_step (hx : Digits x) (hy : Digits y) (lt : decode c ⬝ᵥ x < decode c ⬝ᵥ y) :
    decode c ⬝ᵥ x + 1 ≤ decode c ⬝ᵥ y := by
  obtain ⟨a,ha⟩ := hx.score c
  obtain ⟨b,hb⟩ := hy.score c
  rw [ha,hb] at lt ⊢
  exact_mod_cast Int.add_one_le_of_lt ((Int.cast_lt (R:=ℝ)).mp lt)

private theorem ternary_sum (m : ℕ) :
    ∑ i ∈ range m, (3:ℝ)^i * 2 = (3:ℝ)^m - 1 := by
  induction m with
  | zero => simp
  | succ k h => rw [sum_range_succ,h,pow_succ]; ring

theorem subcode (inj : Function.Injective r) (hx : Digits x) (S : Finset C)
    (low : ∀ i ∈ S, r i < m) :
    (∑ i ∈ S, serial r i * x i) ≤ (3:ℝ)^m - 1 := by
  have sub : S.image r ⊆ range m := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (low i hi)
  calc
    _ ≤ ∑ i ∈ S, (3:ℝ)^(r i)*2 :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hx.bounds i).2 (by positivity)
    _ = ∑ j ∈ S.image r, (3:ℝ)^j*2 := (sum_image (f:=fun j => (3:ℝ)^j*2) inj.injOn).symm
    _ ≤ ∑ j ∈ range m, (3:ℝ)^j*2 :=
      sum_le_sum_of_subset_of_nonneg sub fun _ _ _ => by positivity
    _ = _ := ternary_sum m

private theorem first_diff (inj : Function.Injective r) (hx : Digits x) (hy : Digits y)
    (i : C) (lt : x i < y i) (same : ∀ j, r i < r j → x j = y j) :
    serial r ⬝ᵥ x < serial r ⬝ᵥ y := by
  let S := univ.filter fun j => r j < r i
  have small := subcode (m:=r i) inj hx S fun _ h => (mem_filter.mp h).2
  have pos : 0 ≤ ∑ j ∈ S, serial r j * y j :=
    sum_nonneg fun j _ => mul_nonneg (by unfold serial; positivity) (hy.bounds j).1
  have out : i ∉ S := fun h => lt_irrefl _ (mem_filter.mp h).2
  have part : ∑ j ∈ univ \ insert i S, serial r j * x j =
      ∑ j ∈ univ \ insert i S, serial r j * y j := by
    apply sum_congr rfl
    intro j hj
    have h := (mem_sdiff.mp hj).2
    have ge : r i ≤ r j := le_of_not_gt fun p => h
      (mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,p⟩))
    rw [same j (lt_of_le_of_ne ge fun e => h (mem_insert.mpr (.inl (inj e.symm))))]
  unfold dotProduct
  rw [←sum_sdiff (subset_univ (insert i S)),part,
    ←sum_sdiff (subset_univ (insert i S)) (f:=fun j => serial r j * y j),
    add_lt_add_iff_left, sum_insert out,sum_insert out]
  have step := mul_le_mul_of_nonneg_left (hx.step hy lt) (show 0 ≤ serial r i by unfold serial; positivity)
  change (∑ j ∈ S, serial r j * x j) ≤ serial r i - 1 at small
  linarith only [step,small,pos]

theorem serial_inj (inj : Function.Injective r) (hx : Digits x) (hy : Digits y)
    (eq : serial r ⬝ᵥ x = serial r ⬝ᵥ y) : x = y := by
  by_contra ne
  obtain ⟨i,h⟩ := Function.ne_iff.mp ne
  obtain ⟨k,hk,last⟩ := exists_max_image (univ.filter fun j => x j ≠ y j) r
    ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩
  have later : ∀ j, r k < r j → x j = y j :=
    fun j hj => by_contra fun dif => hj.not_ge (last j (mem_filter.mpr ⟨mem_univ _,dif⟩))
  rcases lt_or_gt_of_ne (mem_filter.mp hk).2 with lt|gt
  · exact (first_diff inj hx hy k lt later).ne eq
  exact (first_diff inj hy hx k gt (fun j hj => (later j hj).symm)).ne eq.symm

end Reservations.Paper.DirectedLP
#print axioms Reservations.Paper.DirectedLP.serial_inj
