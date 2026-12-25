import CloudCoverCompressionDirection
import CloudCoverExact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Find a dependence between observation vectors. For each coordinate
j, maximize its coefficient subject to the homogeneous constraints and
the single bound t_j ≤ 1. The optimum is either zero or one. -/
namespace Reservations.Paper.Fair.Search.DirectionAffine
open Finset Matrix DirectedLP SmallCut
set_option maxHeartbeats 1800000
set_option maxRecDepth 9700

def entry (n : ℕ) (v : Search.Tags) (k i : ℕ) : ℤ :=
  if decide (k = n) || (v.getD i []).getD k false then 1 else 0

def signedRow (n : ℕ) (v : Search.Tags) (k : ℕ) (a : ℤ) : SmallCut.Record :=
  (vec v.length (fun i => a * entry n v k i),0)

def equalities (n : ℕ) (v : Search.Tags) : List SmallCut.Record :=
  (List.range (n+1)).flatMap fun k => [signedRow n v k 1,signedRow n v k (-1)]

def boundRow (m j : ℕ) : SmallCut.Record := (vec m (oneAt j),1)

def price (m j : ℕ) : List ℤ := vec m fun i => (-1)*oneAt j i

def job (n : ℕ) (v : Search.Tags) (j : ℕ) : LPJob :=
  ((v.length,boundRow v.length j :: equalities n v),price v.length j)

def attempt (n : ℕ) (v : Search.Tags) (j : ℕ) : List (List ℚ) :=
  let xs := solve (job n v j)
  if decide (0 < xs.getD j 0) then [xs] else []

def choose (n : ℕ) (v : Search.Tags) :=
  ((List.range v.length).flatMap (attempt n v)).headD []

def clearTo (m : ℕ) (xs : List ℚ) := integerize ((List.range m).map fun i => xs.getD i 0)

def splitInt (z : ℤ) : Pair := (z.toNat,((-1)*z).toNat)

noncomputable section
open scoped Classical
variable (n : ℕ) (v : Search.Tags)

def Normal (x : Fin v.length → ℝ) : Prop :=
  ∀ k ≤ n, (∑ i : Fin v.length, (entry n v k i.val : ℝ)*x i) = 0

theorem row_iff (x : Fin v.length → ℝ) (k : ℕ) (a : ℤ) :
    satisfies x (signedRow n v k a) ↔
    (a:ℝ) * (∑ i : Fin v.length, (entry n v k i.val : ℝ)*x i) ≤ 0 := by
  simp only [satisfies,signedRow,evaluate_vec,Int.cast_mul,Int.cast_zero,mul_assoc,mul_sum]

theorem normal_iff (x : Fin v.length → ℝ) :
    x ∈ feasible v.length (equalities n v) ↔ Normal n v x := by
  constructor
  · intro hx k hk
    have hp := hx _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),
      List.mem_cons_self⟩)
    have hm := hx _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr (Nat.lt_succ_of_le hk),
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
    rw [row_iff] at hp hm
    norm_num at hp hm
    linarith only [hp,hm]
  intro hx a ha
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · rw [row_iff,hx k (Nat.le_of_lt_succ (List.mem_range.mp hk)),mul_zero]
  · rw [row_iff,hx k (Nat.le_of_lt_succ (List.mem_range.mp hk)),mul_zero]

theorem feasible_iff (j : Fin v.length) (x : Fin v.length → ℝ) :
    x ∈ feasible v.length (boundRow v.length j.val :: equalities n v) ↔
      x j ≤ 1 ∧ Normal n v x := by
  have e : satisfies x (boundRow v.length j.val) ↔ x j ≤ 1 := by
    simp only [satisfies,boundRow,evaluate_vec,coordinate,Int.cast_one]
  rw [← normal_iff,← e]
  exact List.forall_mem_cons

theorem objective_eq (j : Fin v.length) (x : Fin v.length → ℝ) :
    objective (price v.length j.val) ⬝ᵥ x = -x j := by
  change evaluate x _ = _
  rw [price,evaluate_vec]
  simp only [Int.cast_neg,neg_mul,one_mul,sum_neg_distrib,coordinate]

theorem nonzero_row (hn : n+1 < v.length) :
    ∃ (x : Fin v.length → ℝ) (j : Fin v.length), Normal n v x ∧ x j ≠ 0 := by
  let obs : Fin v.length → Fin (n+1) → ℝ := fun i k => entry n v k.val i.val
  have hd : ¬LinearIndependent ℝ obs := by
    intro h
    have hg := h.fintype_card_le_finrank
    simp only [Fintype.card_fin,Module.finrank_pi] at hg
    exact hn.not_ge hg
  rw [Fintype.linearIndependent_iff] at hd
  push Not at hd
  obtain ⟨x,hx,j,hj⟩ := hd
  refine ⟨x,j,?_,hj⟩
  intro k hk
  have e := congrFun hx (⟨k,by omega⟩ : Fin (n+1))
  simpa only [Finset.sum_apply,Pi.smul_apply,Pi.zero_apply,smul_eq_mul,obs,mul_comm] using e

variable {n v}

theorem Normal.scale {x : Fin v.length → ℝ} (hx : Normal n v x) (c : ℝ) :
    Normal n v (fun i => x i * c) := by
  intro k hk
  simp only [← mul_assoc,← sum_mul,hx k hk,zero_mul]

def Found (n : ℕ) (v : Search.Tags) (xs : List ℚ) : Prop :=
  Normal n v (atIndex xs) ∧ ∃ j : Fin v.length, 0 < atIndex xs j

theorem normalized {j : Fin v.length} {x : Fin v.length → ℝ}
    (hx : Normal n v x) (hn : x j ≠ 0) : ∃ y, Normal n v y ∧ y j = 1 :=
  ⟨_,hx.scale (x j)⁻¹,mul_inv_cancel₀ hn⟩

theorem has_optimum (j : Fin v.length) :
    ∃ x, TDI.minimizes (feasible v.length (boundRow v.length j.val :: equalities n v))
      (objective (price v.length j.val)) x := by
  by_cases he : ∃ y, Normal n v y ∧ y j = 1
  · obtain ⟨y,hy,he⟩ := he
    refine ⟨y,(feasible_iff n v j _).mpr ⟨he.le,hy⟩,?_⟩
    intro z hz
    rw [objective_eq,objective_eq,he]
    exact neg_le_neg ((feasible_iff n v j _).mp hz).1
  have h₀ : Normal n v 0 := by intro k _; simp
  refine ⟨0,(feasible_iff n v j _).mpr ⟨by simp,h₀⟩,?_⟩
  intro z hz
  have h : z j = 0 := by
    by_contra hn
    exact he (normalized ((feasible_iff n v j _).mp hz).2 hn)
  rw [objective_eq,objective_eq,h,Pi.zero_apply]

theorem best (j : Fin v.length) :
    let a := atIndex (solve (job n v j.val))
    Normal n v a ∧ ∀ y, Normal n v y → y j = 1 → 1 ≤ a j := by
  have h := solve_exact _ _ _ (has_optimum (n:=n) j)
  refine ⟨((feasible_iff n v j _).mp h.1).2,?_⟩
  intro y hy he
  have le := h.2 y ((feasible_iff n v j _).mpr ⟨he.le,hy⟩)
  rw [objective_eq,objective_eq,he,neg_le_neg_iff] at le
  exact le

end
end Reservations.Paper.Fair.Search.DirectionAffine
#print axioms Reservations.Paper.Fair.Search.DirectionAffine.best
