import MetricTSP.Algorithm.Edges
import Reservations.CloudExteriorRational

/-! Integer representation of rational Gibbs weights. Each occurrence of
an edge divides its weight by 1+1/D. Multiply every edge by (D+1) per
iteration. The resulting common factor per tree cancels in every marginal.
The denominator uses one weighted tree count, the numerator its difference
with the count after deleting the queried edge. -/
namespace Reservations.Exterior.Code
open TSPGap Finset Trees
open MetricTSP (edgePairs edgeOfIdx edgeEntry edgeVec)
set_option maxHeartbeats 1800000
variable {n : ℕ}

abbrev Pair := ℕ × ℕ
abbrev Counter := ℕ × List ℕ → ℤ

def code : Edge n → Pair :=
  Sym2.lift ⟨fun i j => (min i.val j.val,max i.val j.val),
    fun _ _ => Prod.ext (min_comm _ _) (max_comm _ _)⟩

@[simp] theorem code_mk (u v : Fin n) :
    code s(u,v) = (min u.val v.val,max u.val v.val) := rfl

theorem code_injective (n : ℕ) : Function.Injective (@code n) := by
  intro e f h
  induction e using Sym2.ind with
  | _ i j =>
    induction f using Sym2.ind with
    | _ u v =>
      rw [Sym2.eq_iff]
      simp only [code_mk,Prod.mk.injEq] at h
      simp only [Fin.ext_iff]
      omega

def order (n : ℕ) : List (Edge n) := List.ofFn (edgeOfIdx n)

theorem code_order (n : ℕ) : (order n).map code = edgePairs n := by
  apply List.ext_getElem
  · simp [order]
  intro i _ hi
  have he := MetricTSP.mem_edgePairs_prod.mp (List.getElem_mem hi)
  simp only [order,List.getElem_map,List.getElem_ofFn,edgeOfIdx,code_mk,
    min_eq_left he.1.le,max_eq_right he.1.le]

theorem in_order (e : Edge n) : e ∈ order n ↔ e ∈ edgeFinset n := by
  simp only [order,List.mem_ofFn]
  exact ⟨fun ⟨i,eq⟩ => eq ▸ MetricTSP.edgeOfIdx_mem_completeEdges n i,
    fun h => MetricTSP.exists_edgeOfIdx_eq h⟩

def target (xs : List ℚ) (e : Edge n) : ℚ :=
  edgeEntry (n+1) xs (code e).1 (code e).2

theorem target_cast (xs : List ℚ) (e : Edge n) :
    (target xs e:ℝ) = internal (edgeVec (n+1) xs) e := by
  induction e using Sym2.ind with
  | _ u v =>
    change (edgeEntry (n+1) xs (min u.val v.val) (max u.val v.val) : ℝ) =
      (edgeEntry (n+1) xs u.val v.val : ℝ)
    rcases le_total u.val v.val with h | h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h,MetricTSP.edgeEntry_comm]

def Counts (counter : Counter) : Prop :=
  ∀ (n : ℕ) (f : Pair → ℕ),
    (counter (n,(edgePairs n).map f):ℚ) =
      ∑ T : Sample n, ∏ e ∈ T.val, (f (code e):ℚ)

def factor (n : ℕ) (e a : Pair) : ℕ :=
  if e = a then denominator n else denominator n + 1

def weight (n : ℕ) (l : List Pair) (e : Pair) : ℕ :=
  (l.map (factor n e)).prod

def scale (n k : ℕ) : ℚ := (((denominator n : ℚ)+1)^(n-1))^k

theorem scale_pos (n k : ℕ) : 0 < scale n k := by unfold scale; positivity

theorem factor_eq (e a : Edge n) :
    (factor n (code e) (code a):ℚ) =
      ((denominator n:ℚ)+1) * (if e = a then (1 + increment n)⁻¹ else 1) := by
  by_cases h : e = a
  · rw [h]
    simp only [factor,ite_true,increment]
    have hd : (0:ℚ) < denominator n := Nat.cast_pos.mpr (denominator_pos _)
    field_simp
  simp [factor,h,(code_injective n).ne h]

theorem weight_eq (l : List (Edge n)) (T : Sample n) :
    (∏ e ∈ T.val, (weight n (l.map code) (code e):ℚ)) =
      scale n l.length * Trees.treeWeight l T := by
  induction l with
  | nil => simp [weight,scale,Trees.treeWeight]
  | cons a l ih =>
    have step (e : Edge n) :
        (weight n ((a::l).map code) (code e):ℚ) =
          (((denominator n:ℚ)+1) * (if e = a then (1 + increment n)⁻¹ else 1)) *
            (weight n (l.map code) (code e):ℚ) := by
      rw [← factor_eq]
      simp [weight]
    simp_rw [step]
    rw [prod_mul_distrib,prod_mul_distrib,prod_const,(mem_treeFamily.mp T.property).2.1,ih]
    by_cases ha : a ∈ T.val <;>
      simp [Trees.treeWeight,scale,ha,pow_succ] <;> ring

def countAll (counter : Counter) (n : ℕ) (l : List Pair) : ℤ :=
  counter (n,(edgePairs n).map (weight n l))

def countWithout (counter : Counter) (n : ℕ) (l : List Pair) (a : Pair) : ℤ :=
  counter (n,(edgePairs n).map (fun e => if e = a then 0 else weight n l e))

def evaluate (counter : Counter) (n : ℕ) (l : List Pair) (a : Pair) : ℚ :=
  ((countAll counter n l : ℚ) - (countWithout counter n l a : ℚ)) / (countAll counter n l : ℚ)

theorem evaluate_eq {counter : Counter} (spec : Counts counter) (l : List (Edge n)) (a : Edge n) :
    evaluate counter n (l.map code) (code a) = marginal l a := by
  have full : (countAll counter n (l.map code):ℚ) =
      scale n l.length * ∑ T : Sample n, Trees.treeWeight l T := by
    rw [countAll,spec,mul_sum]
    exact sum_congr rfl fun T _ => weight_eq l T
  have diff : (countAll counter n (l.map code):ℚ) -
      (countWithout counter n (l.map code) (code a):ℚ) =
      scale n l.length * ∑ T : Sample n, if a ∈ T.val then Trees.treeWeight l T else 0 := by
    rw [countAll,countWithout,spec,spec,← sum_sub_distrib,mul_sum]
    refine sum_congr rfl fun T _ => ?_
    by_cases ha : a ∈ T.val
    · rw [ite_eq_left_iff.mpr (fun h => absurd ha h),weight_eq,prod_eq_zero ha (by simp),sub_zero]
    · rw [ite_eq_right ha,mul_zero,sub_eq_zero]
      refine prod_congr rfl fun e he => ?_
      have h : code e ≠ code a := (code_injective n).ne (fun eq => ha (eq ▸ he))
      simp [h]
  rw [evaluate,diff,full,mul_div_mul_left _ _ (scale_pos _ _).ne']
  rfl

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.evaluate_eq
