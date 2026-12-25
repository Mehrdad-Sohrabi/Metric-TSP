import CloudExteriorCanonical
import CloudExteriorRoots
import CloudExteriorCutTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Computing the failure probabilities of ancestor substitutions.
The probability of one trial is a sum of products without that trial.
Division by 1-r is avoided even for saturated rows. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open MetricTSP (edgeVec edgePairs)
set_option maxHeartbeats 1750000
set_option maxRecDepth 8600

def proper (n : ℕ) (P Q : Cell) := contained n P Q && !contained n Q P
def owns (n : ℕ) (D : Cells) (Q : Cell) (e : Pair) :=
  inside Q e && (D.filter fun B => proper n B Q && inside B e).isEmpty

def contribution (n : ℕ) (D : Cells) (P U Q : Cell) (e : Pair) :=
  owns (n+1) D Q e && outward P U e

def risk (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U Q : Cell) :=
  let z := ((edgePairs (n+1)).map fun e =>
    if contribution n D P U Q e then entry n xs e else 0).sum
  if proper (n+1) P Q then min 1 (max 0 (lam*z)) else 0

def nonnegProd (L : List ℚ) :=
  ((L.map fun x => x.num.toNat).prod:ℚ) / ((L.map Rat.den).prod:ℚ)

def noHit (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U : Cell) (R : Cells) :=
  nonnegProd (R.map fun Q => 1 - risk n xs lam D P U Q)

def without (n : ℕ) (D : Cells) (Q : Cell) :=
  D.filter fun B => !(contained n B Q && contained n Q B)

def oneHit (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U : Cell) :=
  (D.map fun Q => risk n xs lam D P U Q * noHit n xs lam D P U (without (n+1) D Q)).sum

def zones (n : ℕ) (D : Cells) := (D.map (members n)).toFinset

section Proof
open scoped Classical
variable (n : ℕ) (xs : List ℚ) (lam : ℚ) (D : Cells) (P U Q : Cell)

theorem proper_iff : proper n P Q = true ↔ members n P ⊂ members n Q := by
  simp only [proper,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,contained_iff]
  rfl

theorem owns_iff (e : Edge n) :
    owns n D Q (code e) = true ↔ e ∈ mergeLabels (zones n D) (members n Q) := by
  simp only [owns,Bool.and_eq_true,inside_renders _ _ _,List.isEmpty_iff,List.filter_eq_nil_iff,
    proper_iff,mergeLabels,mem_filter,zones,List.mem_toFinset,List.mem_map,not_and]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro h _ ⟨B,hB,rfl⟩
    exact h B hB
  exact fun h B hB => h _ ⟨B,hB,rfl⟩

theorem selected_sum (g : Pair → ℚ) {test : Pair → Bool} {Y : Finset (Label n)}
    (render : Renders test Y) (sub : Y ⊆ edgeFinset n) :
    (((edgePairs n).map fun e => if test e then g e else 0).sum:ℝ) =
      ∑ e ∈ Y, (g (code e):ℝ) := by
  have eq : (edgeFinset n).filter (· ∈ Y) = Y := by
    ext e
    rw [mem_filter]
    exact and_iff_right_of_imp (fun h => sub h)
  rw [sum_edges,Rat.cast_sum]
  simp only [apply_ite Rat.cast,Rat.cast_zero,render _,←sum_filter,eq]

theorem risk_eq :
    (risk n xs lam D P U Q:ℝ) =
      intensity (edgeVec (n+1) xs) lam (mergeLabels (zones (n+1) D))
        (members (n+1) P) (members (n+1) U) (members (n+1) Q) := by
  let Y := mergeLabels (zones (n+1) D) (members (n+1) Q) ∩
    outer (members (n+1) P) (members (n+1) U)
  have render : Renders (contribution n D P U Q) Y := fun e => by
    simp only [contribution,Bool.and_eq_true,owns_iff,outward_renders _ _ _ _,Y,mem_inter]
  have sub : Y ⊆ edgeFinset (n+1) := fun _ he => mem_filter.mpr ⟨mem_univ _,
    (mem_internalEdges.mp (mem_filter.mp (mem_inter.mp he).1).1).1⟩
  simp only [risk,apply_ite Rat.cast,proper_iff,intensity,Rat.cast_zero,Rat.cast_min,
    Rat.cast_max,Rat.cast_one,Rat.cast_mul,selected_sum _ (entry n xs) render sub,entry_real]
  <;> rfl

theorem nonnegProd_eq (S : List ℚ) (h : ∀ x ∈ S, 0 ≤ x) : nonnegProd S = S.prod := by
  induction S with
  | nil => simp [nonnegProd]
  | cons a S ih =>
    have hn : 0 ≤ a.num := Rat.num_nonneg.mpr (h a (List.mem_cons_self ..))
    have ha : (a.num.toNat:ℚ) / (a.den:ℚ) = a := by
      rw [← Int.cast_natCast,Int.toNat_of_nonneg hn,Rat.num_div_den]
    simp only [nonnegProd,List.map_cons,List.prod_cons,Nat.cast_mul,←div_mul_div_comm,ha]
    exact congrArg (a * ·) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem noHit_eq {R : Cells} (nd : (R.map (members (n+1))).Nodup) :
    (noHit n xs lam D P U R:ℝ) = Trial.none (zones (n+1) R)
      (intensity (edgeVec (n+1) xs) lam (mergeLabels (zones (n+1) D))
        (members (n+1) P) (members (n+1) U)) := by
  rw [noHit,nonnegProd_eq,Trial.none,zones,List.prod_toFinset _ nd,Rat.cast_list_prod]
  · simp only [List.map_map,Function.comp_def,Rat.cast_sub,Rat.cast_one,risk_eq]
  intro x hx
  obtain ⟨B,_,rfl⟩ := List.mem_map.mp hx
  apply sub_nonneg.mpr
  unfold risk
  split
  · exact min_le_left ..
  exact zero_le_one

theorem without_eq :
    (without n D Q).map (members n) =
      (D.map (members n)).filter (fun P => decide (P ≠ members n Q)) := by
  induction D with
  | nil => rfl
  | cons B D ih =>
    have h : (!(contained n B Q && contained n Q B)) =
        decide (members n B ≠ members n Q) := by
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.not_eq_true',←Bool.not_eq_true,Bool.and_eq_true,contained_iff,
        decide_eq_true_eq,Ne,Finset.Subset.antisymm_iff]
    unfold without at ih ⊢
    rw [List.filter_cons,h,List.map_cons,List.filter_cons]
    split <;> simp only [List.map_cons,ih]

theorem oneHit_eq (nd : (D.map (members (n+1))).Nodup) :
    (oneHit n xs lam D P U:ℝ) = Trial.once (zones (n+1) D)
      (intensity (edgeVec (n+1) xs) lam (mergeLabels (zones (n+1) D))
        (members (n+1) P) (members (n+1) U)) := by
  rw [oneHit,Trial.once,zones,List.sum_toFinset _ nd,Rat.cast_list_sum,List.map_map,List.map_map]
  congr 1
  refine List.map_congr_left fun B _ => ?_
  have hh : ((without (n+1) D B).map (members (n+1))).Nodup := by
    rw [without_eq]
    exact nd.filter _
  have eq : zones (n+1) (without (n+1) D B) =
      (zones (n+1) D).erase (members (n+1) B) := by
    rw [zones,without_eq]
    ext V
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq,mem_erase,zones,and_comm]
  simp only [Function.comp_apply,Rat.cast_mul,risk_eq,noHit_eq _ _ _ _ _ _ hh,eq]
  <;> rfl

end Proof
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.oneHit_eq
