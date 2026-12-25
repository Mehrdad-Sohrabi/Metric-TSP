import CloudDirectionLP
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Choose the first nonzero dependence and clear its denominators. -/
namespace Reservations.Paper.Fair.Search
open Finset DirectedLP SmallCut
set_option maxHeartbeats 350000
set_option maxRecDepth 9700

def affineDirection : Direction := fun n v =>
  (DirectionAffine.clearTo v.length (DirectionAffine.choose n v)).map DirectionAffine.splitInt

attribute [local irreducible] solve DirectionAffine.job DirectionAffine.choose

noncomputable section
namespace DirectionAffine
variable {n : ℕ} {v : Search.Tags}

theorem choose_spec (hn : n+1 < v.length) : Found n v (choose n v) := by
  obtain ⟨x,j,hx,hj⟩ := nonzero_row n v hn
  obtain ⟨y,hy,he⟩ := normalized hx hj
  have hp := (best (n:=n) j).2 y hy he
  have hg : 0 < (solve (job n v j.val)).getD j.val 0 := by
    have hg : (0:ℝ) < atIndex (solve (job n v j.val)) j := lt_of_lt_of_le zero_lt_one hp
    exact Rat.cast_pos.mp hg
  have hm : solve (job n v j.val) ∈ (List.range v.length).flatMap (attempt n v) := by
    exact List.mem_flatMap.mpr ⟨j.val,List.mem_range.mpr j.isLt,by simp only [attempt,decide_eq_true_eq,ite_eq_left hg,List.mem_singleton]⟩
  have hh : choose n v ∈ (List.range v.length).flatMap (attempt n v) := by
    unfold choose
    cases eq : (List.range v.length).flatMap (attempt n v) with
    | nil => rw [eq] at hm; contradiction
    | cons a l => exact List.mem_cons_self
  obtain ⟨k,hk,h⟩ := List.mem_flatMap.mp hh
  let i : Fin v.length := ⟨k,List.mem_range.mp hk⟩
  simp only [attempt,decide_eq_true_eq] at h
  split at h
  next hpos =>
    rw [List.mem_singleton] at h
    rw [h]
    exact ⟨(best (n:=n) i).1,i,Rat.cast_pos.mpr hpos⟩
  contradiction

theorem splitInt_eq (z : ℤ) :
    ((splitInt z).1:ℝ) - ((splitInt z).2:ℝ) = z := by
  unfold splitInt
  simp only [neg_mul,one_mul]
  have he : (z.toNat:ℤ) - ((-z).toNat:ℤ) = z := by omega
  exact_mod_cast he

def scaleOf (m : ℕ) (xs : List ℚ) := denominator ((List.range m).map fun i => xs.getD i 0)

theorem cleared (m : ℕ) (xs : List ℚ) (i : Fin m) :
    diffAt ((clearTo m xs).map splitInt) i.val =
      atIndex xs i * (scaleOf m xs : ℝ) := by
  have hm : xs.getD i.val 0 ∈ (List.range m).map (fun t => xs.getD t 0) :=
    List.mem_map.mpr ⟨i.val,List.mem_range.mpr i.isLt,rfl⟩
  have he := clear_value hm
  simp only [clearTo,integerize,diffAt,List.getD_eq_getElem?_getD,List.getElem?_map,
    List.getElem?_range i.isLt,Option.map_some,Option.getD_some,atIndex,scaleOf] at he ⊢
  rw [splitInt_eq,he,mul_comm]

theorem sum_bits (m : ℕ) (f : ℕ → ℝ) :
    ((List.range m).map f).sum = ∑ i : Fin m, f i.val := by
  rw [Fin.sum_univ_eq_sum_range,← List.sum_toFinset _ List.nodup_range]
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext i
  simp

theorem direction_length (n : ℕ) (v : Search.Tags) : (affineDirection n v).length = v.length := by
  simp [affineDirection,clearTo,integerize]
end DirectionAffine

theorem affineDirection_exact : DirectionExact affineDirection := by
  constructor
  intro n v hn _
  let z := affineDirection n v
  have h := DirectionAffine.choose_spec hn
  obtain ⟨j,hj⟩ := h.2
  have he := h.1.scale (DirectionAffine.scaleOf v.length (DirectionAffine.choose n v) : ℝ)
  have hN : DirectionAffine.Normal n v (fun i : Fin v.length => diffAt z i.val) := by
    unfold z affineDirection
    simp only [DirectionAffine.cleared]
    exact he
  refine ⟨DirectionAffine.direction_length _ _,⟨j.val,j.isLt,?_⟩,?_,?_⟩
  · rw [affineDirection,DirectionAffine.cleared _ _ j]
    exact mul_pos hj (Nat.cast_pos.mpr (denominator_pos _))
  · rw [DirectionAffine.sum_bits]
    simpa only [DirectionAffine.entry,decide_true,Bool.true_or,ite_true,Int.cast_one,one_mul]
      using hN n le_rfl
  intro k hk
  rw [DirectionAffine.sum_bits]
  simpa only [DirectionAffine.entry,decide_eq_false hk.ne,Bool.false_or,ite_mul,Int.cast_ite,
    Int.cast_one,Int.cast_zero,one_mul,zero_mul] using hN k hk.le

end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.affineDirection_exact
