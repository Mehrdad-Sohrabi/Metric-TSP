import CloudCoverFairStep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! If a new mask is adjoined, all its translates are included with
their multiplicities. Every test seen at least once is exactly fair.
A cap on expansion bounds arbitrary states, even on malformed input. -/
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1300000
set_option maxRecDepth 7800

def count (t : Bits) (W : Rows) := (W.filter fun x => hit x t).length

def pending (T W : Rows) := T.filter fun t => count t W == 0

def extend (n : ℕ) (x : Bits) (W : Rows) := W ++ W.map (xorBits n x)

def step (p : ℕ × Rows) (W : Rows) :=
  if W.length ≤ p.2.length then extend p.1 (half p.1 (pending p.2 W)) W else W

def worlds (n : ℕ) (T : Rows) := (step (n,T))^[T.length] [[]]

def Balanced (T W : Rows) : Prop :=
  ∀ t ∈ T, count t W = 0 ∨ 2 * count t W = W.length

theorem count_empty (t : Bits) : count t [[]] = 0 := by
  have hh := hit_disjoint [] t (by simp)
  simp [count,hh]

theorem pending_mem (t : Bits) (T W : Rows) :
    t ∈ pending T W ↔ t ∈ T ∧ count t W = 0 := by
  simp [pending]

theorem extend_length (n : ℕ) (x : Bits) (W : Rows) :
    (extend n x W).length = 2 * W.length := by simp [extend,two_mul]

variable {n : ℕ} {T W : Rows} {t : Bits}

theorem count_extend (x : Bits) (W : Rows) (ht : settled n t = true) :
    count t (extend n x W) = if hit x t then W.length else 2 * count t W := by
  unfold count extend
  rw [List.filter_append,List.length_append,List.filter_map,List.length_map]
  have he : ((fun y => hit y t) ∘ xorBits n x) = fun y => hit x t ^^ hit y t :=
    funext fun y => hit_xor n x y t ht
  rw [he]
  cases h : hit x t
  · simp [two_mul]
  simp only [Bool.true_xor,if_true]
  rw [← List.length_append]
  exact (List.filter_append_perm ..).length_eq

theorem Balanced.extend (v : Valid n T) (h : Balanced T W) (x : Bits) :
    Balanced T (Fair.extend n x W) := by
  intro t ht
  rw [count_extend _ _ (v t ht).2.2,extend_length]
  split
  · exact .inr rfl
  rcases h t ht with h|h <;> omega

theorem pending_extend (v : Valid n T) (hn : 0 < W.length) (x : Bits) :
    pending T (extend n x W) = (pending T W).filter (fun t => !hit x t) := by
  unfold pending
  rw [List.filter_filter]
  refine List.filter_congr fun t ht => ?_
  rw [count_extend _ _ (v t ht).2.2]
  cases hit x t <;> simp [hn.ne',Nat.mul_eq_zero]

theorem shrink (v : Valid n T) (hn : 0 < W.length) :
    2 * (pending T (extend n (half n (pending T W)) W)).length ≤ (pending T W).length := by
  let S := pending T W
  let x := half n S
  have hs : Valid n S := fun t ht => v t ((pending_mem ..).mp ht).1
  have h := hit_half hs
  have eq := (List.filter_append_perm (hit x) S).length_eq
  rw [List.length_append] at eq
  rw [pending_extend v hn]
  change S.length ≤ 2 * (S.filter (hit x)).length at h
  change 2 * (S.filter (fun t => !hit x t)).length ≤ S.length
  omega

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.shrink
