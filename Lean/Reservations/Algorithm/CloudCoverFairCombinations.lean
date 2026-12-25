import CloudCoverFairBalance
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! It suffices to balance all sums of at most k prescribed
linear forms. For fixed k this list has polynomial size, and the
independent coordinates may include orientation or padding coins. -/
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1400000
set_option maxRecDepth 7500

def combinations (n : ℕ) (L : Rows) : ℕ → Rows
  | 0 => [[]]
  | k+1 => ([] :: L).flatMap fun r => (combinations n L k).map (xorBits n r)

def tests (n : ℕ) (L : Rows) (k : ℕ) :=
  (combinations n L k).filter (fun r => !r.isEmpty)

def sample (n : ℕ) (L : Rows) (k : ℕ) := worlds n (tests n L k)

def support (n : ℕ) (r : Bits) := (List.range n).filter r.contains

def eval (n : ℕ) (x r : Bits) := hit r (support n x)

theorem combinations_size (n : ℕ) (L : Rows) (k : ℕ) :
    (combinations n L k).length = (L.length + 1)^k := by
  induction k with
  | zero => simp [combinations]
  | succ k ih =>
    have h (R : Rows) : (R.flatMap fun r => (combinations n L k).map (xorBits n r)).length =
        R.length * (L.length+1)^k := by
      induction R with
      | nil => simp
      | cons a R hR =>
        rw [List.flatMap_cons,List.length_append,List.length_map,hR,ih,List.length_cons,
          Nat.succ_mul,Nat.add_comm]
    rw [combinations,h,List.length_cons,pow_succ']

theorem support_iff (n : ℕ) (r : Bits) (i : ℕ) :
    i ∈ support n r ↔ i < n ∧ i ∈ r := by simp [support]

theorem support_settled (n : ℕ) (r : Bits) : settled n (support n r) = true :=
  (settled_iff ..).mpr fun i hi => ((support_iff ..).mp hi).1

theorem support_fixed (n : ℕ) (L : Rows) (k : ℕ) (r : Bits)
    (hr : r ∈ combinations n L k) : support n r = r := by
  cases k with
  | zero =>
    simp only [combinations,List.mem_singleton] at hr
    simp [hr,support]
  | succ k =>
    obtain ⟨u,hu,hw⟩ := List.mem_flatMap.mp hr
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp hw
    unfold support xorBits
    apply List.filter_congr
    intro i hi
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.mem_filter]
    exact and_iff_right hi

theorem valid_tests (n : ℕ) (L : Rows) (k : ℕ) : Valid n (tests n L k) := by
  intro t ht
  obtain ⟨h,hh⟩ := List.mem_filter.mp ht
  have eq := support_fixed n L k t h
  refine ⟨fun he => by simp [he] at hh,?_,?_⟩
  · rw [← eq]
    exact (List.nodup_range).filter _
  · exact eq ▸ support_settled n t

theorem sample_size (n : ℕ) (L : Rows) (k : ℕ) :
    0 < (sample n L k).length ∧ (sample n L k).length ≤ 2 * (L.length+1)^k + 1 := by
  obtain ⟨lo,hi⟩ := world_bound (valid_tests n L k)
  refine ⟨lo,hi.trans ?_⟩
  rw [← combinations_size n]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _
    (List.length_filter_le _ _)) _

theorem eval_zero (n : ℕ) (x : Bits) : eval n x [] = false := by
  exact hit_disjoint [] _ (by simp)

theorem eval_add (n : ℕ) (x r s : Bits) :
    eval n x (xorBits n r s) = (eval n x r ^^ eval n x s) :=
  hit_xor n r s _ (support_settled n x)

theorem eval_eq (n : ℕ) (x r : Bits) (e : support n r = r) :
    eval n x r = hit x r := by
  have eq : (support n x).filter r.contains = (support n r).filter x.contains := by
    simp only [support,List.filter_filter]
    exact List.filter_congr fun i _ => Bool.and_comm _ _
  rw [e] at eq
  unfold eval hit
  rw [eq]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.valid_tests
#print axioms Reservations.Paper.Fair.sample_size
