import CloudKeepEdgeTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Div
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Exact sampling of prescribed fair linear tests.  A bit is
included precisely when doing so increases the number of newly
settled tests that it hits. Each row is settled at its top bit. -/
namespace Reservations.Paper.Fair
set_option maxHeartbeats 1100000
set_option maxRecDepth 6900

abbrev Bits := List ℕ
abbrev Rows := List Bits

def hit (x t : Bits) : Bool := ((t.filter x.contains).length % 2 == 1)

def settled (k : ℕ) (t : Bits) : Bool := t.all (fun i => decide (i < k))

def layer (k : ℕ) (T : Rows) := T.filter fun t => settled (k+1) t && t.contains k

def hits (x : Bits) (T : Rows) := (T.filter (hit x)).length

def update (T : Rows) (x : Bits) (k : ℕ) :=
  let S := layer k T
  if 2 * hits x S < S.length then k :: x else x

def half (n : ℕ) (T : Rows) := (List.range n).foldl (update T) []

def xorBits (n : ℕ) (x y : Bits) :=
  (List.range n).filter fun i => x.contains i ^^ y.contains i

def eligible (n : ℕ) (T : Rows) := T.filter (settled n)

def Valid (n : ℕ) (T : Rows) : Prop :=
  ∀ t ∈ T, t ≠ [] ∧ t.Nodup ∧ settled n t = true

theorem settled_iff (k : ℕ) (t : Bits) : settled k t = true ↔ ∀ i ∈ t, i < k := by
  simp [settled]

theorem hit_cons (x : Bits) (i : ℕ) (t : Bits) :
    hit x (i :: t) = (x.contains i ^^ hit x t) := by
  unfold hit
  cases h : x.contains i
  · simp only [List.filter_cons,h] <;> simp
  apply Bool.eq_iff_iff.mpr
  simp only [List.filter_cons,h] <;> simp
  omega

theorem hit_ignore (x : Bits) (k : ℕ) (t : Bits) (ht : k ∉ t) :
    hit (k::x) t = hit x t := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    simp only [List.mem_cons,not_or] at ht
    rw [hit_cons,hit_cons,ih ht.2]
    simp [Ne.symm ht.1,ht.1]

theorem hit_toggle (x : Bits) (k : ℕ) (t : Bits)
    (hx : k ∉ x) (hd : t.Nodup) (ht : k ∈ t) :
    hit (k::x) t = !hit x t := by
  induction t with
  | nil => contradiction
  | cons i t ih =>
    rw [hit_cons,hit_cons]
    obtain ⟨hn,nd⟩ := List.nodup_cons.mp hd
    rcases List.mem_cons.mp ht with h|h
    · subst i
      rw [hit_ignore x k t hn]
      simp [hx]
    have ne : i ≠ k := by rintro rfl;exact hn h
    rw [ih nd h]
    simp [ne,Ne.symm ne]

theorem hit_xor (n : ℕ) (x y t : Bits) (h : settled n t = true) :
    hit (xorBits n x y) t = (hit x t ^^ hit y t) := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    obtain ⟨hi,ht⟩ := (show i < n ∧ settled n t = true from
      by simpa [settled] using h)
    have e : (xorBits n x y).contains i = (x.contains i ^^ y.contains i) := by
      apply Bool.eq_iff_iff.mpr
      simp [xorBits,hi]
    rw [hit_cons,hit_cons,hit_cons,e,ih ht]
    cases x.contains i <;> cases y.contains i <;> cases hit x t <;> cases hit y t <;> rfl

theorem hit_disjoint (x t : Bits) (h : ∀ i ∈ t, i ∉ x) : hit x t = false := by
  induction t with
  | nil => rfl
  | cons i t ih =>
    simp only [List.forall_mem_cons] at h
    rw [hit_cons,ih h.2]
    simp [h.1]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.hit_xor
#print axioms Reservations.Paper.Fair.hit_toggle
