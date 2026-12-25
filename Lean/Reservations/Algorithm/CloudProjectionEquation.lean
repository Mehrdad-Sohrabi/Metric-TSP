import CloudProjectionCoordinates
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Equations for one side of a candidate bridge

Tags zero and one force the near and far conditions. A free slot uses
its own side bit. All coordinate equations of a slot use that same bit.
-/
namespace Reservations.Paper.Fair.Search.Affine
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 1800000
set_option maxRecDepth 11000

def entry (i k : ℕ) : Key := (1,[i,k])
def flag (x : Bits) : Key := (2,x)
def shift (b : ℕ) (x : Bits) : Key := (3+b,x)
def addIf (yes : Bool) (k : Key) (s : EqRow) : EqRow := if yes then k :: s else s

def localEq (x : Bits) (b i : ℕ) :=
  addIf (x.contains i && b != 0) (if b == 1 then one else flag x) (x.map (entry i))

def rowEq (c x : Bits) (b i : ℕ) :=
  addIf (c.contains i) (shift b x) (localEq x b i)

def block (w : ℕ) (c x : Bits) (b : ℕ) :=
  (List.range w).map (rowEq c x b)

noncomputable section
open scoped Classical
variable {A : Type} [AddCommGroup A] [Module F A] {I J : Type} {D : System I J A}
    {x c : A} {i b : ℕ}

def weight (v : Key → F) (b : ℕ) (x : Bits) : F :=
  if b = 0 then 0 else if b = 1 then 1 else v (flag x)

def mat (v : Key → F) (i k : ℕ) := v (entry i k)

theorem cost_cons (v : Key → F) {k : Key} {s : EqRow} (h : k ∉ s) :
    cost v (k :: s) = v k + cost v s := by
  rw [cost,List.toFinset_cons,sum_insert (by simpa using h)]
  rfl

theorem cost_entry (v : Key → F) (x : Bits) (i : ℕ) :
    cost v (x.map (entry i)) = ∑ k ∈ x.toFinset, mat v i k := by
  have eq : (x.map (entry i)).toFinset = x.toFinset.image (entry i) := by
    ext
    simp
  rw [cost,eq,sum_image]
  · rfl
  intro a _ b _ h
  simpa [entry] using h

theorem cost_local (v : Key → F) (hv : v one = 1) (hx : D.Below D.n x) (b i : ℕ) :
    cost v (localEq (queryAt D D.n x) b i) =
      weight v b (queryAt D D.n x) * D.test i x +
        ∑ k ∈ (queryAt D D.n x).toFinset, mat v i k := by
  let r := queryAt D D.n x
  have h₁ : one ∉ r.map (entry i) := by simp [entry,one]
  have h₂ : flag r ∉ r.map (entry i) := by simp [entry,flag]
  have bit := query_contains hx i
  change cost v (localEq r b i) = weight v b r * D.test i x + ∑ k ∈ r.toFinset, mat v i k
  change r.contains i = true ↔ D.test i x = 1 at bit
  rw [localEq,addIf]
  by_cases e : r.contains i = true
  · have a := bit.mp e
    rw [List.contains_iff_mem] at e
    by_cases h0 : b = 0
    · simp [h0,weight,cost_entry]
    by_cases h1 : b = 1
    · simp [h1,e,weight,cost_cons v h₁,hv,cost_entry,a]
    simp [h1,h0,e,weight,cost_cons v h₂,cost_entry,a]
  have a := (binary (D.test i x)).resolve_right fun h => e (bit.mpr h)
  rw [List.contains_iff_mem] at e
  simp [e,a,cost_entry]

theorem row_iff (v : Key → F) (hv : v one = 1)
    (hc : D.Below D.n c) (hx : D.Below D.n x) (b i : ℕ) :
    cost v (rowEq (queryAt D D.n c) (queryAt D D.n x) b i) = 0 ↔
      (∑ k ∈ (queryAt D D.n x).toFinset, mat v i k) =
      D.test i (weight v b (queryAt D D.n x) • x + v (shift b (queryAt D D.n x)) • c) := by
  let r := queryAt D D.n x
  have h : shift b r ∉ localEq r b i := by
    unfold localEq addIf
    have off : shift b r ∉ r.map (entry i) := by
      intro h
      obtain ⟨k,_,eq⟩ := List.mem_map.mp h
      have bad : 1 = 3 + b := congrArg Prod.fst eq
      omega
    split
    · rw [List.mem_cons,not_or]
      refine ⟨?_,off⟩
      split <;> intro e <;> have bad := congrArg Prod.fst e <;>
        simp only [shift,one,flag] at bad <;> omega
    exact off
  have shift_cost :
      cost v (rowEq (queryAt D D.n c) r b i) =
        v (shift b r) * D.test i c + cost v (localEq r b i) := by
    rw [rowEq,addIf]
    split
    next hit => rw [cost_cons v h,(query_contains hc i).mp hit,mul_one]
    next miss =>
      have z := (binary (D.test i c)).resolve_right fun eq => miss ((query_contains hc i).mpr eq)
      rw [z,mul_zero,zero_add]
  rw [shift_cost,cost_local v hv hx,map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← add_assoc,add_comm (v _ * _)]
  generalize weight v b _ * _ + _ = t
  constructor
  · intro h
    simpa only [← add_assoc,double_zero,zero_add,add_zero] using congrArg (t + ·) h
  intro e
  rw [e,double_zero]

end
end Reservations.Paper.Fair.Search.Affine
#print axioms Reservations.Paper.Fair.Search.Affine.row_iff
