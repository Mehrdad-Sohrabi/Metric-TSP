import Reservations.PanelLayout
import Reservations.PanelLaw

/-!
# Selecting the nine possible layouts

Each owner has one of three representation profiles. A single
representation distinguishes types 1 and 2 by the number of children.
For a double, the two orientations are fixed by the available children.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed
open scoped Classical
set_option maxHeartbeats 800000

variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

structure SinglePair (j : J) where
  i : J
  k : J
  b : Bool
  c : Bool
  earlier : D.ht i < D.ht k
  below : D.ht k < D.ht j
  pair : D.mark j = D.value i b + D.value k c
  single : ¬D.Double j

inductive Profile (j : J) where
  | empty (no : ¬ D.Represented (D.mark j))
  | single (h : D.SinglePair j)
  | double (h : D.Doubled j)

theorem has_profile (hh : D.Distinct) (j : J) : Nonempty (D.Profile j) := by
  by_cases h : D.Double j
  · exact ⟨.double (D.doubled hh h).some⟩
  by_cases g : D.Represented (D.mark j)
  · obtain ⟨k,i,c,b,lt,he⟩ := g
    have lo := D.lower_top (D.repr_top _ _ lt he) (D.mark_lower j)
    exact ⟨.single ⟨i,k,b,c,lt,lo,he.trans (add_comm _ _),h⟩⟩
  · exact ⟨.empty g⟩

def chooseProfile (hh : D.Distinct) (j : J) : D.Profile j := (D.has_profile hh j).some

variable {D} {j : J}

theorem Doubled.double (h : D.Doubled j) : D.Double j :=
  ⟨h.i,h.k,h.l,h.d,h.b,h.c,h.lt,h.lt',h.left,h.right⟩

theorem Doubled.parent_repr (h : D.Doubled j) : D.Represented (D.mark h.i) := by
  have ne : D.ht h.k ≠ D.ht h.l := fun e => h.ne (D.inj e)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact ⟨_,_,_,_,lt,h.parent.trans (add_comm _ _)⟩
  · exact ⟨_,_,_,_,lt,h.parent⟩

theorem SinglePair.child (h : D.SinglePair j) (hh : D.Distinct) :
    D.pairedChild j ↔ ¬ D.ChildUnique j (D.value h.i h.b) := by
  unfold ChildUnique
  rw [not_not]
  constructor
  · rintro ⟨a,b,c,d,lt,he,ht⟩
    obtain ⟨eq,eb,ek,ec⟩ := D.one_unique hh h.single h.earlier lt
      (h.pair.trans (add_comm _ _)) he
    rw [ek,ec]
    exact ht
  · exact fun ht => ⟨_,_,_,_,h.earlier,h.pair.trans (add_comm _ _),ht⟩

def SinglePair.zero (h : D.SinglePair j) := D.preferredChild j (D.value h.i h.b)

def Doubled.zero (h : D.Doubled j) := D.preferredChild j (D.value h.i h.d)

def Doubled.second (h : D.Doubled j) := D.preferredChild j (D.value h.i (!h.d))

def Doubled.flag (h : D.Doubled j) := h.zero ^^ h.second

theorem SinglePair.orient (h : D.SinglePair j) (hh : D.Distinct) (one : ¬ D.pairedChild j)
    {b : Bool} (ch : D.HasChild j b (D.value h.i h.b)) : b = h.zero :=
  (D.preferred_child (not_not.mp (fun n => one (h.child hh |>.mpr n))) ch).symm

theorem Doubled.orient_left (h : D.Doubled j) (rest : D.ChildRestriction)
    {b : Bool} (ch : D.HasChild j b (D.value h.i h.d)) : b = h.zero :=
  (D.preferred_child (rest _ _ _ _ _ h.lt h.left h.double) ch).symm

theorem Doubled.orient_right (h : D.Doubled j) (rest : D.ChildRestriction)
    {b : Bool} (ch : D.HasChild j b (D.value h.i (!h.d))) : b = (h.zero ^^ h.flag) := by
  have e := D.preferred_child (rest _ _ _ _ _ h.lt' h.right h.double) ch
  simp [Doubled.flag,Doubled.second,e]

def doubleCode (parent : ℕ) (f : Bool) : Signed.Layout :=
  if parent = 1 then (if f then .l311 else .l310)
  else if parent = 2 then (if f then .l321 else .l320)
  else if f then .l331 else .l330

def Profile.code : D.Profile j → Signed.Layout
  | .empty _ => .l000
  | .single _ => if D.pairedChild j then .l200 else .l100
  | .double h => doubleCode (D.kind h.i) h.flag

def Profile.zero : D.Profile j → Bool
  | .empty _ => false
  | .single h => h.zero
  | .double h => h.zero

def emptyRead (w : Fin 2 → F) (t : Fin 1 → Bool) : Readout := ⟨w 0,w 1,t 0,0⟩

def Profile.read : D.Profile j → Mask A → (J → Bool) → Readout
  | .empty _,x,s => ⟨x (D.value j false),x (D.mark j),decide (s j = false),0⟩
  | .single h,x,s => D.singlePanel j h.i h.k h.zero h.b h.c x s
  | .double h,x,s => D.doublePanel j h.i h.k h.l h.zero h.d h.b h.c x s

def Profile.price (p : D.Profile j) (g : Readout → ℝ) : ℝ :=
  match p with
  | .empty _ => tally (fun w t => g (emptyRead w t))/8
  | .single _ => tally (fun w t => g (singleRead w t))/256
  | .double _ => tally (fun w t => g (doubleRead w t))/1024

theorem empty_fresh (D : System I J A) (hh : D.Distinct) (j : J) :
    D.Fresh ![D.value j false,D.mark j] := by
  constructor
  · apply (injective_iff_map_eq_zero _).mpr
    intro x hx
    have he : D.plane j false (x 0) (x 1) = 0 := by
      simpa [combination,Fin.sum_univ_succ,plane] using hx
    obtain ⟨h0,h1⟩ := D.plane_zero hh j false _ _ he
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · intro i
    fin_cases i
    · exact D.value_below _ _
    · exact D.mark_below _

variable [Fintype J]

theorem Profile.mean_price (p : D.Profile j) (reg : D.Regular)
    (hh : D.Distinct) (g : Readout → ℝ) :
    D.mean (fun x s => g (p.read x s)) = p.price g := by
  cases p with
  | empty no =>
    have h := D.oriented_table reg.complete (D.empty_fresh hh j) (fun _ : Fin 1 => j)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => false) (fun w t => g (emptyRead w t))
    norm_num [Fintype.card_option] at h
    exact h
  | single h =>
    have ne : h.i ≠ h.k := fun e => h.earlier.ne (congrArg D.ht e)
    exact D.single_law reg hh ne (h.earlier.trans h.below) h.below _ _ _ h.pair _
  | double h =>
    exact D.double_law reg hh h.ne h.lt h.lt' h.top _ _ _ _ h.parent h.left _

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.mean_price
