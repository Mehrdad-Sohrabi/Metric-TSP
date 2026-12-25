import CloudSecondRun
import CloudThirdWindow
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Binary queries for the third assignment pass

An owner is located by the common leading coordinate of its two slots.
The search counts even a single owner and leaves an explicit absence flag.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9700

def slotWord (i : Owner) (b : Bool) : Bits := if b then i.2.1.2.1 else i.2.2.2.1

def matchLead (n : ℕ) (a : Bits) (i : Owner) :=
  (List.range n).any fun k => leading k i.2.1.2.1 && leading k a

def firstCode {α : Type} [Inhabited α] (L : List α) : Bool × α :=
  (!L.isEmpty,L.headD default)

def leadCode (p : Book) (a : Bits) : Bool × Owner :=
  firstCode (p.2.1.2.filter (matchLead p.1.1 a))

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a b : A}

theorem query_settled (ha : D.Below D.n a) (k : ℕ) :
    settled k (queryAt D D.n a) = true ↔ D.Below k a := by
  rw [settled_iff]
  constructor
  · intro h i hi
    rcases binary (D.test i a) with z|z
    · exact z
    exact ((h i (List.contains_iff_mem.mp ((query_contains ha _).mpr z))).not_ge hi).elim
  exact fun h i hi => lt_of_not_ge fun ge => zero_ne_one ((h _ ge).symm.trans
    ((query_contains ha _).mp (List.contains_iff_mem.mpr hi)))

theorem query_eq_iff (hc : D.Coordinates) (ha : D.Below D.n a) (hb : D.Below D.n b) :
    queryAt D D.n a = queryAt D D.n b ↔ a = b := by
  refine ⟨fun he => ?_,fun h => by rw [h]⟩
  have h : a+b = 0 := by
    apply (query_zero hc (below_sum ha hb)).mp
    rw [← query_sum (m:=0) ha hb,he,query_sum hb hb,double_zero]
    exact (query_zero hc (by simp [Below])).mpr rfl
  simpa only [add_assoc,double_zero,zero_add,add_zero] using congrArg (· + b) h

theorem below_value (hb : ∀ i, D.Below D.n (D.raw i)) (j : J) (b : Bool) :
    D.Below D.n (D.value j b) := hb _

def CorrectMask (D : System I J A) (p : Book) (v : Bits) (x : Mask A) : Prop :=
  ∀ a, D.Below D.n a → (eval p.1.1 v (queryAt D D.n a) = true ↔ x a = 1)

namespace Reads
variable (h : Reads p D e B edge w r row own)
    (hb : ∀ i,D.Below D.n (D.raw i))
include h

theorem slotWord_eq (j : J) (b : Bool) :
    slotWord (own j) b = queryAt D D.n (D.value j b) := by
  cases b <;> simp only [slotWord,Bool.false_eq_true,ite_false,ite_true,h.left,h.right,
    h.form,query,value,slot]

theorem owner_mem (o : Owner) :
    o ∈ p.2.1.2 ↔ ∃ j, own j = o := by
  simp only [h.owners.mem_iff,List.mem_map,mem_toList,mem_univ,true_and]

include hb
theorem matchLead_eq (ha : D.Below D.n a) (i : J) :
    matchLead p.1.1 (queryAt D D.n a) (own i) = true ↔ D.Top (D.ht i) a := by
  simp only [matchLead,List.any_eq_true,List.mem_range,Bool.and_eq_true,h.head_layer hb,query_leading ha]
  constructor
  · rintro ⟨k,_,eq,u⟩
    exact eq.symm ▸ u
  intro u
  exact ⟨D.ht i,(D.bound i).trans_le (by rw [h.width];omega),rfl,u⟩

theorem leadCode_eq (ha : D.Below D.n a) :
    leadCode p (queryAt D D.n a) = match D.markedLead a with
      | none => (false,default)
      | some i => (true,own i) := by
  let L := p.2.1.2.filter (matchLead p.1.1 (queryAt D D.n a))
  have mem (o : Owner) : o ∈ L ↔ ∃ i, D.markedLead a = some i ∧ own i = o := by
    rw [List.mem_filter,h.owner_mem]
    constructor
    · rintro ⟨⟨i,rfl⟩,u⟩
      exact ⟨i,(D.markedLead_eq _ _).mpr ((h.matchLead_eq hb ha i).mp u),rfl⟩
    rintro ⟨i,t,rfl⟩
    exact ⟨⟨i,rfl⟩,(h.matchLead_eq hb ha i).mpr ((D.markedLead_eq _ _).mp t)⟩
  change firstCode L = _
  cases t : D.markedLead a with
  | none =>
    have eq : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun o ho => by
      obtain ⟨i,hi,_⟩ := (mem o).mp ho
      rw [t] at hi
      contradiction
    rw [eq]
    rfl
  | some i =>
    have hit := (mem (own i)).mpr ⟨i,t,rfl⟩
    cases eq : L with
    | nil => rw [eq] at hit; contradiction
    | cons o os =>
      obtain ⟨j,hj,rfl⟩ := (mem o).mp (eq.symm ▸ List.mem_cons_self)
      obtain rfl := Option.some.inj (hj.symm.trans t)
      rfl

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.leadCode_eq
