import CloudThirdCodeUpper
import Reservations.PaperDeletionRule
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Descending projection of an encoded row

At coordinate t the owner, when present, supplies one pivot row.
The outer loop includes the designation columns, which have no owners.
-/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

def pivotOwner (p : Book) (t : ℕ) :=
  firstCode (p.2.1.2.filter fun o => leading t o.2.1.2.1)

def projectStep (p : Book) (d : Bits) (k : ℕ) (a : Bits) (t : ℕ) :=
  let o := pivotOwner p t
  if decide (k < t) && a.contains t && o.1 then
    shiftSlot p.1.1 a o.2 (d.contains o.2.1.1)
  else a

def projectWord (p : Book) (d : Bits) (k : ℕ) (a : Bits) :=
  (List.range p.1.1).reverse.foldl (projectStep p d k) a

def projected (p : Book) (d : Bits) (o : Owner) : Rows :=
  ((List.range p.1.1).filter fun k => leading k o.2.1.2.1).flatMap fun k =>
    p.2.1.1.map fun a => projectWord p d k a.2.1

def presentCode (p : Book) (d : Bits) (o : Owner) (a : Bits) :=
  (projected p d o).contains a

def removed {J : Type} (own : J → Owner) (d : Bits) (j : J) := d.contains (own j).1.1

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {a : A}

theorem descent_extra (d : J → Bool) (k t : ℕ) :
    D.descendTo d k (D.n+t) = D.project d k := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have no : D.owner (D.n+t) = none := by
      cases h : D.owner (D.n+t) with
      | none => rfl
      | some j =>
        have := (D.owner_eq _ _).mp h
        have := D.bound j
        omega
    rw [Nat.add_succ,descendTo,ih]
    split
    · rw [clearAt,no]
      rfl
    rfl

theorem clearAt_add (d : J → Bool) (t : ℕ) (j : J) (ht : D.owner t = some j)
    (ha : D.test t a = 1) :
    D.clearAt d t a = a + D.value j (d j) := by
  have neg : -D.value j (d j) = D.value j (d j) := neg_eq_of_add_eq_zero_left (double_zero _)
  simp only [clearAt,ht,LinearMap.sub_apply,LinearMap.id_apply,LinearMap.smulRight_apply,
    ha,one_smul]
  rw [sub_eq_add_neg,neg]

namespace Reads
variable (h : Reads p D e B edge w r row own) (hb : ∀ i,D.Below D.n (D.raw i))
include h hb

theorem pivotOwner_eq (t : ℕ) :
    pivotOwner p t = match D.owner t with
      | none => (false,default)
      | some j => (true,own j) := by
  let L := p.2.1.2.filter fun o => leading t o.2.1.2.1
  have mem (o : Owner) : o ∈ L ↔ ∃ j, D.owner t = some j ∧ own j = o := by
    rw [List.mem_filter,h.owner_mem]
    constructor
    · rintro ⟨⟨j,rfl⟩,u⟩
      exact ⟨j,(D.owner_eq _ _).mpr ((h.head_layer hb j t).mp u),rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,(h.head_layer hb j t).mpr ((D.owner_eq _ _).mp hj)⟩
  change firstCode L = _
  cases ht : D.owner t with
  | none =>
    have he : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun o ho => by
      obtain ⟨j,hj,_⟩ := (mem o).mp ho
      rw [ht] at hj
      contradiction
    rw [he]
    rfl
  | some j =>
    have hit := (mem (own j)).mpr ⟨j,ht,rfl⟩
    cases hl : L with
    | nil => rw [hl] at hit; contradiction
    | cons o os =>
      obtain ⟨i,hi,rfl⟩ := (mem o).mp (hl.symm ▸ List.mem_cons_self)
      obtain rfl := Option.some.inj (hi.symm.trans ht)
      rfl

theorem project_step (d : Bits) (k t : ℕ) (ha : D.Below D.n a) :
    ∃ b, D.Below D.n b ∧
      projectStep p d k (queryAt D D.n a) t = queryAt D D.n b ∧
      D.descendTo (removed own d) k (t+1) a = D.descendTo (removed own d) k t b := by
  simp only [projectStep,descendTo,Bool.and_eq_true,decide_eq_true_eq,query_contains ha,
    h.pivotOwner_eq hb]
  by_cases lt : k < t
  · rw [ite_eq_left lt,LinearMap.comp_apply]
    cases ht : D.owner t with
    | none => exact ⟨a,ha,by simp,by rw [clearAt,ht]; rfl⟩
    | some j =>
      rcases binary (D.test t a) with z|z
      · exact ⟨a,ha,by simp [z],by rw [D.clearAt_fix _ z]⟩
      refine ⟨_,below_sum ha (below_value hb j (removed own d j)),?_,?_⟩
      · simp only [lt,z,and_self,ite_true]
        exact h.shiftSlot_eq hb ha j _
      rw [clearAt_add _ _ _ ht z]
  exact ⟨a,ha,by simp [lt],by rw [ite_eq_right lt]⟩

theorem project_word (d : Bits) (k : ℕ) (ha : D.Below D.n a) :
    D.Below D.n (D.project (removed own d) k a) ∧
    projectWord p d k (queryAt D D.n a) = queryAt D D.n (D.project (removed own d) k a) := by
  unfold projectWord
  rw [h.width,← descent_extra (D:=D) _ _ m]
  generalize D.n+m = t
  induction t generalizing a with
  | zero => exact ⟨ha,rfl⟩
  | succ t ih =>
    obtain ⟨b,low,step,eq⟩ := h.project_step hb d k t ha
    rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.singleton_append,
      List.foldl_cons,eq,step]
    exact ih low

theorem projected_mem (d : Bits) (j : J) (u : Bits) :
    u ∈ projected p d (own j) ↔ ∃ a, D.PresentAt (removed own d) (D.ht j) a ∧
      D.Below D.n a ∧ u = queryAt D D.n a := by
  simp only [projected,List.mem_flatMap,List.mem_filter,List.mem_range,h.head_layer hb,
    List.mem_map,h.rows.mem_iff,mem_toList,mem_univ,true_and]
  constructor
  · rintro ⟨k,⟨_,rfl⟩,o,⟨i,rfl⟩,rfl⟩
    have he := h.project_word hb d (D.ht j) (hb i)
    exact ⟨_,⟨i,rfl⟩,he.1,by rw [h.form]; exact he.2⟩
  rintro ⟨a,⟨i,rfl⟩,_,rfl⟩
  refine ⟨D.ht j,⟨(D.bound j).trans_le (by rw [h.width];omega),rfl⟩,_,⟨i,rfl⟩,?_⟩
  rw [h.form]
  exact (h.project_word hb d (D.ht j) (hb i)).2

theorem presentCode_iff (hc : D.Coordinates) (d : Bits) (j : J) (ha : D.Below D.n a) :
    presentCode p d (own j) (queryAt D D.n a) = true ↔ D.PresentAt (removed own d) (D.ht j) a := by
  rw [presentCode,List.contains_iff_mem,h.projected_mem hb]
  constructor
  · rintro ⟨b,hit,low,eq⟩
    exact ((query_eq_iff hc ha low).mp eq).symm ▸ hit
  exact fun hit => ⟨a,hit,ha,rfl⟩

end Reads
end
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.presentCode_iff
