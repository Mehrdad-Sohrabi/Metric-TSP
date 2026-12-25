import CloudSecondCompact
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Streaming sampler.  Each job uses a binary split. In a round the optional
witnesses and designation are refreshed before the mask pivot. -/
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500
set_option linter.unusedSectionVars false

namespace Select

abbrev Job := (Bool × Bool) × ℕ

def flagJob (i : ℕ) (b : Bool) : Job := ((false,b),i)
def coinJob (i : ℕ) : Job := ((true,false),i)
def maskJob (k : ℕ) : Job := ((true,true),k)

def ownerJobs (o : Owner) := [flagJob o.1.1 false,flagJob o.1.1 true,coinJob o.1.1]
def roundJobs (p : Book) (k : ℕ) :=
  let a := firstCode (p.2.1.2.filter fun o => leading k o.2.1.2.1)
  (if a.1 then ownerJobs a.2 else []) ++ [maskJob k]

def jobs (p : Book) :=
  (List.range (p.1.1 - p.2.1.2.length)).flatMap (roundJobs p)

def overwrite {α : Type} [BEq α] (x : α) (b : Bool) (v : List α) :=
  let w := v.filter (fun y => !(y == x))
  if b then x :: w else w

def toggle (i : ℕ) (b : Bool) (v : Bits) :=
  if b then overwrite i (!v.contains i) v else v

def operate (a : Job) (b : Bool) (s : Seed) : Seed :=
  if a.1.1 then
    if a.1.2 then (s.1,toggle a.2 b s.2.1,s.2.2)
    else (s.1,s.2.1,toggle a.2 b s.2.2)
  else (overwrite (a.2,a.1.2) b s.1,s.2)

def copies (a : Job) (b : Bool) : ℕ :=
  if a.1.1 then 1 else if b then 5 else 11

def duplicate (a : Job) (s : SeedMass) : Pool :=
  [(operate a false s.1,copies a false * s.2),(operate a true s.1,copies a true * s.2)]

def branch (a : Job) (L : Pool) := L.flatMap (duplicate a)

def process (f : Compression) (p : Book) (π : Reduction) (M : Matrix) (L : Pool) (a : Job) :=
  compress f p π M (branch a L)

def initial : Pool := [(([],[],[]),1)]

def sampler (f : Compression) (p : Book) (π : Reduction) :=
  (jobs p).foldl (process f p π (catalog p)) initial

def outputs (solve : JoinSolver) (f : Compression) (p : Book) (π : Reduction) :=
  (sampler f p π).flatMap fun t => paperPair solve π t.1.1 p t.1.2.1 t.1.2.2

theorem read_overwrite {α : Type} [BEq α] [LawfulBEq α] (x y : α) (b : Bool) (v : List α) :
    (overwrite x b v).contains y = if y == x then b else v.contains y := by
  apply Bool.eq_iff_iff.mpr
  cases b <;> by_cases he : y = x <;> simp [overwrite,he]

theorem read_toggle (i j : ℕ) (b : Bool) (v : Bits) :
    (toggle i b v).contains j = if b then if j == i then !v.contains j else v.contains j
      else v.contains j := by
  cases b <;> by_cases he : j = i <;> simp only [toggle,Bool.false_eq_true,ite_false,ite_true,read_overwrite,beq_iff_eq] <;> simp [he]

noncomputable section
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}


theorem pivot_toggle (D : System I J A) (i : ℕ) (hi : i < D.n) (v : Bits) :
    Fair.mask D (toggle i true v) = Fair.mask D v + D.test i := by
  have main (k : ℕ) (hk : k ≤ D.n) :
      pivot D (fun j => (toggle i true v).contains j.val) k =
       pivot D (fun j => v.contains j.val) k + if i < k then D.test i else 0 := by
    induction k with
    | zero => simp [pivot]
    | succ k ih =>
      have hl : k < D.n := hk
      rw [pivot,pivot,dif_pos hl,dif_pos hl,ih (by omega)]
      by_cases he : k = i
      · subst k
        rw [read_toggle]
        cases hv : v.contains i <;> simp [add_assoc,double_zero]
      have e : i < k+1 ↔ i < k := by omega
      simp only [read_toggle,beq_iff_eq,he,ite_false,ite_true,e]
      split <;> first | rfl | rw [add_right_comm]
  simpa only [Fair.mask,hi,ite_true] using main D.n le_rfl

theorem job_mask (i : ℕ) (hi : i < D.n) (b : Bool) (s : Seed) :
    unpack D own (operate (maskJob i) b s) = Pulse.move D b (unpack D own s) (.mask i) := by
  cases b
  · rfl
  simp only [unpack,operate,maskJob,ite_true,Pulse.move,pivot_toggle D i hi]

variable (h : Reads p D e B edge w r row own) (hb : ∀ i,D.Below D.n (D.raw i))
include h
theorem job_coin (j : J) (b : Bool) (s : Seed) :
    unpack D own (operate (coinJob (own j).1.1) b s) =
      Pulse.move D b (unpack D own s) (.coin j) := by
  cases b
  · rfl
  simp only [unpack,operate,coinJob,ite_true,Bool.false_eq_true,ite_false,Pulse.move]
  congr 1
  funext l
  rw [read_toggle]
  by_cases he : l = j
  · subst l; simp [Selection.flip]
  have hn : (own l).1.1 ≠ (own j).1.1 := fun e => he (h.coin_id e)
  simp [Selection.flip,he,hn]

theorem job_flag (j : J) (d b : Bool) (s : Seed) :
    unpack D own (operate (flagJob (own j).1.1 d) b s) =
      Pulse.move D b (unpack D own s) (.flag j d) := by
  simp only [unpack,operate,flagJob,Bool.false_eq_true,ite_false,Pulse.move]
  congr 1
  funext t
  obtain ⟨i,c⟩ := t
  by_cases he : (i,c) = (j,d)
  · cases he; rw [read_overwrite]; simp
  have hn : ((own i).1.1,c) ≠ ((own j).1.1,d) :=
    by intro eq; obtain ⟨hi,hc⟩ := Prod.mk.inj eq; exact he (Prod.ext (h.coin_id hi) hc)
  simp only [Function.update_of_ne he,read_overwrite,beq_iff_eq,hn,ite_false]

theorem width_jobs : p.1.1 - p.2.1.2.length = D.n := by
  have ho := h.owners.length_eq
  rw [List.length_map,Finset.length_toList,card_univ,Fintype.card_congr e,Fintype.card_fin] at ho
  rw [h.width,ho,Nat.add_sub_cancel]

include hb
theorem roundJobs_eq (k : ℕ) :
    roundJobs p k =
      (match D.owner k with | none => [] | some j => ownerJobs (own j)) ++ [maskJob k] := by
  let L := p.2.1.2.filter fun o => leading k o.2.1.2.1
  have mem (o : Owner) : o ∈ L ↔ ∃ j, D.owner k = some j ∧ own j = o := by
    rw [List.mem_filter,h.owner_mem]
    constructor
    · rintro ⟨⟨j,rfl⟩,hld⟩
      exact ⟨j,(D.owner_eq _ _).mpr ((h.head_layer hb _ _).mp hld),rfl⟩
    rintro ⟨j,hj,rfl⟩
    exact ⟨⟨j,rfl⟩,(h.head_layer hb _ _).mpr ((D.owner_eq _ _).mp hj)⟩
  change (if (firstCode L).1 then ownerJobs (firstCode L).2 else []) ++ _ = _
  cases ho : D.owner k with
  | none =>
    have he : L = [] := List.eq_nil_iff_forall_not_mem.mpr fun o => by simp [mem,ho]
    rw [he]; rfl
  | some j =>
    have hm := (mem _).mpr ⟨j,ho,rfl⟩
    cases hz : L with
    | nil => rw [hz] at hm; exact (List.not_mem_nil hm).elim
    | cons a R =>
      have ha : a ∈ L := by rw [hz]; exact List.mem_cons_self
      obtain ⟨i,hi,rfl⟩ := (mem a).mp ha
      obtain rfl := Option.some.inj (hi.symm.trans ho)
      rfl

end
end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.roundJobs_eq
#print axioms Reservations.Paper.Fair.Search.Select.job_flag
#print axioms Reservations.Paper.Fair.Search.Select.job_coin
#print axioms Reservations.Paper.Fair.Search.Select.job_mask

