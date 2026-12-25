import CloudBlockTicket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Concatenate the printed edge and test lists without merging repeated tests. -/
namespace Reservations.Paper.Basis
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing Paper.Cable
open Reservations.Route
set_option maxHeartbeats 1600000
set_option maxRecDepth 8200

abbrev Slip := Rows × List Source

def Slip.join (s t : Slip) : Slip := (s.1 ++ t.1, s.2 ++ t.2)

def Card {n : ℕ} (r : Rule n) (p : Source) : Prop :=
  Names r.backup p.1 ∧ Side r.shore p.2.1 ∧ Marks r.menu p.2.2

inductive Cards {n : ℕ} : Multiset (Rule n) → List Source → Prop
  | nil : Cards 0 []
  | cons {r : Rule n} {p : Source} {M : Multiset (Rule n)} {rows : List Source} :
      Card r p → Cards M rows → Cards (r ::ₘ M) (p :: rows)

variable {n : ℕ} {M N : Multiset (Rule n)} {s t : List Source}
    {K J : Kit n} {u v : Slip}

theorem Cards.append (g : Cards M s) (h : Cards N t) :
    Cards (M + N) (s ++ t) := by
  induction g with
  | nil => simpa using h
  | cons a _ ih =>
    rw [Multiset.cons_add,List.cons_append]
    exact .cons a ih

theorem Cards.indexed (g : Cards M s) :
    ∃ f : Fin s.length → Rule n, univ.val.map f = M ∧ ∀ i, Card (f i) (s.get i) := by
  induction g with
  | nil => exact ⟨Fin.elim0,by simp,fun i => Fin.elim0 i⟩
  | @cons r p M rows a _ ih =>
    obtain ⟨f,m,h⟩ := ih
    refine ⟨Fin.cons r f,?_,?_⟩
    · change (univ : Finset (Fin (rows.length + 1))).val.map (Fin.cons r f) = _
      rw [Fin.univ_succ,cons_val,map_val,Multiset.map_cons,Multiset.map_map]
      simpa [Function.comp_def] using congrArg (Multiset.cons r) m
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using a
      · simpa using h j

structure Codes (K : Kit n) (s : Slip) : Prop where
  edges : Copies K.1 s.1
  cards : Cards K.2 s.2

theorem Codes.empty : Codes (0 : Kit n) ([],[]) := ⟨.nil,.nil⟩

theorem Codes.join (a : Codes K u) (b : Codes J v) : Codes (K + J) (u.join v) :=
  ⟨a.edges.append b.edges,a.cards.append b.cards⟩

theorem Codes.recorded (h : Codes K u) : Nonempty (Recorded K u.1 u.2) := by
  obtain ⟨f,m,hf⟩ := h.cards.indexed
  exact ⟨⟨h.edges,f,m,List.finRange u.2.length,u.2.get,List.nodup_finRange _,
    List.toFinset_finRange _,(List.map_get_finRange _).symm,fun i _ => hf i⟩⟩

end Reservations.Paper.Basis
#print axioms Reservations.Paper.Basis.Codes.recorded
