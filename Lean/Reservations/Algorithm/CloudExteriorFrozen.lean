import CloudExteriorSingleTime
import CloudExteriorDecode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A fully answered query list fixes exactly one internal tree.
Conditioning on it allows the same depth-21 code to evaluate every
remaining potential after arbitrary deterministic substitutions. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1390000
set_option maxRecDepth 7800

def firstRoot (n : ℕ) (s : List Bool) := (decode n s).getD 0 (0,0)
def nextRoot (n : ℕ) (s : List Bool) := (decode n s).getD 1 (0,0)
def frozen (n : ℕ) (s : List Bool) :=
  prefixEvent n (firstRoot n s) (nextRoot n s) s.reverse

variable {n : ℕ} {counter : Counter} (o : Outcome n)

theorem root_values :
    firstRoot n (responses o) = code o.2.1.val ∧ nextRoot n (responses o) = code o.2.2.val := by
  unfold firstRoot nextRoot
  rw [decode,responses,select_pairs]
  simp only [queries,List.filter_append,List.filter_map,
    Function.comp_def,answer,ite_true,ite_false,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,one_root,List.map_append,
    List.map_cons,List.map_nil,List.cons_append,List.nil_append]
  exact ⟨rfl,rfl⟩

theorem asked_all (f g : Query → Bool) (Q : List Query) :
    (∀ q ∈ Q.zip (Q.map f), g q.1 = q.2) ↔ Q.map g = Q.map f := by
  induction Q with
  | nil => simp
  | cons a Q ih => simp only [List.map_cons,List.zip_cons_cons,List.forall_mem_cons,
      List.cons.injEq,ih]

theorem frozen_iff (hn : 2 ≤ n) (T : Sample n) :
    (frozen n (responses o)).Holds T ↔ T = o.1 := by
  rw [frozen,(root_values o).1,(root_values o).2,prefixEvent,List.reverse_reverse]
  rw [(impose_iff hn (T,o.2) _).2, responses,asked_all]
  change responses (T,o.2) = responses o ↔ T = o.1
  rw [(responses_injective n).eq_iff]
  exact ⟨fun h => congrArg Prod.fst h,fun h => by rw [h]⟩

open scoped Classical in
theorem frozen_value (spec : Counts counter) (hn : 2 ≤ n) (f : Sample n → ℝ) :
    treeMean [] (frozen n (responses o)) f /
      ((frozen n (responses o)).mass counter n []:ℝ) = f o.1 := by
  let E := frozen n (responses o)
  have pos : 0 < E.mass counter n [] := by
    rw [show ([] : List Pair) = ([] : List (Edge n)).map code from rfl,Event.mass_eq spec]
    haveI : Nonempty (Sample n) := ⟨o.1⟩
    have total : 0 < ∑ T : Sample n,treeWeight [] T :=
      sum_pos (fun T _ => treeWeight_pos [] T) univ_nonempty
    simp only [E,frozen_iff o hn,sum_ite_eq',mem_univ,ite_true]
    exact div_pos (treeWeight_pos ..) total
  have val : treeMean [] E f = treeMean [] E (fun _ : Sample n => f o.1) := by
    exact treeMean.agree _ fun T h => congrArg f ((frozen_iff o hn T).mp h)
  apply (div_eq_iff (ne_of_gt (Rat.cast_pos.mpr pos))).mpr
  exact val.trans (treeMean.const spec ([] : List (Edge n)) E _).symm

attribute [local irreducible] encRat encList encPair encUnary encBits decode prefixEvent
variable {α : Type} {src : α ↪ List Bool} {m : α → ℕ} {s : α → List Bool}

theorem root_time (hm : ComputableInPolyTime m src encUnary) (hs : ComputableInPolyTime s src encBits)
    (j : ℕ) :
    ComputableInPolyTime (fun w => (decode (m w) (s w)).getD j (0,0)) src pairEnc :=
  (listGetD (encA:=pairEnc) (encL:=bookEnc) (0,0)).comp
    ((decode_time.comp (hm.prod hs)).prod (const j))

theorem frozen_time (hm : ComputableInPolyTime m src encUnary)
    (hs : ComputableInPolyTime s src encBits) :
    Event.Runs src (fun w => frozen (m w) (s w)) :=
  prefix_time hm (root_time hm hs 0) (root_time hm hs 1) (bitsReverse.comp hs)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.frozen_value
#print axioms Reservations.Exterior.Code.frozen_time
