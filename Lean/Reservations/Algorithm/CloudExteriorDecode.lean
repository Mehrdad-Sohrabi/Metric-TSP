import CloudExteriorPrefixTime
import CloudExteriorOccurrence
import CloudJointInstructions
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Undo a completed exposure. Both copies of a repeated root edge
are retained. Edges are oriented by their increasing city numbers. -/
namespace Reservations.Exterior.Code
open Finset TSPGap RecursiveTSP.Pricing Trees Exchange Paper.Cable
open MetricTSP (edgePairs)
open Turing Turing.MultiTapeTM ComputableInPolyTime
set_option maxHeartbeats 1050000
set_option maxRecDepth 7600

def decode (n : ℕ) (s : List Bool) :=
  (((queries n).zip s).filter Prod.snd).map (fun q => q.1.2)

theorem decode_time :
    ComputableInPolyTime (fun p : ℕ × List Bool => decode p.1 p.2)
      (encPair encUnary encBits) bookEnc := by
  have parts := (zip queryEnc encBool).comp
    ((queries_time.comp (fst encUnary encBits)).prod
      ((bits_encList_polyTime encBool).1.comp (snd encUnary encBits)))
  have taken := (ComputableInPolyTime.filter (snd queryEnc encBool)).comp parts
  exact (ComputableInPolyTime.map (fst queryEnc encBool).snd').comp taken

variable {n : ℕ} {G : Edges n} {es : List Pair}

theorem names_code (e : Label n) : Names e (code e) := by
  induction e using Sym2.ind with
  | _ u v =>
    rcases le_total u.val v.val with h|h
    · exact ⟨u,v,rfl,Prod.ext (min_eq_left h) (max_eq_right h)⟩
    exact ⟨v,u,Sym2.eq_swap,Prod.ext (min_eq_right h) (max_eq_left h)⟩

def Ordered (G : Edges n) (es : List Pair) : Prop :=
  ∃ z : List (Label n), (z : Multiset (Label n)) = G ∧ z.map code = es

theorem Ordered.copies (h : Ordered G es) : Copies G es := by
  obtain ⟨z,rfl,rfl⟩ := h
  induction z with
  | nil => exact .nil
  | cons e z ih => exact .add (names_code e) ih

theorem Ordered.count_eq (h : Ordered G es) {test : Pair → Bool} {D : Finset (Label n)}
    (showD : Renders test D) :
    (es.filter test).length = Exchange.count G D := by
  obtain ⟨z,rfl,rfl⟩ := h
  induction z with
  | nil => rfl
  | cons e z ih =>
    by_cases he : e ∈ D
    · simp [showD e,he,Exchange.count] at ih ⊢
      exact ih
    simp [showD e,he,Exchange.count] at ih ⊢
    exact ih

theorem Ordered.member (h : Ordered G es) (a : Pair) :
    a ∈ es ↔ ∃ e ∈ G, code e = a := by
  obtain ⟨z,rfl,rfl⟩ := h
  simp

theorem select_pairs (o : Outcome n) (L : List Query) :
    ((L.zip (L.map (answer o))).filter Prod.snd).map (fun q => q.1.2) =
      (L.filter (answer o)).map Prod.snd := by
  induction L with
  | nil => rfl
  | cons q L ih =>
    cases h : answer o q <;> simp [h,ih]

theorem one_root (a : RootLabel n) :
    ((edgePairs (n+1)).filter (fun e => decide (code a.val = e))) = [code a.val] := by
  have ha : code a.val ∈ edgePairs (n+1) := by
    rw [← code_order]
    exact List.mem_map_of_mem ((in_order a.val).mpr (cutEdges_subset_edgeFinset'' _ a.property))
  rw [List.filter_congr (q:=fun e => e == code a.val)
    (fun _ _ => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq,beq_iff_eq,eq_comm])),List.filter_beq,
    List.count_eq_one_of_mem (MetricTSP.nodup_edgePairs _) ha]
  rfl

theorem decoded (o : Outcome n) : Ordered (sampled o.1 o.2.1 o.2.2) (decode n (responses o)) := by
  let z := (order n).filter fun e => decide (code e ∈ o.1.val.image code)
  have all : z.toFinset = o.1.val := by
    ext e
    simp only [z,List.mem_toFinset,List.mem_filter,decide_eq_true_eq,in_order,
      mem_image,(code_injective n).eq_iff,exists_eq_right]
    exact and_iff_right_of_imp fun h => mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp o.1.property).1 _ h⟩
  have nd : z.Nodup := by
    have h : ((order n).map code).Nodup := (code_order n).symm ▸ MetricTSP.nodup_edgePairs _
    exact h.of_map.filter _
  have val : (z : Multiset (Edge n)) = o.1.val.val := by
    rw [←all,List.toFinset_val,List.dedup_eq_self.mpr nd]
  refine ⟨o.2.1.val :: o.2.2.val :: z.map (Sym2.map Fin.castSucc),?_,?_⟩
  · rw [sampled,←val]
    rfl
  have same (e : Edge n) : code (Sym2.map Fin.castSucc e) = code e := by
    induction e using Sym2.ind with | _ u v => rfl
  have tree : ((edgePairs n).filter fun e => decide (e ∈ o.1.val.image code)) = z.map code := by
    rw [←code_order,List.filter_map]
    rfl
  rw [decode,responses,select_pairs]
  simp only [queries,List.filter_append,List.filter_map,
    Function.comp_def,answer,ite_true,ite_false,show (2:ℕ) ≠ 0 by decide,
    show (2:ℕ) ≠ 1 by decide,show (1:ℕ) ≠ 0 by decide,one_root,tree,List.map_append,
    List.map_map,List.map_cons,List.map_nil,List.cons_append,List.nil_append,same,List.map_id_fun] <;> rfl

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.decoded
#print axioms Reservations.Exterior.Code.decode_time
