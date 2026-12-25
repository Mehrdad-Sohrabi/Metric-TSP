import CloudExteriorMatrix
import CloudSideTimePrice

/-! The two root draws and the internal tree are exposed in a fixed
order. Each bit names an actual unordered edge. Reversing the final
stack produces one complete response in this order. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees
open MetricTSP (edgePairs)
open Turing Turing.MultiTapeTM ComputableInPolyTime

abbrev Outcome (n : ℕ) := Sample n × RootLabel n × RootLabel n
abbrev Query := ℕ × Pair
abbrev queryEnc := encPair encUnary (encPair encUnary encUnary)

def queries (n : ℕ) : List Query :=
  ((edgePairs (n+1)).map (Prod.mk 0)) ++ ((edgePairs (n+1)).map (Prod.mk 1)) ++
    ((edgePairs n).map (Prod.mk 2))

variable {n : ℕ}

def answer (o : Outcome n) (q : Query) : Bool :=
  if q.1 = 0 then decide (code o.2.1.val = q.2)
  else if q.1 = 1 then decide (code o.2.2.val = q.2)
  else decide (q.2 ∈ o.1.val.image code)

def responses (o : Outcome n) := (queries n).map (answer o)

def decision (k : ℕ) (o : Outcome n) := (responses o).getD k false

theorem responses_length (o : Outcome n) : (responses o).length = (queries n).length :=
  by simp [responses]

theorem responses_injective (n : ℕ) : Function.Injective (@responses n) := by
  intro o p e
  have same (q) (h : q ∈ queries n) : answer o q = answer p q := List.map_eq_map_iff.mp e q h
  have root (i : RootLabel n) : code i.val ∈ edgePairs (n+1) := by
    rw [← code_order]
    exact List.mem_map_of_mem ((in_order i.val).mpr (cutEdges_subset_edgeFinset'' _ i.property))
  have a := same (0,code o.2.1.val)
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_map_of_mem (root o.2.1))))))
  have b := same (1,code o.2.2.val)
    (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_map_of_mem (root o.2.2))))))
  simp [answer] at a b
  refine Prod.ext ?_ (Prod.ext (Subtype.ext ((code_injective _ a).symm))
    (Subtype.ext ((code_injective _ b).symm)))
  apply Subtype.ext
  ext f
  by_cases hf : f ∈ edgeFinset n
  · have found : code f ∈ edgePairs n := (code_order n) ▸
      List.mem_map_of_mem ((in_order f).mpr hf)
    have t := same (2,code f) (List.mem_append.mpr (.inr (List.mem_map_of_mem found)))
    simpa [answer,(code_injective n).eq_iff] using t
  · exact iff_of_false (fun h => hf (mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp o.1.property).1 f h⟩))
      (fun h => hf (mem_filter.mpr ⟨mem_univ _,(mem_treeFamily.mp p.1.property).1 f h⟩))

section
attribute [local irreducible] encUnary encList encPair

theorem queries_time : ComputableInPolyTime queries encUnary (encList queryEnc) := by
  have full := Paper.SmallCut.pairs_poly.comp (unary_add' id' (const 1))
  have tag (k : ℕ) : ComputableInPolyTime (Prod.mk k) (encPair encUnary encUnary) queryEnc :=
    (const k).prod id'
  exact listAppend' (listAppend' ((ComputableInPolyTime.map (tag 0)).comp full)
    ((ComputableInPolyTime.map (tag 1)).comp full))
    ((ComputableInPolyTime.map (tag 2)).comp Paper.SmallCut.pairs_poly)

theorem count_time : ComputableInPolyTime (fun n => (queries n).length) encUnary encUnary :=
  (length_list queryEnc).comp queries_time

end
end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.responses_injective
#print axioms Reservations.Exterior.Code.queries_time
