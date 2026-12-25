import CloudCoverCanonicalWires
import CloudCoverCanonicalCut
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The emitted tree and chord tables enumerate the physical
occurrences once, even when two edges have the same endpoints. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase Paths.Graphic
open scoped Classical
set_option maxHeartbeats 1750000
set_option maxRecDepth 9200

variable {n m : ℕ} {K : Type} [Fintype K] {G : Groups n (Fin m) K}
    {u : Grouped} {c : Vec n} {budget : ℝ}

theorem option_lists {α β : Type} [Fintype α] {f : Option α → β} {A : List β}
    (h : Lists A (fun i => f (some i))) :
    Lists (f none :: A) f := by
  have l : Lists (none :: (univ : Finset α).toList.map some) (id : Option α → Option α) := by
    apply lists_of_nodup _ Function.injective_id
    · intro x
      cases x <;> simp
    simpa using (nodup_toList (univ : Finset α)).map (@Option.some.inj α)
  apply (h.cons (f none)).trans
  simpa [Lists,Function.comp_def] using l.map f

theorem lists_fin (n : ℕ) : Lists (List.range n) (Fin.val (n := n)) := by
  apply lists_of_nodup List.nodup_range Fin.val_injective
  exact fun k => List.mem_range.trans ⟨fun h => ⟨⟨_,h⟩,rfl⟩,by rintro ⟨i,rfl⟩; exact i.isLt⟩

namespace Record
variable (P : Record G u)

theorem tree_listing : Lists (trees (n,u)) P.branch := by
  refine option_lists (A := (leftRows u).map (plant n)) (f := P.branch) ?_
  have h : Lists (leftRows u) P.lowRow := P.lefts
  simpa only [P.plant_eq] using h.map (plant n)

theorem chord_listing : Lists (chords (n,u)) P.cord := by
  apply sum_lists
  · have h : Lists (leftRows u) P.lowRow := P.lefts
    simpa only [P.mate_eq] using h.map (mate n)
  simpa only [Equiv.trans_apply,P.loose_eq] using
    (lists_range (auxBox.trans P.pos)).map (loose (n,u))

theorem branch_injective : Function.Injective P.branchId :=
  fun i j h => Sum.inl.inj (P.injective (a₁ := .inl i) (a₂ := .inl j) h)

theorem arc_iff (i : Option (Fin m)) (x y : Fin (n+1)) :
    (x.val,y.val) ∈ arcs (P.branch i) ↔ Across (P.A.basis.tree i) x y := by
  simp only [arcs,branch,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq,
    Across,Prod.ext_iff,Fin.ext_iff]
  tauto

theorem side_description (i : Option (Fin m)) :
    Describes (omitTree (n,u) (P.branch i)) Fin.val (SideStep P.A.basis.tree i) := by
  refine ⟨lists_fin _,Fin.val_injective,?_⟩
  intro x y
  simp only [omitTree,List.mem_flatMap,List.mem_filter,P.tree_listing.mem_iff,List.mem_map,
    mem_toList,mem_univ,true_and,Bool.not_eq_true',beq_eq_false_iff_ne]
  constructor
  · rintro ⟨_,⟨⟨j,rfl⟩,hne⟩,hw⟩
    exact ⟨j,fun e => hne (by rw [e]),(P.arc_iff j x y).mp hw⟩
  rintro ⟨j,hne,hw⟩
  exact ⟨_,⟨⟨j,rfl⟩,fun e => hne (P.branch_injective e)⟩,(P.arc_iff j x y).mpr hw⟩

theorem crosses_iff (i : Option (Fin m)) (j : Fin m ⊕ Aux K) :
    crosses (n,u) (P.branch i) (P.cord j) = true ↔
      diff (P.f i) (P.A.basis.chord j) = 1 :=
  side_bool (P.side_description i) (P.A.connected P.span) (fun j => by split_ifs with h <;> simpa [h] using P.cut i j) (P.A.basis.chord j)

end Record
end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.Record.crosses_iff
