import CloudSoftFeasible
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact optimality for a supplied menu -/
namespace Reservations.Paper.Polygon.Menu
open Finset
set_option maxHeartbeats 1950000
set_option maxRecDepth 8800
variable {α : Type} [DecidableEq α] {M : Menu α} {D : Finset α} {X : Finset State}

theorem sum_rows (L : List α) (f : α → Scores) (X : Finset State) :
    score (L.flatMap f) X = (L.map fun x => score (f x) X).sum := by
  induction L with
  | nil => simp [score]
  | cons x L ih =>
    simp only [score,List.flatMap_cons,List.map_append,List.sum_append,
      List.map_cons,List.sum_cons] at ih ⊢
    exact congrArg (_+·) ih

theorem term_eq (h : M.Proper) (sel : M.Selects X D)
    (v : M.Feasible D) {x} (hx : x ∈ M.items) :
    score ((M.items.filter (M.interact x)).map fun y =>
      let e := M.orderedPair x y
      (e.1,e.2,M.gain x y)) X =
    if x ∈ D then ∑ y ∈ D, (if M.interact x y then M.gain x y else 0) else 0 := by
  let L := M.items.filter (M.interact x)
  have sub : D.filter (fun y => M.interact x y) ⊆ L.toFinset := by
    intro y hy
    obtain ⟨h₁,h₂⟩ := mem_filter.mp hy
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨v.items y h₁,h₂⟩)
  have val : score ((M.items.filter (M.interact x)).map fun y =>
      let e := M.orderedPair x y
      (e.1,e.2,M.gain x y)) X =
      ∑ y ∈ L.toFinset, if x ∈ D ∧ y ∈ D then M.gain x y else 0 := by
    rw [score,List.map_map,List.sum_toFinset _ (h.nodup.filter _)]
    refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
    have mem : y ∈ M.items := (List.mem_filter.mp hy).1
    simp only [Function.comp_apply,earn,pair_iff,sel _ hx,sel _ mem]
  rw [val]
  by_cases h₀ : x ∈ D
  · simp only [h₀,true_and,ite_true]
    rw [← sum_filter,← sum_filter]
    have eq : L.toFinset.filter (fun y => y ∈ D) = D.filter (fun y => M.interact x y) := by
      ext y
      rw [mem_filter]
      exact ⟨fun e => mem_filter.mpr ⟨e.2,(List.mem_filter.mp (List.mem_toFinset.mp e.1)).2⟩,
        fun e => ⟨sub e,(mem_filter.mp e).1⟩⟩
    rw [eq]
  simp [h₀]

theorem score_eq (h : M.Proper) (sel : M.Selects X D) (v : M.Feasible D) :
    score M.terms X = M.worth D := by
  rw [terms,sum_rows,← List.sum_toFinset _ h.nodup]
  trans ∑ x ∈ M.items.toFinset, if x ∈ D then
    ∑ y ∈ D, (if M.interact x y then M.gain x y else 0) else 0
  · exact sum_congr rfl fun _ hx => term_eq h sel v (List.mem_toFinset.mp hx)
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr
    (show D ⊆ M.items.toFinset from fun _ hx => List.mem_toFinset.mpr (v.items _ hx))]
  rfl

theorem winners_spec (h : M.Proper) :
    M.Feasible M.winners.toFinset ∧
    ∀ D, M.Feasible D → M.worth D ≤ M.worth M.winners.toFinset := by
  have none : M.Feasible ∅ := by constructor <;> simp
  obtain ⟨X,hX,_⟩ := none.encode h
  obtain ⟨ok,best⟩ := optimize_spec h.domain h.ordered h.non_crossing ⟨X,hX⟩
  obtain ⟨good,sel⟩ := decoded ok
  refine ⟨good,fun D hd => ?_⟩
  obtain ⟨Y,hY,s⟩ := hd.encode h
  have cmp := best _ hY
  rw [value_eq,score_eq h s hd,score_eq h sel good] at cmp
  exact cmp

end Reservations.Paper.Polygon.Menu
#print axioms Reservations.Paper.Polygon.Menu.winners_spec
