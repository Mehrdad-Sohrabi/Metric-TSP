import Reservations.SpokeAdvancePivotLink
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! Distinct top components yield compatible edge choices. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Pivot
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {edge : Fin L.m → Label (n+1)}

structure Row (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (edge : Fin L.m → Label (n+1)) : Prop where
  active : Active L S h
  apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (L.site i).level = (L.site j).level →
    chamber L h i ≠ chamber L h j
  pick : ∀ i ∈ S, edge i ∈ costly W i h
  link : ∀ i ∈ S, Link W i h (edge i)

theorem build (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full) (R : Active L S h)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → (L.site i).level = (L.site j).level →
      chamber L h i ≠ chamber L h j) :
    ∃ edge, Row W S h edge := by
  choose! edge ok using fun i (hi : i ∈ S) => pick (local_active R hi) W hT full
  exact ⟨edge,R,apart,fun i hi => (ok _ hi).1,fun i hi => (ok _ hi).2⟩

namespace Row
variable (R : Row W S h edge)

include R in
theorem separate (hi : i ∈ S) (hj : j ∈ S) (ne : i ≠ j)
    (hf : e ∈ costly W i h) : e ≠ edge j := by
  intro eq
  have other : e ∈ costly W j h := eq.symm ▸ R.pick j hj
  have same : (L.site i).level = (L.site j).level := by
    rcases lt_trichotomy (L.site i).level (L.site j).level with lt|le|gt
    · have le : top L i ≤ d.s (L.site j).level := d.monotone (by omega)
      exact ((mem_filter.mp other).2.not_gt
        (((internal hf).1.trans_le le).trans (window _ _ R.active.band).1)).elim
    · exact le
    have le : top L j ≤ d.s (L.site i).level := d.monotone (by omega)
    exact ((mem_filter.mp hf).2.not_gt
      (((internal other).1.trans_le le).trans (window _ _ R.active.band).1)).elim
  have z (k : Fin L.m) (hk : k ∈ S) :
      Located L (L.site k).level (top L k) (chamber L h k) := by
    obtain ⟨X,_,ex,_⟩ := (R.active.ready k hk).pieces
    exact ⟨k,X.A,rfl,(mem_filter.mp X.final).2,ex⟩
  have a := z i hi
  have t : top L i = top L j := by rw [top,same];rfl
  rw [same,t] at a
  have dis := a.apart (z j hj) (R.apart i hi j hj ne same)
  induction e using Sym2.ind with
  | _ u v =>
    exact disjoint_left.mp dis
      ((mem_insideEdges.mp (internal hf).2).2 u (Sym2.mem_mk_left _ _))
      ((mem_insideEdges.mp (internal other).2).2 u (Sym2.mem_mk_left _ _))

def selection : Selection W where
  sites := S
  edge := edge
  inc := R.active.good
  present := fun _ hi => Route.allowed (mem_union_right _ (R.pick _ hi))
  final := fun i hi => (R.active.ready i hi).endpoints (R.pick i hi)
  distinct := by
    intro i hi j hj eq
    exact by_contra fun ne => R.separate hi hj ne (R.pick i hi) eq

variable (full : ∀ R, (L.localPlan R).Full)

theorem base (hi : i ∈ S) : ∀ e ∈ (rest W i h (edge i)).val,
    e ∈ (R.selection.family full).base := by
  intro e he
  have edge_mem : e ∈ W.plan.G := by
    rcases mem_union.mp he with z|z
    · obtain ⟨j,hj,a⟩ := mem_biUnion.mp z
      exact Multiset.mem_toFinset.mp (mem_inter.mp (mem_inter.mp a).1).1
    exact Route.allowed (mem_union_right _ (mem_erase.mp z).2)
  rw [R.selection.split] at edge_mem
  rcases Multiset.mem_add.mp edge_mem with base|disp
  · exact base
  obtain ⟨j,_,eq⟩ := mem_copies.mp disp
  let k := R.selection.pick j
  have hk : k ∈ S := R.selection.mem j
  change edge k = e at eq
  rcases mem_union.mp he with small|big
  · have kept : e ∈ Matching.kept W S h := by
      obtain ⟨r,hr,a⟩ := mem_biUnion.mp small
      exact mem_biUnion.mpr ⟨r,mem_singleton.mp hr ▸ hi,a⟩
    have cost : e ∈ pool W S h := mem_biUnion.mpr ⟨k,hk,eq ▸ R.pick k hk⟩
    exact (disjoint_left.mp (R.active.away W) kept cost).elim
  obtain ⟨no,yes⟩ := mem_erase.mp big
  by_cases same : i = k
  · exact (no (eq.symm.trans (congrArg edge same.symm))).elim
  exact (R.separate hi hk same yes eq.symm).elim

theorem retained (hi : i ∈ S) :
    ∀ e ∈ (localEdges W i h).val, e ∈ (R.selection.family full).base :=
  fun _ he => R.base full hi _ (mem_union_left _ he)

end Row
end Reservations.Assembly.Discount.Cutoff.Pivot
#print axioms Reservations.Assembly.Discount.Cutoff.Pivot.Row.base
