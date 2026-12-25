import Reservations.SpokeAdvanceRotationBatch
import Reservations.SpokeAdvanceMarkerCrossing
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! A fresh edge survives all later removals. Previous displacements
are restored in the connector order. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker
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
open Pivot (costly)
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

structure Picked (R : Portfolio W S h path) (Aset : Finset (Fin L.m))
    (edge : Fin L.m → Label (n+1)) : Prop where
  subset : Aset ⊆ S
  edge_mem : ∀ i ∈ Aset, edge i ∈ path i
  fresh : ∀ i ∈ Aset, ∀ j ∈ S, j < i → edge i ∉ path j

namespace Portfolio
variable (R : Portfolio W S h path)

theorem pick (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    ∃ Aset edge, Picked R Aset edge ∧ S.card ≤ 2*Aset.card := by
  obtain ⟨A,sub,adds,le⟩ := R.count hT full
  unfold Adds at adds
  choose! edge ok using adds
  exact ⟨A,edge,⟨sub,fun i hi => (ok _ hi).1,fun i hi => (ok _ hi).2⟩,le⟩

end Portfolio

namespace Picked
variable {R : Portfolio W S h path} (P : Picked R Aset edge)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)

include P in
theorem costly_mem (hi : i ∈ Aset) : edge i ∈ costly W i h :=
  R.sub _ (P.subset hi) (P.edge_mem _ hi)

def selection : Selection W where
  sites := Aset
  edge := edge
  inc := fun i hi => (R.obs i (P.subset hi)).good
  present := fun i hi => Route.allowed (mem_union_right _ (P.costly_mem hi))
  final := fun i hi => (R.obs i (P.subset hi)).scene.endpoints (P.costly_mem hi)
  distinct := by
    intro i hi j hj eq
    rcases lt_trichotomy i j with lt|r|gt
    · exact (P.fresh _ hj i (P.subset hi) lt (eq ▸ P.edge_mem i hi)).elim
    · exact r
    exact (P.fresh _ hi j (P.subset hj) gt (eq.symm ▸ P.edge_mem j hj)).elim

include P in
theorem above (hi : i ∈ Aset) (hj : j ∈ Aset) (lt : i < j) : edge j ∉ Route.retained W i h := by
  intro he
  have low : c (edge j) < splitAt L i h := (mem_filter.mp (mem_filter.mp (mem_inter.mp he).2).1).2
  have high : splitAt L j h ≤ c (edge j) := (mem_filter.mp (P.costly_mem hj)).2
  rcases L.rank lt with levels|⟨levels,_⟩
  · have le : d.s ((L.site i).level+1) ≤ d.s (L.site j).level := d.monotone (by omega)
    exact high.not_gt (((low.trans_le (window _ _ (R.obs _ (P.subset hi)).band).2).trans_le le).trans
      (window _ _ (R.obs _ (P.subset hj)).band).1)
  have eq : splitAt L i h = splitAt L j h := by rw [splitAt,levels];rfl
  exact high.not_gt (low.trans_eq eq)

theorem prior (j : Fin Aset.card) :
    let i := P.selection.pick j
    ∀ f ∈ (Route.retained W i h ∪ (path i).erase (edge i)).val,
      f ∈ (P.selection.family full).previous j := by
  intro i f hf
  have hi : i ∈ Aset := P.selection.mem j
  have sub := R.sub i (P.subset hi)
  have orig := Route.allowed (union_subset_union (Subset.refl _) ((erase_subset ..).trans sub)
    (show f ∈ Route.retained W i h ∪ (path i).erase (edge i) from hf))
  apply P.selection.before_edge full j orig
  intro k hk le eq
  change f = edge k at eq
  rcases le.eq_or_lt with same|lt
  · change i = k at same
    subst k
    rcases mem_union.mp hf with a|a
    · exact disjoint_left.mp (Route.apart W i h _) a (eq.symm ▸ P.costly_mem hi)
    exact (mem_erase.mp a).1 eq
  rcases mem_union.mp hf with a|a
  · exact P.above hi hk lt (eq ▸ a)
  exact P.fresh _ hk _ (P.subset hi) lt (eq ▸ (mem_erase.mp a).2)

include hT in
theorem either (j : Fin Aset.card) :
    (P.selection.family full).Crossing j ∨ (Rotation.family P.selection full).Crossing j := by
  let i := P.selection.pick j
  have hi : i ∈ Aset := P.selection.mem j
  let B := R.obs i (P.subset hi)
  have sub := P.prior full j
  have small : ∀ e ∈ (Route.retained W i h).val, e ∈ (P.selection.family full).previous j :=
    fun _ he => sub _ (mem_union_left _ he)
  have hu := joined_mono (end_joined W hT B.plain B.band
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)) small
  have hv := joined_mono (end_joined W hT B.plain B.band
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))) small
  obtain ⟨X,Y,x,y,a,b,l,contacts⟩ := B.fit hT full (R.sub _ (P.subset hi))
    (R.min _ (P.subset hi)) (P.edge_mem i hi)
  rcases contacts with p|q
  · exact .inl (P.selection.shores full j hu hv (joined_mono x sub) (joined_mono y sub) p (b _) l)
  exact .inr (Rotation.shores P.selection full j hu hv (joined_mono x sub) (joined_mono y sub)
    q (a _) l)

include hT in
theorem financed (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    ∃ F ⊆ Aset, (∑ l, (Orient.rates P.selection full F).gain l) ≤ tourRoom W := by
  obtain ⟨F,sub,ok⟩ := Switch.choose P.selection full (P.either hT full)
  exact ⟨F,sub,Switch.financed P.selection full F ok sub hn hc unit⟩

end Picked
end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Picked.financed
