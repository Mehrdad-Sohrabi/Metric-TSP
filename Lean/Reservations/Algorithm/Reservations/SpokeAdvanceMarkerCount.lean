import Reservations.SpokeAdvanceMarkerSep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-! At least half the third-piece connectors have a fresh label that
no earlier insertion requires. Counting uses actual eligible labels,
without a bound on the number of sites served by a top component. -/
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


namespace Trace
variable (R : Trace L i h)

def tint (W : Realized L T) (e : Label (n+1)) : Prop :=
  e ∈ costly W i h ∧ color R.deleted R.sign e

include R in
theorem zone (he : e ∈ costly W i h) (hu : u ∈ e) : u ∈ (L.site i).P := by
  obtain ⟨X,Y,hx,hy,x,hx',y,hy',rfl⟩ := R.scene.endpoints he
  rcases Sym2.mem_iff.mp hu with rfl|rfl
  · exact (final_cell hx).2 hx'
  exact (final_cell hy).2 hy'

include R in
theorem shared (B : Trace L j h) (he : e ∈ costly W i h) (hf : e ∈ costly W j h) :
    L.site i = L.site j ∧ chamber L h i = chamber L h j := by
  have levels : (L.site i).level = (L.site j).level := by
    rcases lt_trichotomy (L.site i).level (L.site j).level with lt|eq|gt
    · have le : top L i ≤ d.s (L.site j).level := d.monotone (by omega)
      exact ((mem_filter.mp hf).2.not_gt
        (((internal he).1.trans_le le).trans (window _ _ R.band).1)).elim
    · exact eq
    have le : top L j ≤ d.s (L.site i).level := d.monotone (by omega)
    exact ((mem_filter.mp he).2.not_gt
      (((internal hf).1.trans_le le).trans (window _ _ R.band).1)).elim
  induction e using Sym2.ind with
  | _ a b =>
    have ha := Sym2.mem_mk_left a b
    constructor
    · by_contra ne
      exact disjoint_left.mp (Bands.Region.disjoint levels ne) (R.zone he ha) (B.zone hf ha)
    by_contra ne
    have atI := R.loc
    have t : top L i = top L j := by rw [top,levels];rfl
    rw [levels,t] at atI
    exact disjoint_left.mp (atI.apart B.loc ne) ((mem_insideEdges.mp (internal he).2).2 _ ha)
      ((mem_insideEdges.mp (internal hf).2).2 _ ha)

theorem own (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (sub : E ⊆ costly W i h) (p : Minimal (Route.retained W i h) E R.p R.q) :
    ∃ e ∈ E, ∃ f ∈ E, R.tint W e ≠ R.tint W f := by
  have ne : R.sign R.p ≠ R.sign R.q := fun eq => R.left (full _) (eq.symm ▸ R.right)
  obtain ⟨e,he,f,hf,no⟩ := (R.partition W hT).contrast sub p R.off_left R.off_right ne
  refine ⟨e,he,f,hf,?_⟩
  simp only [tint,sub he,sub hf,true_and]
  exact no

theorem prior (hT : Bands.Greedy L.priorityKey T) (B : Trace L j h) (lt : j < i)
    (sub : E ⊆ costly W j h) (p : Minimal (Route.retained W j h) E B.p B.q) :
    ∀ e ∈ E, ∀ f ∈ E, R.tint W e = R.tint W f := by
  by_cases overlap : ∃ e ∈ E, e ∈ costly W i h
  · obtain ⟨e,he,hf⟩ := overlap
    obtain ⟨region,bin⟩ := R.shared B hf (sub he)
    have same : costly W i h = costly W j h := by
      unfold costly eligible splitAt top
      rw [region,bin]
    have small : Route.retained W i h = Route.retained W j h := by
      unfold Route.retained splitAt
      rw [region]
    rw [← same] at sub
    rw [← small] at p
    intro e he f hf
    simp only [tint,sub he,sub hf,true_and]
    exact (R.partition W hT).monochrome sub p (R.bridge B lt region bin) _ he _ hf
  intro e he f hf
  have first : e ∉ costly W i h := fun z => overlap ⟨_,he,z⟩
  have last : f ∉ costly W i h := fun z => overlap ⟨_,hf,z⟩
  simp [tint,first,last]

end Trace

structure Portfolio (W : Realized L T) (S : Finset (Fin L.m)) (h : ℝ)
    (path : Fin L.m → Labels (n+1)) where
  obs : ∀ i ∈ S, Trace L i h
  sub : ∀ i ∈ S, path i ⊆ costly W i h
  min : ∀ i, ∀ hi : i ∈ S, Minimal (Route.retained W i h) (path i) (obs i hi).p (obs i hi).q

namespace Portfolio
variable {path : Fin L.m → Labels (n+1)} (R : Portfolio W S h path)

def tint (i : Fin L.m) : Label (n+1) → Prop :=
  if hi : i ∈ S then (R.obs i hi).tint W else fun _ => False

theorem colors (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    Colors S path R.tint := by
  constructor
  · intro i hi
    simp only [tint,dite_eq_left hi]
    exact (R.obs _ hi).own hT full (R.sub _ hi) (R.min _ hi)
  intro i hi j hj lt
  simp only [tint,dite_eq_left hi]
  exact (R.obs _ hi).prior hT (R.obs _ hj) lt (R.sub _ hj) (R.min _ hj)

include R in
theorem count (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full) :
    ∃ A ⊆ S, (∀ i ∈ A, Adds path S i) ∧ S.card ≤ 2*A.card :=
  Marker.half (R.colors hT full)

end Portfolio

theorem portfolio (W : Realized L T) (hT : Bands.Greedy L.priorityKey T)
    (obs : ∀ i ∈ S, Trace L i h) :
    ∃ path, Nonempty (Portfolio W S h path) := by
  choose! path ok using fun i (hi : i ∈ S) => (obs i hi).extract W hT
  exact ⟨path,⟨⟨obs,fun i hi => (ok i hi).1,fun i hi => (ok i hi).2⟩⟩⟩

end Reservations.Assembly.Discount.Cutoff.Marker
#print axioms Reservations.Assembly.Discount.Cutoff.Marker.Portfolio.count
