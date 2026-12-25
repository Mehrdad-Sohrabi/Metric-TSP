import Reservations.CloudJointShores
import Reservations.CloudJointScheduledTour
import Reservations.CloudAcyclicChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The marker portfolio with lower-level pairs restored. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Marker.Lifted
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 1800000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
open Matching hiding Scene chamber at_chamber
open Spokes.PieceBudget RecursiveTSP.Price.Exposure
variable {E F : Labels (n+1)} {Z : Piece (n+1)}

variable {path : Fin L.m → Labels (n+1)} {Aset : Finset (Fin L.m)}
    {edge : Fin L.m → Label (n+1)}

local notation "ℓ" => Orient.Timed.bandNum L
namespace Switch
variable (B : Selection W) (full : ∀ R, (L.localPlan R).Full)
  (F : Finset (Fin L.m))
local notation "D" => Orient.layout B full F

theorem ordinary (j : Fin B.sites.card) (no : B.pick j ∉ F)
    (ok : (B.family full).LowerCrossing (ℓ) W.plan.b j) : (D).LowerCrossing (ℓ) W.plan.b j := by
  have fixed : (D).keepOn j = (B.family full).keepOn j := if_neg no
  have test : (D).reserveOn j = (B.family full).reserveOn j := if_neg no
  have labels : (D).S j = (B.family full).S j := if_neg no
  unfold SiteData.LowerCrossing SiteData.lowerFrame
  rw [fixed,test,labels]
  exact ok

theorem swapped (j : Fin B.sites.card) (yes : B.pick j ∈ F)
    (ok : (Rotation.family B full).LowerCrossing (ℓ) W.plan.b j) : (D).LowerCrossing (ℓ) W.plan.b j := by
  have fixed : (D).keepOn j = (Rotation.family B full).keepOn j := if_pos yes
  have test : (D).reserveOn j = (Rotation.family B full).reserveOn j := if_pos yes
  have labels : (D).S j = (Rotation.family B full).S j := if_pos yes
  unfold SiteData.LowerCrossing SiteData.lowerFrame
  rw [fixed,test,labels]
  exact ok

def reversals :=
  (univ.filter fun j => ¬(B.family full).LowerCrossing (ℓ) W.plan.b j).image B.pick

theorem constrained (either : ∀ j, (B.family full).LowerCrossing (ℓ) W.plan.b j ∨ (Rotation.family B full).LowerCrossing (ℓ) W.plan.b j) :
    ∃ F ⊆ B.sites, (∀ j, (B.family full).LowerCrossing (ℓ) W.plan.b j → B.pick j ∉ F) ∧ ∀ j, (Orient.layout B full F).LowerCrossing (ℓ) W.plan.b j := by
  refine ⟨reversals B full,?_,?_,?_⟩
  · intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact B.mem _
  · intro j good hit
    obtain ⟨l,hl,eq⟩ := mem_image.mp hit
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ good)
  intro j
  by_cases ok : (B.family full).LowerCrossing (ℓ) W.plan.b j
  · refine ordinary B full _ j ?_ ok
    intro h
    obtain ⟨l,hl,eq⟩ := mem_image.mp h
    exact (mem_filter.mp hl).2 ((B.reverse.injective eq).symm ▸ ok)
  exact swapped B full _ j (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,ok⟩,rfl⟩)
    ((either j).resolve_left ok)


end Switch

theorem lower_index {j i : Fin L.m} (hh : h ∈ Set.Ioc 0 0.07204)
    (hf : e ∈ Route.lifted W i h) (st : L.stage e = j.val + 1) :
    (ℓ) j < (ℓ) i := by
  have pref := (mem_inter.mp hf).2
  obtain ⟨lev,hit⟩ := (L.stage_spec st).1
  have w := window d (L.site i).level hh
  have le : d.band e < d.s ((L.site i).level+1) :=
    d.band_lt.mpr ((mem_filter.mp (mem_filter.mp pref).1).2.trans_le w.2)
  rw [lev] at le
  have b := d.strict_price.lt_iff_lt.mp le
  have ne : (L.site j).level ≠ (L.site i).level :=
    fun eq => L.prefix_avoids (w.active eq) pref hit
  exact Orient.Timed.band_lt (by omega)

namespace Picked
variable {R : Portfolio W S h path} (P : Picked R Aset edge)
    (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)

theorem prior (j : Fin Aset.card) :
    let i := P.selection.pick j
    ∀ f ∈ (Route.lifted W i h ∪ (path i).erase (edge i)).val,
      f ∈ (P.selection.family full).lowerPrevious (ℓ) W.plan.b j := by
  intro i f hf
  have hi : i ∈ Aset := P.selection.mem j
  have sub := R.sub i (P.subset hi)
  have band := (R.obs _ (P.subset hi)).band
  have lift : f ∈ W.plan.G ∨
      (f ∈ copies (univ.filter fun k => (ℓ) k < (ℓ) i) W.plan.a ∨
        f ∈ copies (univ.filter fun k => (ℓ) k < (ℓ) i) W.plan.b) := by
    rcases mem_union.mp hf with e|e
    · have tree := (mem_inter.mp e).1
      change f ∈ T.val at tree
      rw [← W.full,Plan.full] at tree
      rcases Multiset.mem_add.mp tree with tree|tree
      · rcases Multiset.mem_add.mp tree with tree|tree
        · exact .inl tree
        obtain ⟨k,_,rfl⟩ := mem_copies.mp tree
        exact .inr (.inl (mem_copies.mpr ⟨k,mem_filter.mpr
          ⟨mem_univ _,lower_index band e (W.mate k).1⟩,rfl⟩))
      obtain ⟨k,_,rfl⟩ := mem_copies.mp tree
      exact .inr (.inr (mem_copies.mpr ⟨k,mem_filter.mpr
        ⟨mem_univ _,lower_index band e (W.second k).1⟩,rfl⟩))
    exact .inl (Route.allowed (mem_union_right _ (sub (mem_erase.mp e).2)))
  rcases lift with orig|ha|hb
  case inr.inl => exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr ha)))
  case inr.inr => exact Multiset.mem_add.mpr (.inr hb)
  refine Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl ?_)))
  apply P.selection.before_edge full j orig
  intro k hk le eq
  change f = edge k at eq
  rcases le.eq_or_lt with same|lt
  · change i = k at same
    subst k
    rcases mem_union.mp hf with a|a
    · exact disjoint_left.mp (Route.apart_lifted W i h _) a (eq.symm ▸ P.costly_mem hi)
    exact (mem_erase.mp a).1 eq
  rcases mem_union.mp hf with a|a
  · exact P.above hi hk lt (eq ▸ a)
  exact P.fresh _ hk _ (P.subset hi) lt (eq ▸ (mem_erase.mp a).2)

include hT in
theorem either (j : Fin Aset.card) :
    (P.selection.family full).LowerCrossing (ℓ) W.plan.b j ∨ (Rotation.family P.selection full).LowerCrossing (ℓ) W.plan.b j := by
  let i := P.selection.pick j
  have hi : i ∈ Aset := P.selection.mem j
  let B := R.obs i (P.subset hi)
  have sub := P.prior full j
  have small : ∀ e ∈ (Route.lifted W i h).val, e ∈ (P.selection.family full).lowerPrevious (ℓ) W.plan.b j :=
    fun _ he => sub _ (mem_union_left _ he)
  have hu := joined_mono (end_joined_lifted W hT B.band
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)) small
  have hv := joined_mono (end_joined_lifted W hT B.band
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))) small
  obtain ⟨X,Y,x,y,a,b,l,contacts⟩ := B.fit hT full (R.sub _ (P.subset hi))
    (R.min _ (P.subset hi)) (P.edge_mem i hi)
  rcases contacts with p|q
  · exact .inl (P.selection.lower_shores full j hu hv (joined_mono x sub) (joined_mono y sub) p (b _) l)
  exact .inr (Rotation.lower_shores P.selection full j hu hv (joined_mono x sub) (joined_mono y sub)
    q (a _) l)

variable (fit : ∀ i ∈ Aset, Exclusive path S i → Route.Fits L i (Route.lifted W i h) (path i) (edge i))

include hT fit in
theorem left_cross (j : Fin Aset.card) (solo : Exclusive path S (P.selection.pick j)) :
    (P.selection.family full).LowerCrossing (ℓ) W.plan.b j := by
  let i := P.selection.pick j
  have hi : i ∈ Aset := P.selection.mem j
  let B := R.obs i (P.subset hi)
  have sub := P.prior full j
  have small : ∀ e ∈ (Route.lifted W i h).val, e ∈ (P.selection.family full).lowerPrevious (ℓ) W.plan.b j :=
    fun _ he => sub _ (mem_union_left _ he)
  have hu := joined_mono (end_joined_lifted W hT B.band
    (show L.U i ∈ (L.step i).ends from mem_insert_self ..)) small
  have hv := joined_mono (end_joined_lifted W hT B.band
    (show L.V i ∈ (L.step i).ends from mem_insert_of_mem (mem_singleton_self _))) small
  obtain ⟨X,Y,x,y,p,b,l⟩ := fit i hi solo
  exact P.selection.lower_shores full j hu hv (joined_mono x sub) (joined_mono y sub) p (b _) l

include hT fit in
theorem limited (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1) :
    ∃ F ⊆ Aset, (∀ j, Exclusive path S (P.selection.pick j) → P.selection.pick j ∉ F) ∧
      (∑ l, (Orient.rates P.selection full F).gain l) ≤ tourRoom W := by
  obtain ⟨F,sub,no,ok⟩ := Switch.constrained P.selection full (P.either hT full)

  have price : ∀ j, d.s (L.site (P.selection.pick j)).level ≤ c (P.selection.displaced j) := by
    intro j
    have hi : P.selection.pick j ∈ Aset := P.selection.mem j
    have band := (R.obs _ (P.subset hi)).band
    exact (window _ _ band).1.le.trans (mem_filter.mp (P.costly_mem hi)).2
  have staged := Orient.Timed.staged P.selection full F hT price ok
  exact ⟨F,sub,fun j h => no j (P.left_cross hT full fit j h),
    Orient.Timed.financed P.selection full F staged sub hn hc unit⟩

end Picked
end Reservations.Assembly.Discount.Cutoff.Marker.Lifted
