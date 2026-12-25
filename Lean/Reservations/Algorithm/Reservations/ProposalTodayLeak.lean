import Reservations.ProposalTodayBound
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Charging the omitted mass to the original exterior

The omitted witness is outside the original parent, even when the
selected list skips several levels of the laminar hierarchy. Its
mass is at most the smaller of 0.36 and this end's exterior mass.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Listing
open Finset TSPGap Laminar
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} (B : Listing d)
  (P R : d.Region)

theorem contains_parent (h : P.P ∈ R.children) : R.P ⊆ B.parent P := by
  have hb : B.parent P ∈ candidates B.regions B.inner P :=
    cap_mem B.regions B.inner P
  rcases mem_insert.mp hb with he|he
  · rw [he]
    exact subset_univ _
  obtain ⟨Q,hQ,hq⟩ := mem_image.mp he
  rw [← hq]
  have hh : Q.P ∈ (ofBands d (Nat.succ_pos n)).sets :=
    (mem_ofBands d _).mpr (.inl ⟨_,Q.upper⟩)
  intro v hv
  obtain ⟨V,hV,hv'⟩ := R.children_cover hv
  exact above_child d _ R h hV hh (mem_filter.mp hQ).2.1 hv'

theorem outside_le (hx : x ∈ subtourLP (n+1)) (h : P.P ∈ R.children) :
    pairSum x P.P (B.inner P \ B.parent P) ≤ R.outer P.P := by
  apply Admissible.pair_mono hx P.P
  intro v hv
  exact mem_compl.mpr fun g => (mem_sdiff.mp hv).2 (B.contains_parent P R h g)

end Reservations.Exterior.Proposals.Listing
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 5200000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => lossAt hc hx C ht en (𝕀) (𝕓) P
local notation "δ" => leakBill hc hx C ht en m a P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)

include ok ha in
theorem omitted_le (on : P ∈ (𝔹).regions) (R : (𝔇).Region) (h : P.P ∈ R.children) :
    ℓ ≤ min 0.36 (R.outer P.P) := by
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  have H := automatic hc hx C ht en (𝕀) (𝕓) ha'
  have he := H.small P on
  have hr := H.list.free P on
  have eq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    rfl
  let v := (𝔹).left P
  let w := (𝔹).right P
  have hne : v ≠ w := fun h => (H.list.poles P on).2.2 (congrArg P.kid h)
  have g : Small.Cell x 𝕣 P.P ((𝔹).inner P) (P.kid v) (P.kid w) :=
    ⟨hr,H.list.witness P on,eq.le.trans he,(P.mem_children.mp (P.kid_mem v)).2,
      (P.mem_children.mp (P.kid_mem w)).2,(P.mem_children.mp (P.kid_mem v)).1.nonempty,
      (P.mem_children.mp (P.kid_mem w)).1.nonempty,HeadTripod.child_separation P v w hne⟩
  refine le_min ((H.leak P on).trans ?_) ((𝔹).outside_le P R hx h)
  linarith only [eq,g.witness,g.j0 hx,he]

def leakAllowance {d : Bands c x} (L : d.Schedules hx)
    (m a : Piece (n+1) → ℝ) (i : Fin L.m) (U : Piece (n+1)) :=
  if Small.Survivor.Simple (Grid.excess x U) (a U) (m U) then 0
  else 1.26 * min 0.36 ((L.site i).outer U)

local notation "𝕐" => rateMap (L:=𝕃) (leakAllowance hx 𝕃 m a)

theorem leak_allow_nn {U} (hm : U ∈ (𝕃).removals) : 0 ≤ 𝕐 U := by
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
  rw [rateMap_eq _ i hi,leakAllowance]
  split
  · exact le_rfl
  exact mul_nonneg (by norm_num) (le_min (by norm_num) (((𝕃).site i).outer_nn hx U))

include ok ha in
theorem leak_ceiling :
    δ ≤ if P.P ∈ (𝕃).removals then headCoeff * 𝕐 P.P else 0 := by
  rw [leakBill]
  split
  next h =>
    obtain ⟨on,hm,_,_,hp⟩ := h
    rw [ite_eq_left hm]
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hm
    have ns : ¬Small.Survivor.Simple E (a P.P) (m P.P) := fun hs =>
      hp.not_ge (simple_free hc hx C ht en m a P ok ha on hs)
    rw [rateMap_eq _ i hi,leakAllowance,ite_eq_right ns]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (omitted_le hc hx C ht en m a P ok ha on _ ((𝕃).removal_parent i hi)) (by norm_num)) head_nn
  split
  next h => exact mul_nonneg head_nn (leak_allow_nn hx m a h)
  exact le_rfl

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.leak_ceiling
