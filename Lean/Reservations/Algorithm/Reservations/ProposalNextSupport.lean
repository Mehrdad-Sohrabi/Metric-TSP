import Reservations.ProposalNextJoint
import Reservations.ProposalNextMiddle
import Reservations.ProposalWalls
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Residual support on real sites, after the incoming credit -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => gross_freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P


local notation "D" => actual hn C L hc hK (T:=T) en P
local notation "𝕦" => width hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕝" => amount hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕥" => Small.uncovered x P.P
local notation "𝕋" => Small.reserve x P.P

theorem gross_positive_pair (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24)
    (ha : ∀ U ∈ L.removals, 0 ≤ a U) (h : 0 < δ)
    (no : (D).NoSplit (edgeGraph (C.tree P))) :
    ∃ v w, v ≠ w ∧ (D).large = {v,w} := by
  obtain ⟨gap,_⟩ := gross_outstanding hn C L hc hK (T:=T) en m a P hr he ha h
  have eq := actual_excess hn C L hc hK (T:=T) en P
  obtain ⟨v,w,hv,hw,_⟩ := (D).positive_remainder (child_connected C P) no
    (fun u _ => poleFee_nn P hx u) ((parent_excess_nn P hx).trans eq.ge) (eq.le.trans he)
    (by rw [eq]; exact gap)
  refine ⟨v,w,hv,?_⟩
  rw [hw]
  ext; simp


end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.gross_positive_pair
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => gross_perRegion hc hx C ht en m a


local notation "𝔹" => gross_selectedList hc hx C ht en m a
local notation "𝕁" => gross_residual hc hx C ht en m a (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "D" => 𝕄 P
local notation "G" => edgeGraph (C.tree P)


theorem gross_no_witness (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) (he : E ≤ (y:ℝ))
    (off : P ∉ (𝔹).regions) (no : (D).NoSplit (G)) :
    PairWall hc hx C ht en P := by
  have hu := ((gross_force_small hc hx C ht en m a P ha h hr he).2 no).1
  have hd := h.trans_le (gross_residual_le hc hx C ht en m a (𝔹) P)
  obtain ⟨v,w,hvw,hl⟩ := gross_positive_pair 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr hu ha hd no
  have hc' := HeadTripod.child_connected C P
  obtain ⟨q,hq,hqw⟩ := HeadTripod.first_edge (hc' v w) hvw
  refine ⟨v,w,q,hvw,hl,hq,hqw,?_,?_⟩
  · have eq := actual_excess 𝕟 C 𝕃 hc ht (T:=K₀) en P
    obtain ⟨gap,_⟩ := gross_outstanding 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr hu ha hd
    have hy : HeadTripod.Cell.relief (D).e = 0 := by
      unfold HeadTripod.Cell.relief
      rw [ite_eq_right (fun h' => by linarith only [h'.1,eq,hu])]
    have hnn := (parent_excess_nn P hx).trans eq.ge
    have hj : ∀ u ∈ (D).rem, 0 ≤ HeadTripod.poleFee P u :=
      fun u _ => HeadTripod.poleFee_nn P hx u
    have hl' := (D).eligible_of_gap hc' no hnn hvw (by rw [hl]; ext; simp) (HeadTripod.poleFee P) hj
      (by rw [hy,eq]; linarith only [gap])
    exact eq.ge.trans_lt ((D).forced_flex hvw (by rw [hl]; ext; simp) (HeadTripod.poleFee P) hj hnn hl'
      (.refl _) hqw)
  intro I hi horig hs
  apply off
  apply (gross_selected_iff hc hx C ht en m a P).mpr
  refine ⟨hd,hr,hu,no,v,w,I,hvw,hl,hi,horig,?_⟩
  have hh := lesser_covered 𝕟 C 𝕃 hc ht (T:=K₀) en P hvw hl (.refl _) hqw
  rcases hs with h₁|h₂
  · exact .inl ((hh _).trans_lt h₁)
  exact .inr ((hh _).trans_lt h₂)

theorem gross_forced_retention (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) (he : E ≤ (y:ℝ))
    (off : P ∉ (𝔹).regions) :
    Overloaded hc hx C ht en P ∨ PairWall hc hx C ht en P := by
  by_cases h' : Overloaded hc hx C ht en P
  · exact .inl h'
  exact .inr (gross_no_witness hc hx C ht en m a P ha h hr he off (unsplit hc hx C ht en P h'))

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.gross_forced_retention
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
local notation "𝔹" => gross_selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => gross_residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P

local notation "𝕄" => site_lossCell 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "G" => edgeGraph (C.tree P)
local notation "𝕦" => incomingOuter (𝔇) P.P
local notation "𝒬" => Bands.Schedules.localPlan (𝕃) P
local notation "B" => Child.localRebate (Grid.excess x P.P)

/-- The remaining support depends only on the physical rows and the geometry. -/
def unlistedSupport : Prop :=
  𝕣 ∉ P.P ∧
  ((E ≤ (y:ℝ) ∧ (Overloaded hc hx C ht en P ∨ PairWall hc hx C ht en P)) ∨
  (P.P ∉ (𝕃).removals ∧ (y:ℝ) < E ∧
    ((E < 0.4 ∧ (𝕄).MiddleObstruction G 𝕦) ∨
    (0.4 ≤ E ∧ E < 2 ∧ outsideCandidates 𝕃 P + 𝕦 < B ∧
      (∀ U ∈ (𝒬).final, outsideCandidates 𝕃 P + P.outer U + 𝕦 < B) ∧
      2+E < ((𝒬).candidates.card:ℝ)*(B - 𝕦)))))

theorem joint_positive_support (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1)
    (hp : 0 < jointOpenBill hc hx C ht en m a P) :
    unlistedSupport hc hx C ht en P := by
  have hn := sub_pos.mp ((lt_max_iff.mp hp).resolve_left (lt_irrefl _))
  have hb := mul_nonneg (show 0 ≤ (mu:ℝ) by norm_num [mu,rho]) (childReturn_nn 𝕃 P.P)
  have h := hb.trans_lt hn
  rw [gross_openBill] at h hn
  by_cases on : P ∈ (𝔹).regions
  · rw [ite_eq_left on] at h
    exact (lt_irrefl _ h).elim
  rw [ite_eq_right on] at h hn
  have hd (hm : P.P ∈ (𝕃).removals) :=
    gross_removed_positive hc hx C ht en (𝕀) (𝕓) P h hm
  have hr : 𝕣 ∉ P.P := by
    by_cases hm : P.P ∈ (𝕃).removals
    · exact fun hh => (hd hm).2.2.ne' ((enlarged_ok C 𝕃 en m ok _ hm).2.2.2 hh)
    exact (gross_free_positive hc hx C ht en (𝕀) (𝕓) P h hm).1
  refine ⟨hr,?_⟩
  rcases le_or_gt E (y:ℝ) with hl|hl
  · exact .inl ⟨hl,gross_forced_retention hc hx C ht en (𝕀) (𝕓) P
      (fun U hu => (mixed_ok C 𝕃 en m a ok ha U hu).1) h hr hl on⟩
  have hs : P.P ∉ (𝕃).removals := fun hm =>
    hl.not_ge ((hd hm).1.trans (by norm_num [y]))
  have due : stillOwes 𝕟 C 𝕃 hc ht (T:=K₀) P := by
    have hh := hn.trans_le (gross_residual_le hc hx C ht en (𝕀) (𝕓) (𝔹) P)
    rw [gross_perRegion,activeDebt,ite_eq_right (fun h => hs h.1),
      add_zero,gross_freeDebt,ite_eq_right (not_or_intro hr hs)] at hh
    exact hh
  refine .inr ⟨hs,hl,?_⟩
  rcases lt_or_ge E 0.4 with hu|hu
  · exact .inl ⟨hu,middle_after_return 𝕟 C 𝕃 hc ht P hr hs hl hu due⟩
  obtain ⟨he,_,ht',hf⟩ := high_after_return 𝕟 C 𝕃 hc ht P hr hs hu due
  exact .inr ⟨hu,he,ht',hf,count_after_return 𝕟 C 𝕃 hc ht P hr hs hu due⟩

def supportTotal :=
  (∑ P ∈ univ.filter (unlistedSupport hc hx C ht en),
    P.price * jointOpenBill hc hx C ht en m a P) - (poleCost:ℝ)*precision

theorem joint_support_eq (ok : Laminar.HeadSite.Access.FinalCredit C 𝕃 m en)
    (ha : ∀ U ∈ (𝕃).removals, a U ∈ Set.Icc (0:ℝ) 1) :
    jointOpenTotal hc hx C ht en m a = supportTotal hc hx C ht en m a := by
  rw [jointOpenTotal,supportTotal]
  congr 1
  symm
  refine sum_subset (filter_subset _ _) ?_
  intro Q hQ h
  have z : jointOpenBill hc hx C ht en m a Q ≤ 0 :=
    le_of_not_gt (fun hp => h (mem_filter.mpr
      ⟨hQ,joint_positive_support hc hx C ht en m a Q ok ha hp⟩))
  rw [le_antisymm z (le_max_left _ _),mul_zero]

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.joint_positive_support
#print axioms Reservations.Review.Initial.Access.joint_support_eq
