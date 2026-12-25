import Reservations.ProposalLesser
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# The two witness branches on normalized lesser shares
Each physical row with a positive lesser share has a unique nonroot
source outside the region. Admissibility puts this entire source on
one side. The nearest ancestor cuts away at most half its lost mass.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole
open Exterior.Proposals
open scoped Classical
set_option maxRecDepth 6000
set_option maxHeartbeats 3200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (root : Fin n) (P : d.Region)
local notation "𝔼" => everyEdge d hx
local notation "𝔽" => ofBands d hn
local notation "𝕀" => Fin (Fintype.card C.Edge)
local notation "𝔸" => regionNode hn P
local notation "W" => siteWeights C L hc hK (T := T) root
local notation "D" => cellOf hn C W
local notation "J" => site_rowShare hn C L hc hK (T:=T) root P
local notation "𝕄" => shares C 𝔼 hc hK (T:=T) root
local notation "F" => Child.distribution (Grid.excess x P.P)
local notation "κ" => cutoffOf hn C W root


variable (S : Finset (HeadTripod.Rows C)) (v w : Fin P.children.card)
local notation "𝕍" => P.kid v
local notation "𝕎" => P.kid w
local notation "𝕖" => ex x P.P

local notation "𝕃" => less hn C L hc hK (T:=T) root P v w
local notation "𝕊" => sources hn C L hc hK (T:=T) root P S v w
local notation "𝕡" => amount hn C L hc hK (T:=T) root P S v w
local notation "𝕝" => lesser hn C L hc hK (T:=T) root P S v w
local notation "𝕦" => width hn C L hc hK (T:=T) root P S v w


open Exterior.Proposals.Small
variable {I B : Piece n}
  (hne : v ≠ w) (hi : Admissible.Side x P.P root I)
  (original : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ)
  (hs : HeadTripod.Witness.shortfall (x:=x) P.P (fun A => 2*amount hn C L hc hK (T:=T) root P S v w A) I)

include hne hi original hs in
theorem alternatives (hB : B ∈ d.nodes) (hsub : P.P ⊆ B) :
    witnessI x P.P I B 𝕍 𝕎 𝕦 ∨ witnessY x P.P I 𝕍 𝕎 𝕦 := by
  have h := split_total hn C L hc hK (T:=T) root P S v w (A:=I) (B:=(P.P ∪ I)ᶜ) fun r hr => by
    obtain ⟨ho,hd⟩ := origins hn C L hc hK root P S v w hr
    exact original _ ho hd
  rcases hs with hI|hY
  · right
    have hd : Disjoint P.P (P.P ∪ I)ᶜ :=
      disjoint_left.mpr fun _ hp hy => mem_compl.mp hy (mem_union_left _ hp)
    obtain ⟨hu,hv⟩ := on_side hn C L hc hK (T:=T) root P S v w hd
    rw [Admissible.missing_eq hi.off,cutSum_compl] at hI
    unfold witnessY width ex outside
    constructor <;> linarith only [h,hI,hu,hv]
  left
  obtain ⟨hu,hv⟩ := on_side hn C L hc hK (T:=T) root P S v w hi.off.symm
  obtain ⟨hu',hv'⟩ := on_side hn C L hc hK (T:=T) root P S v w
    (hi.off.symm.mono_right (inter_subset_left (s₁:=I) (s₂:=B)))
  have hcap := half_side hn C L hc hK (T:=T) root P S v w
    (hi.off.symm.mono_right (show I \ B ⊆ I from sdiff_subset)) hne
  have hsplit := split_above hn C L hc hK (T:=T) root P S v w I hB hsub
  unfold witnessI width ex
  exact ⟨by linarith only [h,hY,hu],by linarith only [h,hY,hv],
    by linarith only [h,hY,hu',hcap,hsplit],by linarith only [h,hY,hv',hcap,hsplit]⟩

include hne hi in
theorem proposal_cell (hr : root ∉ P.P) (he : 𝕖 ≤ 0.24) :
    Small.Cell x root P.P I 𝕍 𝕎 :=
  ⟨hr,hi,he,(P.mem_children.mp (P.kid_mem v)).2,(P.mem_children.mp (P.kid_mem w)).2,
   (P.mem_children.mp (P.kid_mem v)).1.nonempty,(P.mem_children.mp (P.kid_mem w)).1.nonempty,
   HeadTripod.child_separation P v w hne⟩

include hne hi original hs in
theorem exposure (hB : B ∈ d.nodes) (hsub : P.P ⊆ B)
    (hL : pairSum x P.P (I \ B) ≤ 1.5*ex x I)
    (hu : 𝕦 ≤ 1/2)
    (hg : 0 < uncovered x P.P 𝕍 𝕎 𝕦) :
    Small.Exposure x P.P I B 𝕍 𝕎 𝕦 :=
  ⟨hu,hg,hL,alternatives hn C L hc hK root P S v w hne hi original hs hB hsub⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.exposure
