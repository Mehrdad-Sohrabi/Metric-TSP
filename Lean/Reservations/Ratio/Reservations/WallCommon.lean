import Reservations.WallRetention
import Reservations.ProposalNextCandidates

/-! §8, rule (ii). The split may depend on the inner set. The two tested
directions start at the original parent, so each costs exactly the
arrival price. No information from higher rows is needed here. -/
noncomputable section
namespace Reservations.Laminar.HeadSite.Access
open HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open scoped Classical
set_option maxHeartbeats 3500000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))}
    (hn : 0 < n+1) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx
local notation "𝕗" => portionAt (T:=T) C 𝔼 hc ht
local notation "𝕄" => site_lossCell hn C L hc ht (T:=T) 𝕣 P
local notation "G" => edgeGraph (C.tree P)
local notation "E" => Grid.excess x P.P
variable {R : d.Region} {p q : Fin P.children.card} {r : HeadTripod.Rows C}

/-- A direction reaching a child of its source's parent must land there
directly. A strict ancestor would also contain the opposite endpoint. -/
theorem tested_direct (hR : P.P ∈ R.children) (src : testedSource C R r)
    (seen : (𝕄).sees G p q r) : destination C r = P.P := by
  obtain ⟨v,_,_,pos⟩ := seen.1
  obtain ⟨i,_,hit⟩ := reached_of_positive hn C L hc ht (T:=T) 𝕣 P r (P.kid v) pos
  have sub := cellOf_sub hn C (siteWeights C L hc ht (T:=T) 𝕣) r.1 r.2 i
  rw [hit] at sub
  by_contra ne
  have lt : P.P ⊂ destination C r := Finset.ssubset_iff_subset_ne.mpr ⟨sub,Ne.symm ne⟩
  obtain ⟨u,hu⟩ := ((adjOf C r.1).parent.mem_children.mp (source_mem C r)).1.nonempty
  obtain ⟨V,hV,uv⟩ := R.children_cover (src hu)
  have sv := above_child d hn R hR hV (sideOf_mem hn (adjOf C r.1) r.2) lt
  exact disjoint_left.mp (sideOf_disjoint (adjOf C r.1) r.2) (sv uv) hu

theorem tested_price (hR : P.P ∈ R.children) (src : testedSource C R r)
    (seen : (𝕄).sees G p q r) :
    ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ r.1) = arrival hc d.u P.P := by
  have hd := tested_direct hn C L hc ht P hR src seen
  have mem := destination_mem C r
  rw [hd] at mem
  exact (paid_price C 𝔼 hc ht (T:=T) r.1).trans (child_info hc _ mem).2.symm

variable (K : Piece (n+1) → Prop)

theorem tested_flexible (hR : P.P ∈ R.children) (src : testedSource C R r)
    (seen : (𝕄).sees G p q r) :
    r ∈ flexDirs hn C 𝕗 𝕣 (aboveKeep K P.P) P.P P p q := by
  have ha := direct_active (T:=T) (hx:=hx) hn C hc ht 𝕣 P K r
    (tested_direct hn C L hc ht P hR src seen)
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,?_⟩
  apply (HeadTripod.observed_flag (T:=T) hn C 𝔼 hc ht 𝕣 K P p q r).mp
  let O := HeadTripod.observed (T:=T) hn C 𝔼 hc ht 𝕣 K P
  obtain ⟨⟨v,_,hv,hv'⟩,⟨w,_,hw,hw'⟩⟩ := seen
  rw [Sym2.eq_swap] at hw
  exact ⟨O.side_pos G ha hv (hv'.trans_le (wall_share hn C L hc ht (T:=T) 𝕣 P r _)),
    O.side_pos G ha hw (hw'.trans_le (wall_share hn C L hc ht (T:=T) 𝕣 P r _))⟩

/-- Each admissible cut gets one common split and only two original
parent prices. In particular the quantifier on the split is inside
the quantifier on the cut. -/
def commonAt : Prop :=
  ∀ A, HeadTripod.Witness.admissible (d:=d) hn 𝕣 K P.P A →
    ∃ p q, (G).Adj p q ∧
      ∃ i ∈ flexDirs hn C 𝕗 𝕣 K P.P P p q, ∃ j ∈ flexDirs hn C 𝕗 𝕣 K P.P P p q,
      i ≠ j ∧ source C i ⊆ A ∧ source C j ⊆ (P.P ∪ A)ᶜ ∧
      destination C i = P.P ∧ destination C j = P.P ∧
      ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ i.1) = arrival hc d.u P.P ∧
      ((C.fullPrescription T).links 𝔼 hc ht).s (Fin.castAdd _ j.1) = arrival hc d.u P.P

theorem commonAt_of_tested (hr : 𝕣 ∉ P.P) (h : testedWall hn C L hc ht (T:=T) P) :
    commonAt (T:=T) (hx:=hx) hn C hc ht P (aboveKeep K P.P) := by
  obtain ⟨B,hB⟩ := parent_region P hc hr
  intro A ha
  have original : originalCut P A := by
    refine ⟨ha.1,fun U hu => ha.2.2 U ?_⟩
    apply (mem_ofBands d hn).mpr
    by_cases e : U = univ
    · exact .inr (.inl e)
    exact .inl (Bands.node_level hu e)
  obtain ⟨i,_,j,_,ti,tj,si,sj,p,q,adj,vi,vj⟩ := h B hB A original
  have diff : i ≠ j := by
    intro he
    rw [← he] at sj
    obtain ⟨u,hu⟩ := ((adjOf C i.1).parent.mem_children.mp (source_mem C i)).1.nonempty
    exact (mem_compl.mp (sj hu)) (mem_union_right _ (si hu))
  exact ⟨p,q,adj,i,tested_flexible hn C L hc ht P K hB ti vi,
    j,tested_flexible hn C L hc ht P K hB tj vj,diff,si,sj,
    tested_direct hn C L hc ht P hB ti vi,tested_direct hn C L hc ht P hB tj vj,
    tested_price hn C L hc ht P hB ti vi,tested_price hn C L hc ht P hB tj vj⟩

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.commonAt_of_tested

namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins HeadPole Column
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    {T K₀ : Finset (Label (n+1))}
    (hn : 0 < n+1) (C : ChildTrees d) (L : d.Schedules hx)
    (hc : IsMetric c) (ht : IsKruskal (-c) K₀)
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge d hx

def ruleTwoRange (P : d.Region) : Prop :=
  𝕣 ∉ P.P ∧ P.P ∉ L.removals ∧ (y:ℝ) < Grid.excess x P.P ∧ Grid.excess x P.P < 2 ∧
    (0.4 ≤ Grid.excess x P.P ∨ (site_lossCell hn C L hc ht (T:=T) 𝕣 P).large.card = 3)

def pairOnCut : RetRule (n+1) := fun K U =>
  ∃ P : d.Region, P.P = U ∧ ruleTwoRange (T:=T) hn C L hc ht P ∧
    commonAt (T:=T) (hx:=hx) hn C hc ht P K

variable (enable : RetRule (n+1)) (pick : (Piece (n+1) → Prop) → (P : d.Region) →
    Fin P.children.card → Fin P.children.card → Prop) (z : ℝ)
local notation "Rule" => HeadTripod.Witness.rule (T:=T) hn C 𝔼 hc ht 𝕣 enable
  (pairOnCut (T:=T) hn C L hc ht) pick
variable (P : d.Region)

theorem tested_kept (active : ∀ K, enable K P.P) (on : ruleTwoRange (T:=T) hn C L hc ht P)
    (hw : testedWall hn C L hc ht (T:=T) P) : procKeep x 𝕣 Rule z P.P := by
  by_contra hd
  have bad := HeadTripod.Witness.failure (T:=T) hn C 𝔼 hc ht 𝕣 P enable
    (pairOnCut (T:=T) hn C L hc ht) pick z on.1 hd
  exact bad (.inr (.inl ⟨active _,P,rfl,on,commonAt_of_tested hn C L hc ht P _ on.1 hw⟩))

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.tested_kept
