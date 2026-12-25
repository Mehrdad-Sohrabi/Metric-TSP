import Reservations.SiteExtraQuota
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Simultaneous realization of all low requests on the same covering (§12)
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1500000
set_option maxRecDepth 4100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ} {C : ChildTrees D} {rx : RationalData x}
  {p : Fin L.m → ℝ} {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem ExtraAttachments.pair_positive (A : ExtraAttachments L) {i : Fin L.m}
    {U : Piece (n+1)} (hh : 0 < A.pair rx i U) :
    (upperPair L rx i ∧ U = smallerEnd L i) ∨ 0 < A.mate i U := by
  by_cases h : upperPair L rx i ∧ U = smallerEnd L i
  · exact .inl h
  rw [pair,pairPortion,ite_eq_right h,zero_add] at hh
  exact .inr hh

theorem ExtraAttachments.Valid.covered {H : (𝒵).Selection} {A : ExtraAttachments L}
    (hA : A.Valid H) (ha : H.CompatibleFar a) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w)
    (hm : ∀ k, (hA.extended ha).onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) :
    pairFound L C (A.en rx) (A.pair rx) := by
  intro i h
  have ho : (hA.extended ha).onlyOne i := by
    by_cases hi : upperPair L rx i
    · exact hA.only_high ha hi.1 (count_only_one ha hl hw hi)
    apply hA.only_low ha
    exact h.imp (fun h => (A.pair_positive h).resolve_left (fun t => hi t.1))
      (fun h => (A.pair_positive h).resolve_left (fun t => hi t.1))
  obtain ⟨e,he,hmap⟩ := hm i ho
  let b : ↥(C.tree (L.site i)) := ⟨e,he⟩
  let B := C.adj (L.site i) b
  have hu : s(B.U,B.V) = s(L.U i,L.V i) :=
    (congrArg (Sym2.map (L.site i).childAt) (C.ends_mk (L.site i) b)).trans hmap
  have hmass : lowAllMass B = (L.site i).link (L.U i) (L.V i) := by
    rw [allMass_link]
    rcases Sym2.eq_iff.mp hu with ⟨hu,hv⟩|⟨hu,hv⟩
    · rw [hu,hv]; rfl
    rw [hu,hv,Bands.Region.link_symm]; rfl
  have hle (U) : A.pair rx i U ≤ min 1 (lowAllMass B) := by
    rw [hmass]; exact (hA.pair_le rx i U).2
  refine ⟨b,hu,hle _,hle _,?_,?_⟩
  · intro hp
    rcases A.pair_positive hp with ⟨hi,he⟩|hh
    · refine .inl ⟨hi,?_⟩
      have h : L.U i ≠ L.V i := (L.avail i).adj.ne
      unfold smallerEnd at he
      unfold largerEnd
      split
      · rfl
      next hh => exact (h (by rw [ite_eq_right hh] at he; exact he)).elim
    exact .inr (.inr ⟨rfl,hh⟩)
  intro hp
  rcases A.pair_positive hp with ⟨hi,he⟩|hh
  · refine .inl ⟨hi,?_⟩
    have h : L.V i ≠ L.U i := (L.avail i).adj.ne.symm
    unfold smallerEnd at he
    unfold largerEnd
    split
    next hh => exact (h (by rw [ite_eq_left hh] at he; exact he)).elim
    rfl
  exact .inr (.inl ⟨rfl,hh⟩)

theorem reverse_extra_cover (H : (𝒵).Selection) (ha : FarDirections L a)
    (ht : HighDirections L t) (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (A : ExtraAttachments L) (hA : A.Valid H) (F : Grid.Blocks L) :
    ∃ (C : ChildTrees D), H.LowAdditional C (A.far a) A.inc (A.en rx) (A.pair rx) ∧
      pairFound L C (A.en rx) (A.pair rx) ∧
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j) := by
  have hh := far_compatible H ht hw ha
  obtain ⟨C,hr,hc,hm,⟨G⟩⟩ := (hA.extended hh).reverse_mates F.optimized
  let E := originalPlacement hh (hA.restrict hh G)
  exact ⟨C,hA.additional hh rx G,hA.covered hh hl hw hm,hr,hc,E,
    E.credited_valid,H.fixed_eq E,H.actual_portion E⟩
end Reservations.Assembly
