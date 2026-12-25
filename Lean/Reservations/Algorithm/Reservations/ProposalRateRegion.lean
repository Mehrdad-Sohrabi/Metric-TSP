import Reservations.ProposalRates
import Reservations.SiteProposalDebt
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Simultaneous lower and upper bounds on the actual proposal scores -/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Trees.Conditioned Trees.Count
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 4600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {S : Finset d.Region}
  {U V I : d.Region → Shore (n+1)} (hx : x ∈ subtourLP (n+1))
  (μ : TreeDist n (internal x))

theorem from_nonroot {A : Shore (n+1)} (h : Fin.last n ∉ A) : ∃ P, up P = A := by
  refine ⟨univ.filter fun v => v.castSucc ∈ A,?_⟩
  ext v
  induction v using Fin.lastCases with
  | last => exact iff_of_false (away_last _) h
  | cast v =>
    constructor
    · intro hv
      obtain ⟨w,hw,he⟩ := mem_image.mp hv
      rw [← he]
      exact (mem_filter.mp hw).2
    intro hv
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩

theorem pull_sub {A B : Shore n} (h : up A ⊆ up B) : A ⊆ B := by
  intro a ha
  obtain ⟨b,hb,he⟩ := mem_image.mp (h (mem_image_of_mem _ ha))
  exact Fin.castSucc_injective _ he ▸ hb

theorem pull_apart {A B : Shore n} (h : Disjoint (up A) (up B)) : Disjoint A B :=
  disjoint_left.mpr fun _ ha hb => disjoint_left.mp h (mem_image_of_mem _ ha) (mem_image_of_mem _ hb)

theorem original_rates (hμ : IsMaxEntropyLimit μ) {D J A B : Shore (n+1)}
    (hr : Fin.last n ∉ D) (side : Admissible.Side x D (Fin.last n) J)
    (small : ex x D ≤ 0.4) (hu : A ⊆ D) (hv : B ⊆ D) (hv' : Disjoint A B)
    (hU : A.Nonempty) (hV : B.Nonempty) (C : Shore (n+1)) :
    ∃ p q, Rates x D J C A B (expected hx μ D J C A B) p q := by
  obtain ⟨P,rfl⟩ := from_nonroot hr
  obtain ⟨I,rfl⟩ := from_nonroot side.root
  obtain ⟨U,rfl⟩ := from_nonroot (show Fin.last n ∉ A from fun h => hr (hu h))
  obtain ⟨V,rfl⟩ := from_nonroot (show Fin.last n ∉ B from fun h => hr (hv h))
  exact with_witness hx μ hμ (image_nonempty.mp (hU.mono hu)) (image_nonempty.mp side.ne)
    (pull_apart side.off) (pull_sub hu) (pull_sub hv) (pull_apart hv'.symm)
    (image_nonempty.mp hU) (image_nonempty.mp hV) side small C

theorem RegionList.rates (h : RegionList S U V I (Fin.last n)) (hμ : IsMaxEntropyLimit μ)
    {R : d.Region} (hR : R ∈ S) (small : ex x R.P ≤ 0.4) :
    ∃ p q, Rates x R.P (I R) (cap S I R) (U R) (V R) (score hx μ S U V I R) p q := by
  obtain ⟨hu,hv,hne⟩ := h.poles R hR
  exact original_rates hx μ hμ (h.free R hR) (h.witness R hR) small
    (R.mem_children.mp hu).2 (R.mem_children.mp hv).2 (R.children_disjoint hu hv hne)
    (R.mem_children.mp hu).1.nonempty (R.mem_children.mp hv).1.nonempty _

end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.RegionList.rates
