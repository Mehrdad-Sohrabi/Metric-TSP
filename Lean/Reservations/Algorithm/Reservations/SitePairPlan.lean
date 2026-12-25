import Reservations.SitePairCompletion
import Reservations.SitePairQuota
import Reservations.SiteEnabled
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A single covering for assignments, farthest contacts and the mate directions
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {a : Fin L.m → ℝ}
  {C : ChildTrees D} {rx : RationalData x} {p : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w
open SiteRequests.Selection

theorem pair_only_one {H : (𝒵).Selection} (ha : H.CompatibleFar a)
    (hl : LargeDirections L rx l) (hw : WitnessDirections L w)
    {i : Fin L.m} (hi : upperPair L rx i) : (farPlan ha).onlyOne i := by
  have hn : ¬usesLarge L rx i := fun h => Bool.false_ne_true (hi.2.1.symm.trans h.2.1)
  have hw0 := (hw i).2 (fun h => h.1.2.2 hi.2.2.2.1)
  have hl0 := H.outgoing_zero i _ ((high_small_pool p q t l w hi.1).2.1.trans
    ((hl i).2 hn)) hw0
  let P := farPlan ha
  have one (j) (he : P.owner j = i) : ¬P.extra j ∧ P.source j = smallerEnd L i := by
    cases j with
    | inr k =>
      change k.val = i at he
      exact ⟨fun h => h,congrArg (smallerEnd L) he⟩
    | inl k =>
      change k.1 = i at he
      have hs := H.plan.removed k
      change H.plan.source k ∈ (L.step k.1).ends at hs
      rw [he,(high_pair L i hi.1).ends] at hs
      refine ⟨?_,?_⟩
      · have hw' : (𝒵).witness k.1 = 0 := by rw [he]; exact hw0
        rcases k with ⟨j,⟨_|U,h⟩⟩
        · exact fun _ => (show 0 < (𝒵).witness j from h).ne hw'.symm
        exact Option.some_ne_none _
      rcases mem_insert.mp hs with hs|hs
      · exact hs
      have hh := H.prescribed_pos k
      rw [he,mem_singleton.mp hs,hl0] at hh
      exact (lt_irrefl _ hh).elim
  intro j k hj hk
  exact P.regular j k (one j hj).1 (one k hk).1 (hj.trans hk.symm)
    ((one j hj).2.trans (one k hk).2.symm)

theorem pair_covered_of_mates {H : (𝒵).Selection} (ha : H.CompatibleFar a)
    (hl : LargeDirections L rx l) (hw : WitnessDirections L w)
    (hm : ∀ k, (farPlan ha).onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) :
    pairCovered L rx C := by
  intro i hi
  obtain ⟨e,he,hmap⟩ := hm i (pair_only_one ha hl hw hi)
  let a : ↥(C.tree (L.site i)) := ⟨e,he⟩
  let A := C.adj (L.site i) a
  have ha' : s(A.U,A.V) = s((L.step i).U,(L.step i).V) :=
    (congrArg (Sym2.map (L.site i).childAt) (C.ends_mk (L.site i) a)).trans hmap
  have hmass : lowAllMass A = (L.site i).link (L.step i).U (L.step i).V := by
    rw [allMass_link]
    rcases Sym2.eq_iff.mp ha' with ⟨hu,hv⟩|⟨hu,hv⟩
    · rw [hu,hv]
      rfl
    rw [hu,hv,Bands.Region.link_symm]
    rfl
  refine ⟨a,ha'.trans ?_,le_min (pairPortion_bounds L rx i _).2
    ((pairPortion_link L rx i).trans_eq hmass.symm)⟩
  unfold smallerEnd largerEnd
  split
  · rfl
  exact Sym2.eq_swap

theorem reverse_pair_cover (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : LargeDirections L rx l)
    (hw : WitnessDirections L w) (F : Grid.Blocks L) :
    ∃ (a : Fin L.m → ℝ) (H : (𝒵).Selection) (C : ChildTrees D),
      FarDirections L a ∧ H.Additional C (farPortion L a) ∧ pairCovered L rx C ∧
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j) := by
  obtain ⟨H⟩ := funded_selection full hp hq ht hl hw
  obtain ⟨a,ha⟩ := far_directions L full
  have hh := far_compatible H ht hw ha
  obtain ⟨C,hr,hc,hm,⟨G⟩⟩ := (farPlan hh).reverse_mates F.optimized
  let E := originalPlacement hh G
  exact ⟨a,H,C,ha,far_additional hh G,pair_covered_of_mates hh hl hw hm,hr,hc,E,
    E.credited_valid,H.fixed_eq E,H.actual_portion E⟩

end Reservations.Assembly
