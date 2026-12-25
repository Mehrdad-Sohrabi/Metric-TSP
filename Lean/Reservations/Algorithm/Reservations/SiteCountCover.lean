import Reservations.SiteCountActual
import Reservations.SitePairPlan
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Chosen large directions for the count comparison and a shared covering

At a first-branch site in the narrow lower range with at most one
secondary component the count comparison uses a large assignment
only at a stopping member. The mate prescription is unchanged because
these additional assignments are strictly below the upper branch.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests Bands.Region.Schedule SiteRequests.Selection
set_option maxHeartbeats 3100000
set_option maxRecDepth 6500
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def countLarge (i : Fin L.m) := usesLarge L rx i ∨
  (countFirst L i ∧ (mateDifference x (L.step i) ≤ (L.trial i).z ∨ largerEnd L i = (L.step i).U))

theorem count_large_lower {i : Fin L.m} (h : countLarge L rx i) :
    highSingle L i ∧ highLower L rx i = true := by
  rcases h with h|h
  · exact ⟨h.1,h.2.1⟩
  exact ⟨h.1.1,count_lower L rx h.1.2.1⟩

def CountDirections (l : Fin L.m → ℝ) : Prop :=
  ∀ i, (countLarge L rx i →
    (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) (l i) ∧
    (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*l i) ∧
    (¬countLarge L rx i → l i = 0)

theorem count_directions : ∃ l, CountDirections L rx l := by
  have single (i : Fin L.m) : ∃ p : ℝ, (countLarge L rx i →
      (L.localPlan (L.site i)).LargeOffer (L.step i) (largerEnd L i) p ∧
      (gamma:ℝ)*(1-(L.trial i).z) ≤ highUnused L rx i + (gamma:ℝ)*p) ∧
      (¬countLarge L rx i → p = 0) := by
    by_cases h : countLarge L rx i
    · obtain ⟨hi,hl⟩ := count_large_lower L rx h
      obtain ⟨p,hp⟩ := large_pool_at L rx i hi hl
      exact ⟨p,fun _ => hp,fun he => (he h).elim⟩
    exact ⟨0,fun he => (h he).elim,fun _ => rfl⟩
  choose l hl using single
  exact ⟨l,hl⟩

def baseLarge (l : Fin L.m → ℝ) (i : Fin L.m) :=
  if usesLarge L rx i then l i else 0

theorem baseLarge_spec {l : Fin L.m → ℝ} (hl : CountDirections L rx l) :
    LargeDirections L rx (baseLarge L rx l) := by
  intro i
  constructor
  · intro h
    rw [baseLarge,ite_eq_left h]
    exact (hl i).1 (.inl h)
  intro h
  rw [baseLarge,ite_eq_right h]

theorem baseLarge_eq {l : Fin L.m → ℝ} (hl : CountDirections L rx l)
    {i : Fin L.m} (hn : ¬countFirst L i) : baseLarge L rx l i = l i := by
  rw [baseLarge]
  split
  · rfl
  next h => exact ((hl i).2 (fun h' => h (h'.resolve_right (fun ht => hn ht.1)))).symm

variable {L rx} {a : Fin L.m → ℝ} {C : ChildTrees D} {p r : Fin L.m → ℝ}
  {q : Fin L.m → Piece (n+1) → ℝ} {t l w : Fin L.m → ℝ}
local notation "𝒵" => fundedRequests L p q t l w

theorem prescribed_counted (full : ∀ R, (L.localPlan R).Full)
    (hr : MediumDirections L r) (hp : LowDirections L rx q) (ht : HighDirections L t)
    (hl : CountDirections L rx l)
    {i : Fin L.m} {U : Piece (n+1)} (hu : U ∈ (L.step i).ends)
    (hpos : 0 < withLargePool L r q t l i U) :
    ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
      ChosenAt L i U A ∧ ExactDirection A (withLargePool L r q t l i U) a := by
  rw [withLargePool] at hpos ⊢
  by_cases hh : highSingle L i ∧ U = largerEnd L i
  · rw [ite_eq_left hh] at hpos ⊢
    have hneed : countLarge L rx i := by
      by_contra hn
      exact hpos.ne ((hl i).2 hn).symm
    rcases ((hl i).1 hneed).1 with h|⟨v,hv,hrise,_,_,A,a,hA,hU,hV,hd⟩
    · exact (hpos.ne h.1.symm).elim
    refine ⟨A,a,⟨hA,hU.trans hh.2.symm,?_⟩,hd⟩
    rw [withLargeTarget,ite_eq_left hh,hV,hh.2]
    exact ⟨hv,hrise⟩
  rw [ite_eq_right hh] at hpos ⊢
  obtain ⟨A,a,hA,hd⟩ := prescribed_all full hr hp ht hu hpos
  refine ⟨A,a,⟨hA.1,hA.2.1,?_⟩,hd⟩
  rw [withLargeTarget,ite_eq_right hh]
  exact hA.2.2

theorem counted_selection (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) : Nonempty (fundedRequests L p q t l w).Selection := by
  let Z := fundedRequests L p q t l w
  have single (j : Z.Index) : ∃ A a, Z.correctFor j A ∧ ExactDirection A (Z.mass j) a := by
    rcases j with ⟨i,⟨k,h⟩⟩
    cases k with
    | none =>
      obtain ⟨A,a,ha,hu,hf,hc,_,hd,hv⟩ := secondary_separated L hw (i := i) h
      exact ⟨A,a,⟨ha,hu,hf,fun _ he => (by cases he),
        fun _ => ⟨hc,fun U V hv' => (hv U V hv').1⟩⟩,hd⟩
    | some U =>
      obtain ⟨A,a,⟨ha,hu,hv⟩,hd⟩ :=
        prescribed_counted full hp hq ht hl (i := i) (U := U) h.1 h.2
      refine ⟨A,a,⟨ha,hu.symm ▸ h.1,withLarge_final hv,?_,fun he => by cases he⟩,hd⟩
      intro V he
      have he' : U = V := Option.some.inj he
      subst V
      exact ⟨hu,hv⟩
  choose A a hh using single
  exact ⟨⟨A,a,fun j => (hh j).1,fun j => (hh j).2⟩⟩

theorem count_only_one {H : (𝒵).Selection} (ha : H.CompatibleFar a)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    {i : Fin L.m} (hi : upperPair L rx i) : (farPlan ha).onlyOne i := by
  have hn : ¬countLarge L rx i := fun h => Bool.false_ne_true
    (hi.2.1.symm.trans (count_large_lower L rx h).2)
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

theorem count_covered_of_mates {H : (𝒵).Selection} (ha : H.CompatibleFar a)
    (hl : CountDirections L rx l) (hw : WitnessDirections L w)
    (hm : ∀ k, (farPlan ha).onlyOne k → ∃ e ∈ C.tree (L.site k),
        Sym2.map (L.site k).childAt e = s((L.step k).U,(L.step k).V)) :
    pairCovered L rx C := by
  intro i hi
  obtain ⟨e,he,hmap⟩ := hm i (count_only_one ha hl hw hi)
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

theorem reverse_count_cover (full : ∀ R, (L.localPlan R).Full) (hp : MediumDirections L p)
    (hq : LowDirections L rx q) (ht : HighDirections L t) (hl : CountDirections L rx l)
    (hw : WitnessDirections L w) (F : Grid.Blocks L) :
    ∃ (a : Fin L.m → ℝ) (H : (𝒵).Selection) (C : ChildTrees D),
      FarDirections L a ∧ H.Additional C (farPortion L a) ∧ pairCovered L rx C ∧
      ReverseCover L C ∧ (∀ R, (F.optimized R).lift ⊆ C.tree R) ∧ ∃ E : H.plan.Placed C,
      (∀ e ∈ E.credited, CreditEdge C L e) ∧
      chargedAmount C L E.credited = atSites L (H.fixed E) ∧
      ∀ j, ExactDirection (E.paidAdj j) ((𝒵).mass j) (H.portion j) := by
  obtain ⟨H⟩ := counted_selection full hp hq ht hl hw
  obtain ⟨a,ha⟩ := far_directions L full
  have hh := far_compatible H ht hw ha
  obtain ⟨C,hr,hc,hm,⟨G⟩⟩ := (farPlan hh).reverse_mates F.optimized
  let E := originalPlacement hh G
  exact ⟨a,H,C,ha,far_additional hh G,count_covered_of_mates hh hl hw hm,hr,hc,E,
    E.credited_valid,H.fixed_eq E,H.actual_portion E⟩

end Reservations.Assembly
