import Reservations.SiteWeakPayment

/-!
# Simultaneous high-site secondary claims and their physical contacts

The witness lies off the principal component. Every chosen assignment at this
site lies in it. The two contacts therefore have separate targets even if
their source is the same removed member.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 2000000
set_option maxRecDepth 6100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (rx : RationalData x)

def firstSecondary (i : Fin L.m) :=
  highSingle L i ∧ highSecond L i = false ∧ (L.step i).increase (L.site i) ≠ 0

def WitnessDirections (w : Fin L.m → ℝ) : Prop :=
  ∀ i, (firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i) →
      (L.localPlan (L.site i)).WitnessOffer (L.step i) (w i) ∧ (L.localPlan (L.site i)).sideCredit (L.step i) / 2 ≤ w i) ∧
    (¬ (firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i)) → w i = 0)

def SecondaryPaid (w : Fin L.m → ℝ) : Prop :=
  ∀ i, firstSecondary L i →
    highZeroExtra L rx i ≤ highSurplus L rx i + (gamma:ℝ)*w i ∧
    highAssignedExtra L rx i + (gamma:ℝ)*y/2 ≤ highSurplus L rx i + (gamma:ℝ)*w i

theorem secondary_ready : ∃ w, WitnessDirections L w ∧ SecondaryPaid L rx w := by
  have single (i : Fin L.m) : ∃ p : ℝ,
      ((firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i)) →
        (L.localPlan (L.site i)).WitnessOffer (L.step i) p ∧ (L.localPlan (L.site i)).sideCredit (L.step i) / 2 ≤ p) ∧
      (¬ (firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i)) → p = 0) ∧
      (firstSecondary L i →
        highZeroExtra L rx i ≤ highSurplus L rx i + (gamma:ℝ)*p ∧
        highAssignedExtra L rx i + (gamma:ℝ)*y/2 ≤ highSurplus L rx i + (gamma:ℝ)*p) := by
    by_cases h : firstSecondary L i
    · obtain ⟨p,hp,hz,hpay⟩ := (L.localPlan _).secondary_direct hx (L.in_plan i) h.1.1 h.2.2
      refine ⟨p,fun h => hp h.2,fun hn => hz (fun he => hn ⟨h,he⟩),fun _ => ?_⟩
      have hb : 0.640 + componentFees L i ≤ siteY L L.sideCredit i + (gamma:ℝ)*p := hpay
      have hu : highOutstanding L rx i = 0 := by simp [highOutstanding,highAdditional,h.2.1]
      obtain ⟨h0,h1,_⟩ := first_secondary_claim L rx i h.1 h.2.1
      rw [highSurplus,hu]
      constructor <;> linarith only [hb,h0,h1,Paths.Global.improvement_nn L i]
    exact ⟨0,fun he => (h he.1).elim,fun _ => rfl,fun he => (h he).elim⟩
  choose w hw using single
  exact ⟨w,fun i => ⟨(hw i).1,(hw i).2.1⟩,fun i => (hw i).2.2⟩

theorem first_principal {i : Fin L.m} (hh : highSingle L i) (hs : highSecond L i = false)
    {U V : Piece (n+1)} (hv : withLargeTarget L i U V) : V ∈ (L.step i).C := by
  have hc : (L.localPlan (L.site i)).highPositive (L.step i) ⊆ (L.step i).C := by
    by_contra hn
    have he : highSecond L i = true := decide_eq_true hn
    exact Bool.false_ne_true (hs.symm.trans he)
  refine hc ?_
  rw [withLargeTarget] at hv
  split at hv
  · exact hv.1
  rw [assignmentTarget,ite_eq_left hh] at hv
  exact (mem_filter.mp hv.2).1

theorem secondary_separated {w : Fin L.m → ℝ} (hw : WitnessDirections L w)
    {i : Fin L.m} (hp : 0 < w i) :
    ∃ (A : Adjacency D) (a : Label (n+1) → ℝ),
      A.parent = L.site i ∧ A.U ∈ (L.step i).ends ∧ A.V ∈ (L.localPlan (L.site i)).final ∧
      A.V ∉ (L.step i).C ∧ ¬ A.accept L ∧ ExactDirection A (w i) a ∧
      ∀ U V, withLargeTarget L i U V → V ∈ (L.step i).C ∧ V ≠ A.V := by
  have hn : firstSecondary L i ∧ (L.localPlan (L.site i)).needsWitness (L.step i) := by
    by_contra h
    exact hp.ne ((hw i).2 h).symm
  rcases ((hw i).1 hn).1 with h|⟨A,a,hA,hu,hv,hf,_,_,_,hd⟩
  · exact (hp.ne h.1.symm).elim
  have hnc := (mem_sdiff.mp hv).2
  refine ⟨A,a,hA,hu,hf,hnc,?_,hd,fun U V h => ?_⟩
  · intro ha
    apply disjoint_left.mp ha (show A.U ∈ A.endpoints from mem_insert_self _ _)
    exact L.removed_of_step (L.in_plan i) hu
  have hc := first_principal L hn.1.1 hn.1.2.1 h
  exact ⟨hc,fun he => hnc (he ▸ hc)⟩

end Reservations.Assembly
