import Reservations.SitePaper
import Reservations.HeadDrop
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Supplementary masses at a removed child
Volumes are defined on actual paid edges of the chosen tree of the
parent, before multiplying by its price. A direction between two
removed children is incoming at its target and is counted only there.
-/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap RecursiveTSP Finset Classical Grid Bands
set_option maxHeartbeats 3400000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} (C : ChildTrees d)
  {hx : x ∈ subtourLP n} (L : d.Schedules hx) (R : d.Region) (U : Piece n)

def volume (A : Adjacency d) := min 1 (A.parent.link A.U A.V)

theorem volume_nn (hx : x ∈ subtourLP n) (A : Adjacency d) : 0 ≤ volume A :=
  le_min zero_le_one (A.parent.link_nn hx _ _)

def edgeCredit (A : Adjacency d) (side : Piece n → Prop) :=
  (if A.U = U ∧ side A.V then volume A else 0) +
  (if A.V = U ∧ side A.U then volume A else 0)

def incomingCredit := ∑ e : ↥(C.tree R), edgeCredit U (C.adj R e) (fun _ => True)

def outgoingCredit := ∑ e : ↥(C.tree R), edgeCredit U (C.adj R e)
    (fun V => V ∈ (L.localPlan R).final)

theorem edge_nn (hx : x ∈ subtourLP n) (A : Adjacency d) (side : Piece n → Prop) :
    0 ≤ edgeCredit U A side := by
  unfold edgeCredit
  exact add_nonneg (by split; exacts [volume_nn hx _,le_rfl])
    (by split; exacts [volume_nn hx _,le_rfl])

theorem incoming_nn (hx : x ∈ subtourLP n) : 0 ≤ incomingCredit C R U :=
  sum_nonneg fun _ _ => edge_nn U hx _ _

theorem outgoing_nn : 0 ≤ outgoingCredit C L R U :=
  sum_nonneg fun _ _ => edge_nn U hx _ _

section Assignments
variable {ι : Type*} (S : Finset ι) (pick : ι → ↥(C.tree R)) (V : ι → Piece n)
    (m : ι → ℝ) (inj : Set.InjOn pick S)
    (hEnds : ∀ i ∈ S, ((C.adj R (pick i)).U = U ∧ (C.adj R (pick i)).V = V i) ∨
      ((C.adj R (pick i)).V = U ∧ (C.adj R (pick i)).U = V i))
    (hOne : ∀ i ∈ S, m i ≤ 1) (hLink : ∀ i ∈ S, m i ≤ R.link U (V i))

include inj hEnds hOne hLink in
theorem credit_le (hx : x ∈ subtourLP n) (side : Piece n → Prop)
    (hp : ∀ i ∈ S, side (V i)) :
    ∑ i ∈ S, m i ≤ ∑ e : ↥(C.tree R), edgeCredit U (C.adj R e) side := by
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ (S.image pick))
    (fun e _ _ => edge_nn U hx _ _))
  rw [sum_image inj]
  refine sum_le_sum fun i hi => ?_
  have h := le_min (hOne i hi) (hLink i hi)
  have hn := volume_nn hx (C.adj R (pick i))
  unfold edgeCredit
  rcases hEnds i hi with ⟨hu,hv⟩|⟨hu,hv⟩
  · rw [ite_eq_left ⟨hu,hv.symm ▸ hp i hi⟩]
    refine le_add_of_le_of_nonneg ?_ (by split; exacts [hn,le_rfl])
    unfold volume
    rw [hu,hv]
    exact h
  · rw [ite_eq_left (show (C.adj R (pick i)).V = U ∧ side (C.adj R (pick i)).U from
      ⟨hu,hv.symm ▸ hp i hi⟩)]
    refine le_add_of_nonneg_of_le (by split; exacts [hn,le_rfl]) ?_
    unfold volume
    rw [hu,hv,Region.link_symm]
    exact h
end Assignments

theorem incoming_le (hx : x ∈ subtourLP n) (R : d.Region) (U : Piece n)
    {ι : Type*} (S : Finset ι) (pick : ι → ↥(C.tree R)) (V : ι → Piece n)
    (m : ι → ℝ) (inj : Set.InjOn pick S)
    (hEnds : ∀ i ∈ S, ((C.adj R (pick i)).U = U ∧ (C.adj R (pick i)).V = V i) ∨
      ((C.adj R (pick i)).V = U ∧ (C.adj R (pick i)).U = V i))
    (hOne : ∀ i ∈ S, m i ≤ 1) (hLink : ∀ i ∈ S, m i ≤ R.link U (V i)) :
    ∑ i ∈ S, m i ≤ incomingCredit C R U :=
  credit_le C R U S pick V m inj hEnds hOne hLink hx (fun _ => True) (fun _ _ => trivial)

theorem outgoing_le {ι : Type*} (S : Finset ι) (pick : ι → ↥(C.tree R)) (V : ι → Piece n)
    (m : ι → ℝ) (inj : Set.InjOn pick S)
    (hEnds : ∀ i ∈ S, ((C.adj R (pick i)).U = U ∧ (C.adj R (pick i)).V = V i) ∨
      ((C.adj R (pick i)).V = U ∧ (C.adj R (pick i)).U = V i))
    (hOne : ∀ i ∈ S, m i ≤ 1) (hLink : ∀ i ∈ S, m i ≤ R.link U (V i))
    (hFinal : ∀ i ∈ S, V i ∈ (L.localPlan R).final) :
    ∑ i ∈ S, m i ≤ outgoingCredit C L R U :=
  credit_le C R U S pick V m inj hEnds hOne hLink hx _ hFinal

end Reservations.Laminar.HeadSite
#print axioms Reservations.Laminar.HeadSite.incoming_le
#print axioms Reservations.Laminar.HeadSite.outgoing_le
