import Reservations.SiteJoint
import Reservations.ChildPathLedger

/-! # Simultaneous medium-site directions on the original labels

Distinct medium attachments cannot consume the same label. The source
is a removed child belonging to a unique step, and the target is a final
child of that region. Equal label sets up to orientation thus force equal
sites, even across different grid levels.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 1200000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {p : Fin L.m → ℝ}

def UsesMediumLink (L : D.Schedules hx) (i : Fin L.m) (A : Adjacency D) : Prop :=
  A.parent = L.site i ∧ A.U = smallerEnd L i ∧
  (L.localPlan (L.site i)).canAssign (L.step i) (smallerEnd L i) A.V

theorem medium_distinct (hc : IsMetric c) {i j : Fin L.m} {A B : Adjacency D}
    (ha : UsesMediumLink L i A) (hb : UsesMediumLink L j B)
    {e : Label (n+1)} (he : e ∈ A.labels) (hf : e ∈ B.labels) : i = j := by
  have ai : A.U ∈ (L.step i).ends := ha.2.1.symm ▸ (smallerEnd_spec L i).1
  have bj : B.U ∈ (L.step j).ends := hb.2.1.symm ▸ (smallerEnd_spec L j).1
  have hv : B.V ∈ (L.localPlan (L.site j)).final := (mem_filter.mp hb.2.2.1).1
  have hm : A.U ∈ B.endpoints := (A.same hc he hf) ▸
    (show A.U ∈ A.endpoints from mem_insert_self _ _)
  rcases mem_insert.mp hm with h|h
  · exact L.no_repeat ai (h.symm ▸ bj)
  have heq : A.U = B.V := mem_singleton.mp h
  exact (L.final_not_removed hv (L.removed_of_step (L.in_plan i) (heq ▸ ai))).elim

structure MediumFeasible (L : D.Schedules hx) (p : Fin L.m → ℝ)
    (a : Fin L.m → Label (n+1) → ℝ) : Prop where
  amount : ∀ i, (∑ e, a i e) = p i
  nonneg : ∀ i e, 0 ≤ a i e
  capacity : ∀ e, (∑ i, a i e) ≤ x e
  supported : ∀ i, a i = (fun _ => 0) ∨
    (isMedium L i ∧ ∃ A, UsesMediumLink L i A ∧ ExactDirection A (p i) (a i))

theorem MediumDirections.feasible (h : MediumDirections L p) (hc : IsMetric c) :
    ∃ a, MediumFeasible L p a := by
  have chooseAt (i : Fin L.m) :
      ∃ a : Label (n+1) → ℝ, (a = (fun _ => 0) ∧ p i = 0) ∨
        (isMedium L i ∧ ∃ A, UsesMediumLink L i A ∧ ExactDirection A (p i) a) := by
    by_cases hi : isMedium L i
    · rcases h.2 i hi with hn|⟨A,portion,hA,hu,hv,hp⟩
      · exact ⟨_,.inl ⟨rfl,hn.1⟩⟩
      exact ⟨portion,.inr ⟨hi,A,⟨hA,hu,hv⟩,hp⟩⟩
    · exact ⟨_,.inl ⟨rfl,h.1 i hi⟩⟩
  choose a ha using chooseAt
  have supported {i : Fin L.m} {e : Label (n+1)} (he : 0 < a i e) :
      ∃ A, UsesMediumLink L i A ∧ e ∈ A.labels ∧ a i e ≤ x e := by
    rcases ha i with ⟨hz,_⟩|⟨_,A,hA,hp⟩
    · rw [hz] at he
      exact (lt_irrefl _ he).elim
    exact ⟨A,hA,(hp.2.2.1 e he).1,(hp.2.1 e).2.2⟩
  refine ⟨a,?_,?_,?_,fun i => (ha i).imp And.left id⟩
  · intro i
    rcases ha i with ⟨hz,hp⟩|⟨_,_,_,hp⟩
    · simp [hz,hp]
    exact hp.1
  · intro i e
    rcases ha i with ⟨hz,_⟩|⟨_,_,_,hp⟩
    · rw [hz]
    exact (hp.2.1 e).1
  intro e
  by_cases he : ∃ i, 0 < a i e
  · obtain ⟨i,hi⟩ := he
    obtain ⟨A,hA,he',hle⟩ := supported hi
    have h : ∀ j ∈ univ.erase i, a j e ≤ 0 := by
      intro j hj
      by_contra! hp
      obtain ⟨B,hB,hf,_⟩ := supported hp
      exact (mem_erase.mp hj).1 (medium_distinct hc hB hA hf he')
    rw [← add_sum_erase _ _ (mem_univ i)]
    exact (add_le_of_nonpos_right (sum_nonpos h)).trans hle
  exact (sum_nonpos (fun i _ => not_lt.mp fun hp => he ⟨i,hp⟩)).trans (hx.1 e)

end Reservations.Assembly
