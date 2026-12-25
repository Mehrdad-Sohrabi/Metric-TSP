import Reservations.Run

/-!
# Telescoping through all levels

The interface for one region asks only for a feasible gain plus the
remaining potential. All ancestor and parity preconditions are then
established by the construction. The last step takes the cheapest of
seven actual tours.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D S R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}

def Advance (G : Edges n) (W : Finset (Label n)) (D : Finset (Shore n))
    (C : Shore n → Finset (Shore n)) (c x : Vec n)
    (φ : Finset (Shore n) → Edges n → ℝ) : Prop :=
  ∀ R ⊆ D, ∀ P ∈ R, (∀ Q ∈ R, Q.card ≤ P.card) →
    ∀ (M : Edges n) (V : Shore n → Position → Prop),
    (∀ U ∈ C P, Run.enough (count M (outer P U)) (V U)) →
    φ R M ≤ φ (R.erase P) M ∨
    ∃ U ∈ C P, ∃ z new, Offer G W P U c x (V U) z new ∧
      φ R M ≤ z + φ (R.erase P) (M + new)

theorem seven_progress (sites : Sites G W D C)
    {φ : Finset (Shore n) → Edges n → ℝ} (final : ∀ M, φ ∅ M = 0)
    (step : Advance G W D C c x φ)
    (run : Run G W S C) (sub : S ⊆ D) (rest : R ⊆ D) (dis : Disjoint S R)
    (order : ∀ P ∈ R, ∀ Q ∈ S, ¬ Q ⊂ P) :
    ∃ E ⊆ D, ∃ next : Run G W E C,
      run.earnings c x + φ R run.extras ≤ next.earnings c x := by
  induction R using Finset.strongInductionOn generalizing S with
  | _ R ih =>
    rcases R.eq_empty_or_nonempty with rfl|hr
    · exact ⟨S,sub,run,by rw [final,add_zero]⟩
    obtain ⟨P,hp,hmax⟩ := exists_max_image R Finset.card hr
    let V := fun U => available G S run.m (outer P U)
    have enough (U) (hu : U ∈ C P) : Run.enough (count run.extras (outer P U)) (V U) :=
      run.available_enough sites sub (rest hp) hu
    have rsub := (erase_subset P R).trans rest
    rcases step R rest P hp hmax run.extras V enough with pass | ⟨U,hu,z,new,hz,pay⟩
    · obtain ⟨E,he,next,hn⟩ := ih (R.erase P) (erase_ssubset hp) run sub rsub (dis.mono_right (erase_subset P R))
        (fun Q hq => order Q (mem_of_mem_erase hq))
      exact ⟨E,he,next,le_trans (add_le_add_right pass _) hn⟩
    have newP : P ∉ S := fun h => disjoint_left.mp dis h hp
    obtain ⟨mid,hm,hg⟩ := run.extend sites sub (rest hp) newP hu (order P hp) hz
    have dis' : Disjoint (insert P S) (R.erase P) := by
      refine disjoint_left.mpr fun Q hq hq' => ?_
      rcases mem_insert.mp hq with h|h
      · exact (mem_erase.mp hq').1 h
      · exact disjoint_left.mp dis h (mem_of_mem_erase hq')
    have ord (A) (ha : A ∈ R.erase P) (Q) (hq : Q ∈ insert P S) : ¬ Q ⊂ A := by
      rcases mem_insert.mp hq with rfl|hq
      · exact fun lt => (not_lt_of_ge (hmax A (mem_of_mem_erase ha))) (card_lt_card lt)
      · exact order A (mem_of_mem_erase ha) Q hq
    obtain ⟨E,he,next,hn⟩ := ih (R.erase P) (erase_ssubset hp) mid (insert_subset (rest hp) sub) rsub dis' ord
    rw [hm] at hn
    exact ⟨E,he,next,by linarith only [pay,hg,hn]⟩

theorem seven_tour (sites : Sites G W D C)
    {φ : Finset (Shore n) → Edges n → ℝ} (final : ∀ M, φ ∅ M = 0)
    (step : Advance G W D C c x φ)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - φ D 0 / 7) := by
  let a : Fin n := ⟨0,by omega⟩
  let start : Run G W ∅ C := ⟨fun _ => ∅,fun _ _ => ⟨0,0,s(a,a),false⟩,
    fun _ _ => 0,by simp,by simp,by simp,by simp⟩
  obtain ⟨E,he,run,paid⟩ := seven_progress sites final step start (empty_subset _)
    (Subset.refl D) (by simp) (by simp)
  have bound : φ D 0 ≤ run.earnings c x := by
    simpa only [Run.earnings,Run.extras,fresh,sum_empty,sum_const_zero,zero_add] using paid
  apply (run.tour sites he hn hc hx hg hl).mono
  linarith

end Reservations.Exterior.Exchange
