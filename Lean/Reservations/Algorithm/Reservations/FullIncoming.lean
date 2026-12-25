import Reservations.PrimaryFlow

/-! # Full rows are preserved when primaries are booked -/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
  {F : Offer n I P C} {H : Cells (Cities n) V}
  (D : Diagram F H) {x c : Edge n → ℝ} {s : I → ℝ} {z : ℝ}
  [Fintype P]

include D in
theorem Diagram.below (q : P) : q ≤ D.top := by
  induction q using (wellFounded_gt (α := P)).induction with
  | h q ih =>
    by_cases h : q = D.top
    · exact h.le
    obtain ⟨p,d,he⟩ := D.above q h
    have step : q < p := he ▸ H.near p d
    exact step.le.trans (ih p step)

namespace PrimaryFlow
variable [Fintype I] [DecidableEq I] [Fintype C] (A : PrimaryFlow F x c s)

omit [Fintype P] [Fintype C] [DecidableEq I] in
include D in
theorem inside {q : P} {d : Dir I} (hd : d ∈ F.owned q)
    {h t : Cities n} (ha : A.a d h t ≠ 0) : t ∈ H.node q := by
  obtain ⟨j,hs,he⟩ := A.prim d h t ha
  have hq := (mem_filter.mp hd).2
  unfold scope at hs
  cases hj : F.buy j with
  | extra e => simp [hj] at hs
  | auxiliary B => simp [hj] at hs
  | primary e l =>
    have eq : e = d := by simpa [hj] using hs
    subst e
    have hh := D.within d.1 (!d.2) _ (D.eligible j d.1 d.2 l hj).2
    rw [he] at hh
    rw [hq]
    exact hh

variable [∀ q, DecidableEq (V q)] (S : ∀ q, Finset (Test (V q)))

theorem preserved (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (q : P) (X : ↥(S q)) (ok : X.val.Valid (D.adj q)) (full : X.val.wallSize = 0) :
    2 ≤ (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) := by
  have all := Test.full_of_zero (D.connected q) ok.1 full
  obtain ⟨u,hu⟩ := ok.1.nonempty
  have eq : H.expand X.val.inside = H.node q := by
    refine Subset.antisymm H.expand_sub ?_
    intro a ha
    obtain ⟨d,hd⟩ := D.partition q ⟨u⟩ _ ha
    exact H.expand_iff.mpr ⟨d,all d,hd⟩
  have same : H.expand X.val.outside = H.node q :=
    Subset.antisymm H.expand_sub (eq ▸ H.expands ok.1.sub)
  have outside : Fin.last n ∉ H.node q :=
    fun h => (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) h)
  rw [start,booked_test (A.remnant hx hz) A.main,eq,same]
  exact completed_full hx F.root (scale hz) A.a A.vol A.u A.v (F.owned q)
    (H.point q) outside fun _ hi _ _ h => inside D A hi h

end PrimaryFlow
end Reservations.Purchase.Offer
