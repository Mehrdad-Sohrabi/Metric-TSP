import Reservations.ProposalTodayCredit
import Reservations.ProposalTodaySimple
import Reservations.ProposalTodayGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Price of the automatically selected proposals after mixing

Every positive selected cell at the new fraction must be removed.
The only possible positive remainder of any such cell is charged to
the omitted witness mass of an assigned activation. This bound uses
the physical support of the removed cell and the actual list.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 850000
set_option maxRecDepth 8300
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕀" => enlarged C 𝕃 en m
local notation "𝕓" => mixedRate C 𝕃 en m a
local notation "𝔹" => selectedList hc hx C ht en (𝕀) (𝕓)
local notation "𝕁" => residual hc hx C ht en (𝕀) (𝕓) (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "ℓ" => lossAt hc hx C ht en (𝕀) (𝕓) P

variable (ok : Laminar.HeadSite.Access.FinalCredit C (provided (ProjectionBound.band c x s hs) hx) m en) (ha : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, a U ∈ Set.Icc (0:ℝ) 1)
  (choices : ∀ U ∈ ((provided (ProjectionBound.band c x s hs) hx)).removals, Small.Survivor.Choice (Grid.excess x U) (a U))

include ok ha choices in
theorem selected_payment (h : 0 < 𝕁 P) (on : P ∈ (𝔹).regions) :
    P.P ∈ (𝕃).removals ∧ Small.Survivor.assigned E (a P.P) ∧ 0 < ℓ ∧
      𝕁 P ≤ headCoeff * (1.26*ℓ) := by
  have ha' : ∀ U ∈ (𝕃).removals, 0 ≤ 𝕓 U :=
    fun U hU => (mixed_ok C 𝕃 en m a ok ha U hU).1
  have hm := selected_removed hc hx C ht en (𝕀) (𝕓) P ha' h on
  obtain ⟨u,r,t,fail,hp,hl,hi,hnum⟩ :=
    paid_geometry hc hx C ht en (𝕀) (𝕓) P ha' hm h on
  obtain ⟨he,_,hI⟩ := removed_positive hc hx C ht en (𝕀) (𝕓) P h hm
  have inc := enlarged_income C 𝕃 en m (U:=P.P) (u:=u) hI he fail.2.2.2.1 hi
  change Small.Survivor.obstruction E u r
    (Small.Survivor.fraction E (a P.P) (m P.P) (𝕀 P.P)) at fail
  have q := Small.Survivor.fraction_price (m:=m P.P) (I:=𝕀 P.P)
    (b:=a P.P) (e:=E) (u:=u) (T:=r) (F:=Child.distribution E) (t:=t) (L:=ℓ)
    (choices P.P hm) (ha P.P hm).1 fail
    (enlarged_lo C 𝕃 en m ok hm) inc hp.le hl (F_le E)
  have price := hnum.trans (mul_le_mul_of_nonneg_left q head_nn)
  have pos := pos_of_mul_pos_right (h.trans_le price) head_nn
  by_cases h' : Small.Survivor.assigned E (a P.P)
  · rw [Small.Survivor.omitted,ite_eq_left h'] at price pos
    exact ⟨hm,h',pos_of_mul_pos_right pos (by norm_num),price⟩
  rw [Small.Survivor.omitted,ite_eq_right h'] at pos
  exact (lt_irrefl _ pos).elim


end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.selected_payment
