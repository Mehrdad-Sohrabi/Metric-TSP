import Reservations.ProposalGate
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Numeric remainder of a witnessed small cell
Both full and assigned factors apply on the original measured
distribution. The bound uses the better of the two at the local
parameters and the worse of the two witness branches.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Finset TSPGap Exchange Trees
open scoped Classical
set_option maxHeartbeats 2700000

def correction (e : ℝ) : ℝ := if e ≤ 0.20 then 0.10 else 0.12

def guaranteed (e u T l t : ℝ) : ℝ :=
  min (max (t * factorI e u T) (t * fullI e u T (correction e) - Real.exp (-1)*l))
      (max (t * factorY e u T) (t * fullY e u T - Real.exp (-1)*l))

theorem guaranteed_bound {n : ℕ} {x : Vec (n+1)} {P I C U V : Shore (n+1)}
    {u : ℝ} (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))
    (hμ : IsMaxEntropyLimit μ)
    (G : Cell x (Fin.last n) P I U V) (A : Exposure x P I C U V u) :
    guaranteed (ex x P) u (reserve x P U V) (pairSum x P (I \ C)) (uncovered x P U V u) ≤
      expected hx μ P I C U V := by
  have hk : (ex x P ≤ 0.20 ∧ correction (ex x P) = 0.10) ∨ correction (ex x P) = 0.12 := by
    unfold correction
    split
    · rename_i h
      exact .inl ⟨h,rfl⟩
    exact .inr rfl
  obtain ⟨_,_,_,h⟩ := physical_factor hx μ hμ G A hk
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · exact (min_le_left _ _).trans (max_le h₁ (sub_le_iff_le_add.mpr h₂))
  exact (min_le_right _ _).trans (max_le h₁ (sub_le_iff_le_add.mpr h₂))

end Reservations.Exterior.Proposals.Small
namespace Reservations.Laminar.HeadSite.Access
open Finset TSPGap RecursiveTSP Bands Grid HeadTripod HeadT1 HeadPole Column Exterior.Proposals
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 6000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {T : Finset (Label (n+1))}
variable (hn : 0 < n+1) (C : ChildTrees d) {hx : x ∈ subtourLP (n+1)} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label (n+1))} (hK : IsKruskal (-c) K₀)
  (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ) (P : d.Region)
local notation "𝕣" => Fin.last n
local notation "𝕄" => site_lossCell hn C L hc hK (T:=T) 𝕣 P
local notation "ℛ" => restricted hn C L hc hK (T:=T) 𝕣 en P
local notation "E" => Grid.excess x P.P
local notation "F" => Child.distribution E
local notation "δ" => freeDebt hn C L hc hK (T:=T) P + activeDebt hn C L hc hK (T:=T) m en a P


local notation "D" => actual hn C L hc hK (T:=T) en P
local notation "𝕦" => width hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕝" => amount hn C L hc hK (T:=T) 𝕣 P (Cell.live D)
local notation "𝕥" => Small.uncovered x P.P
local notation "𝕋" => Small.reserve x P.P


open Exterior.Trees
def numeric (removed : Prop) (e a u T l t : ℝ) : ℝ :=
  max 0 (charge removed e a t - (K:ℝ)*Small.guaranteed e u T l t)

def unpaid (v w : Fin P.children.card) (I B : Piece (n+1)) :=
  headCoeff * numeric (P.P ∈ L.removals) E (a P.P) (𝕦 v w) (𝕋 (P.kid v) (P.kid w))
    (pairSum x P.P (I \ B)) (𝕥 (P.kid v) (P.kid w) (𝕦 v w))

theorem small_price (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hr : 𝕣 ∉ P.P) (he : E ≤ 0.24) (ha : ∀ U ∈ L.removals, 0 ≤ a U)
    (h : 0 < δ) (no : (D).NoSplit (edgeGraph (C.tree P)))
    {v w : Fin P.children.card} (hne : v ≠ w) (hpair : (D).large = {v,w})
    {I B : Piece (n+1)} (hi : Admissible.Side x P.P 𝕣 I)
    (original : ∀ A ∈ d.nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ)
    (hs : HeadTripod.Witness.shortfall (x:=x) P.P (fun A => 2*𝕝 v w A) I)
    (hB : B ∈ d.nodes) (hsub : P.P ⊆ B) (hL : pairSum x P.P (I \ B) ≤ 1.5*ex x I) :
    δ ≤ (K:ℝ)*headCoeff * expected hx μ P.P I B (P.kid v) (P.kid w) +
      unpaid hn C L hc hK (T:=T) en a P v w I B := by
  have heq : ex x P.P = E := by
    rw [Grid.excess,ite_eq_right (show P.P ≠ univ from fun h => hr (h ▸ mem_univ _))]
    exact rfl
  obtain ⟨hw,hg,price⟩ := measured_pair hn C L hc hK (T:=T) en m a P hr he ha h no hne hpair
  have g : Small.Cell x 𝕣 P.P I (P.kid v) (P.kid w) :=
    ⟨hr,hi,heq.le.trans he,(P.mem_children.mp (P.kid_mem v)).2,
      (P.mem_children.mp (P.kid_mem w)).2,(P.mem_children.mp (P.kid_mem v)).1.nonempty,
      (P.mem_children.mp (P.kid_mem w)).1.nonempty,HeadTripod.child_separation P v w hne⟩
  have wit := exposure hn C L hc hK (T:=T) 𝕣 P (D).live v w hne hi original hs hB hsub hL hw hg
  have k0 : 0 ≤ (K:ℝ) := by exact_mod_cast (show (0:ℚ) ≤ K by decide +kernel)
  have hg' := Small.guaranteed_bound hx μ hμ g wit
  rw [heq] at hg'
  have hm := mul_le_mul_of_nonneg_left hg' k0
  refine price.trans ?_
  rw [unpaid,numeric]
  rw [mul_comm (K:ℝ),mul_assoc headCoeff (K:ℝ),← mul_add]
  exact mul_le_mul_of_nonneg_left
    ((sub_le_iff_le_add'.mp (le_max_right _ _)).trans (add_le_add hm le_rfl)) head_nn

end Reservations.Laminar.HeadSite.Access
#print axioms Reservations.Laminar.HeadSite.Access.small_price
