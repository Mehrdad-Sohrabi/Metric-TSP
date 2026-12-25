import Reservations.ProposalObstructions
import Reservations.ProposalFlex
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# What remains at an unlisted positive low charge
Rule (i) or (iii) is triggered on the actual normalized matrix.
No external keep predicate or witness selection is assumed.
-/
noncomputable section
namespace Reservations.Review.Initial.Access
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4100000
set_option maxRecDepth 6800
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
local notation "𝕄" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en
local notation "δ" => perRegion hc hx C ht en m a


local notation "𝔹" => selectedList hc hx C ht en m a
local notation "𝕁" => residual hc hx C ht en m a (𝔹)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "E" => Grid.excess x P.P
local notation "D" => 𝕄 P
local notation "G" => edgeGraph (C.tree P)


def Overloaded : Prop := ∃ p q, (G).Adj p q ∧ 1 + E < (D).splitMass G p q

def PairWall : Prop :=
  ∃ v w q, v ≠ w ∧ (D).large = {v,w} ∧ (G).Adj v q ∧
    ((G).deleteEdges {s(v,q)}).Reachable q w ∧ E < (D).splitMass G v q ∧
    ∀ I, Admissible.Side x P.P 𝕣 I →
      (∀ A ∈ (𝔇).nodes, Disjoint A P.P → A ⊆ I ∨ A ⊆ (P.P ∪ I)ᶜ) →
      ¬ HeadTripod.Witness.shortfall (x:=x) P.P
        (flexAmount 𝕟 C 𝕃 hc ht (T:=K₀) en P v q) I

theorem unsplit (h : ¬ Overloaded hc hx C ht en P) :
    (D).NoSplit (G) := by
  intro p q hp
  have eq := actual_excess 𝕟 C 𝕃 hc ht (T:=K₀) en P
  rw [eq]
  exact le_of_not_gt fun h' => h ⟨p,q,hp,h'⟩

theorem no_witness (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) (he : E ≤ (y:ℝ))
    (off : P ∉ (𝔹).regions) (no : (D).NoSplit (G)) :
    PairWall hc hx C ht en P := by
  have hu := ((force_small hc hx C ht en m a P ha h hr he).2 no).1
  have hd := h.trans_le (residual_le hc hx C ht en m a (𝔹) P)
  obtain ⟨v,w,hvw,hl⟩ := positive_pair 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr hu ha hd no
  have hc' := HeadTripod.child_connected C P
  obtain ⟨q,hq,hqw⟩ := HeadTripod.first_edge (hc' v w) hvw
  refine ⟨v,w,q,hvw,hl,hq,hqw,?_,?_⟩
  · have eq := actual_excess 𝕟 C 𝕃 hc ht (T:=K₀) en P
    obtain ⟨gap,_⟩ := outstanding 𝕟 C 𝕃 hc ht (T:=K₀) en m a P hr hu ha hd
    have hy : HeadTripod.Cell.relief (D).e = 0 := by
      unfold HeadTripod.Cell.relief
      rw [ite_eq_right (fun h' => by linarith only [h'.1,eq,hu])]
    have hnn := (parent_excess_nn P hx).trans eq.ge
    have hj : ∀ u ∈ (D).rem, 0 ≤ HeadTripod.poleFee P u :=
      fun u _ => HeadTripod.poleFee_nn P hx u
    have hl' := (D).eligible_of_gap hc' no hnn hvw (by rw [hl]; ext; simp) (HeadTripod.poleFee P) hj
      (by rw [hy,eq]; linarith only [gap])
    exact eq.ge.trans_lt ((D).forced_flex hvw (by rw [hl]; ext; simp) (HeadTripod.poleFee P) hj hnn hl'
      (.refl _) hqw)
  intro I hi horig hs
  apply off
  apply (selected_iff hc hx C ht en m a P).mpr
  refine ⟨hd,hr,hu,no,v,w,I,hvw,hl,hi,horig,?_⟩
  have hh := lesser_covered 𝕟 C 𝕃 hc ht (T:=K₀) en P hvw hl (.refl _) hqw
  rcases hs with h₁|h₂
  · exact .inl ((hh _).trans_lt h₁)
  exact .inr ((hh _).trans_lt h₂)

theorem forced_retention (ha : ∀ U ∈ (𝕃).removals, 0 ≤ a U)
    (h : 0 < 𝕁 P) (hr : 𝕣 ∉ P.P) (he : E ≤ (y:ℝ))
    (off : P ∉ (𝔹).regions) :
    Overloaded hc hx C ht en P ∨ PairWall hc hx C ht en P := by
  by_cases h' : Overloaded hc hx C ht en P
  · exact .inl h'
  exact .inr (no_witness hc hx C ht en m a P ha h hr he off (unsplit hc hx C ht en P h'))

end Reservations.Review.Initial.Access
#print axioms Reservations.Review.Initial.Access.forced_retention
