import Reservations.ProposalAssigned
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

/-!
# Physical proposal scores through the scalar factors before vertex enumeration
The witness inequalities distinguish the two sides that pay most of
the lesser shares. The observed rates are the conditional probabilities
of one and the same tree law.
-/
noncomputable section
namespace Reservations.Exterior.Proposals.Small
open Finset TSPGap Exchange Admissible Trees
open scoped Classical
set_option maxHeartbeats 3700000
set_option maxRecDepth 6600
variable {n : ℕ}

def reserve (x : Vec n) (P U V : Shore n) :=
  HeadPole.unused (outside x P U) + HeadPole.unused (outside x P V)

def fees (x : Vec n) (P U V : Shore n) :=
  HeadPole.extra (ex x P) (ex x U) (outside x P U) +
  HeadPole.extra (ex x P) (ex x V) (outside x P V)

def uncovered (x : Vec n) (P U V : Shore n) (u : ℝ) :=
  u - (reserve x P U V + fees x P U V) - ex x P

def witnessI (x : Vec n) (P I C U V : Shore n) (u : ℝ) :=
  u+(ex x P+ex x I)/4 ≤ pairSum x U I ∧
  u+(ex x P+ex x I)/4 ≤ pairSum x V I ∧
  u+(ex x P+ex x I)/4-pairSum x P (I \ C)/2 ≤ pairSum x U (I ∩ C) ∧
  u+(ex x P+ex x I)/4-pairSum x P (I \ C)/2 ≤ pairSum x V (I ∩ C)

def witnessY (x : Vec n) (P I U V : Shore n) (u : ℝ) :=
  u+(ex x P+ex x I+ex x (P ∪ I))/4 ≤ outside x (P ∪ I) U ∧
  u+(ex x P+ex x I+ex x (P ∪ I))/4 ≤ outside x (P ∪ I) V

structure Exposure (x : Vec n) (P I C U V : Shore n) (u : ℝ) : Prop where
  share : u ≤ 1/2
  positive : 0 < uncovered x P U V u
  leak : pairSum x P (I \ C) ≤ 1.5*ex x I
  split : witnessI x P I C U V u ∨ witnessY x P I U V u

variable {x : Vec n} {P I C U V : Shore n} {r : Fin n} {s u : ℝ}
  (hx : x ∈ subtourLP n) (G : Cell x r P I U V) {p q : Rate} (R : Rates x P I C U V s p q)
  (A : Exposure x P I C U V u)
local notation "e₀" => ex x P
local notation "T₀" => reserve x P U V
local notation "t₀" => uncovered x P U V u
local notation "L₀" => pairSum x P (I \ C)

theorem from_witness_I (h : witnessI x P I C U V u) (p q : Rate) :
    CaseI e₀ (ex x I) u L₀ (physical x P I C U p) (physical x P I C V q) :=
  ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem witnessI.full (h : witnessI x P I C U V u) :
    witnessI x P I univ U V u := by
  have hh : pairSum x P (I \ univ) = 0 := by simp [pairSum,show I \ univ = ∅ by ext; simp]
  unfold witnessI
  rw [hh,zero_div,sub_zero,inter_univ]
  exact ⟨h.1,h.2.1,h.1,h.2.1⟩

include G in
theorem from_witness_Y (h : witnessY x P I U V u) (C : Shore n) (p q : Rate) :
    CaseY e₀ (ex x I) (ex x (P ∪ I)) u (physical x P I C U p) (physical x P I C V q) := by
  constructor <;> dsimp only [physical,Pole.y]
  · rw [G.broke]; exact h.1
  rw [G.swap.broke]; exact h.2

include G hx A R in
theorem bounds (cp : p.capped) (cq : q.capped) {ξ : ℝ}
    (hk : (e₀ ≤ 0.20 ∧ ξ = 0.10) ∨ ξ = 0.12) :
    e₀ < u ∧ 0 ≤ T₀ ∧ T₀ < u-e₀ ∧
    ((t₀ * factorI e₀ u T₀ ≤ s ∧ t₀ * fullI e₀ u T₀ ξ ≤ s + Real.exp (-1)*L₀) ∨
    (t₀ * factorY e₀ u T₀ ≤ s ∧ t₀ * fullY e₀ u T₀ ≤ s + Real.exp (-1)*L₀)) := by
  have D := G.input hx R A.share A.positive A.leak
  have H := G.assigned hx R cp cq
  have hL : pairSum x P (I \ univ) = 0 := by simp [pairSum,show I \ univ = ∅ by ext; simp]
  have D' := G.input hx H A.share A.positive (by linarith only [hL,G.a0 hx])
  refine ⟨D.e_lt,total_nn (physical x P I C U p) (physical x P I C V q),D.T_bound,?_⟩
  rcases A.split with h|h
  · exact .inl ⟨((from_witness_I h p q).factor_bound D).trans (rates_term R),
      ((from_witness_I h.full p q).full_bound D' hL hk).trans (rates_term H)⟩
  exact .inr ⟨((from_witness_Y G h C p q).factor_bound D).trans (rates_term R),
    ((from_witness_Y G h univ p q).full_bound D' hL).trans (rates_term H)⟩

section Original
variable {n : ℕ} {x : Vec (n+1)} {P I C U V : Shore (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

theorem physical_factor (hμ : IsMaxEntropyLimit μ)
    (G : Cell x (Fin.last n) P I U V) (A : Exposure x P I C U V u)
    {ξ : ℝ} (hk : (ex x P ≤ 0.20 ∧ ξ = 0.10) ∨ ξ = 0.12) :
    let e := ex x P
    let T := reserve x P U V
    let δ := uncovered x P U V u
    let S := expected hx μ P I C U V
    let L := pairSum x P (I \ C)
    e < u ∧ 0 ≤ T ∧ T < u-e ∧
      ((δ * factorI e u T ≤ S ∧ δ * fullI e u T ξ ≤ S + Real.exp (-1)*L) ∨
       (δ * factorY e u T ≤ S ∧ δ * fullY e u T ≤ S + Real.exp (-1)*L)) := by
  obtain ⟨p,q,R,cp,cq⟩ := capped_original_rates hx μ hμ G.free G.side
    (G.cap.trans (by norm_num)) G.left G.right G.sep G.une G.vne C
  exact bounds hx G R A cp cq hk

end Original
end Reservations.Exterior.Proposals.Small
#print axioms Reservations.Exterior.Proposals.Small.physical_factor
