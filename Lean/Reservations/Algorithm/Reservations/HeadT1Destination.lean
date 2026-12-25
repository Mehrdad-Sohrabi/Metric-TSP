import Reservations.HeadT1Continuation
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# A continuation is priced at its destination
Summing across all uncleared directions charges a given child at most
its exterior mass times F(min(e_parent, e_child)). Each link has at
most one direction through this parent and visits it at most once.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)
  (P : d.Region) (V : Finset (Fin n))

local notation "D" => cellOf hn C W j b
local notation "m" => Finset.card (sideOf (adjOf C j) b)
local notation "ℓ" => lost hn C L hc hK (T := T) W root j b

def viaChild : ℝ :=
  ∑ i ∈ range m, if (D i).val = P.P ∧ (D (i+1)).val = V then
    suffixMass m ℓ (i+1) else 0

local notation "𝔽" => ofBands d hn

def regionNode : (𝔽).Node := ⟨P.P,(mem_ofBands d hn).mpr (.inl ⟨_,P.upper⟩)⟩

theorem region_children (hv : V ∈ P.children) :
    ((𝔽).children (regionNode hn P)).Nonempty := by
  let A : (𝔽).Node := ⟨V,(mem_ofBands d hn).mpr (.inl ⟨_,(P.mem_children.mp hv).1⟩)⟩
  have lt : A < regionNode hn P := by
    apply (𝔽).lt_iff.mpr
    change V ⊂ P.P
    refine lt_of_le_of_ne (P.mem_children.mp hv).2 ?_
    intro h
    exact P.not_lower le_rfl (h ▸ (P.mem_children.mp hv).1)
  obtain ⟨U,hU,_⟩ := (𝔽).below_child lt
  exact ⟨U,hU⟩

include hx in
theorem chance_nn (hv : V ∈ P.children) :
    0 ≤ Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  refine HeadPole.F_nn (le_min (HeadPole.parent_excess_nn P hx) ?_)
  rw [HeadPole.child_excess_eq P hv]
  exact P.child_excess hx hv

theorem via_le (hcl : ¬ Cleared C root j) (hv : V ∈ P.children) :
    viaChild hn C L hc hK (T := T) W root j b P V ≤
      if ∃ i ∈ range m, D i = regionNode hn P then
        linkOut C L hc hK (T := T) j P.P V *
          Child.distribution (min (Grid.excess x P.P) (Grid.excess x V))
      else 0 := by
  unfold viaChild
  split
  · rename_i hex
    obtain ⟨i,hi,he⟩ := hex
    rw [sum_eq_single_of_mem i hi]
    · split
      · rename_i hit
        have h := continued_le hn C L hc hK (T := T) W root j b hcl i
        rwa [hit.1,hit.2] at h
      exact mul_nonneg (linkOut_nonneg C L hc hK j _ _) (chance_nn (hx := hx) P V hv)
    intro k _ hk
    refine ite_eq_right (fun hit => hk ?_)
    have hch : ((𝔽).children (D i)).Nonempty := by
      rw [he]
      exact region_children hn P V hv
    exact Family.freeSeq_inj hch ((Subtype.ext hit.1 : D k = regionNode hn P).trans he.symm)
  rename_i hn'
  exact le_of_eq (sum_eq_zero fun i hi =>
    ite_eq_right (fun hit => hn' ⟨i,hi,Subtype.ext hit.1⟩))

theorem via_link (hcl : ¬ Cleared C root j) (hv : V ∈ P.children) :
    (∑ side : Bool, viaChild hn C L hc hK (T := T) W root j side P V) ≤
      linkOut C L hc hK (T := T) j P.P V *
        Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  refine (sum_le_sum fun side _ => via_le hn C L hc hK W root j side P V hcl hv).trans ?_
  rw [Fintype.sum_bool]
  split
  · rename_i ht
    have hf : ¬ ∃ k ∈ range (sideOf (adjOf C j) false).card,
        cellOf hn C W j false k = regionNode hn P :=
      fun h => onChain_unique hn C W j (regionNode hn P) ⟨ht,h⟩
    rw [ite_eq_right hf,add_zero]
  rw [zero_add]
  split
  · exact le_rfl
  exact mul_nonneg (linkOut_nonneg C L hc hK j _ _) (chance_nn (hx := hx) P V hv)

/-- The unpriced sum of Q_D−L_D entering V from its original parent.
For each contributing direction this is a suffix of the very same
loss sequence as in reachedLoss_chain. -/
def continuing : ℝ :=
  ∑ a : Fin (Fintype.card C.Edge), if Cleared C root a then 0 else
    ∑ side : Bool, viaChild hn C L hc hK (T := T) W root a side P V

theorem continuing_le (hv : V ∈ P.children) :
    continuing hn C L hc hK (T := T) W root P V ≤
      P.outer V * Child.distribution (min (Grid.excess x P.P) (Grid.excess x V)) := by
  have hf := chance_nn (hx := hx) P V hv
  have h := sum_linkOut_le C L hc hK (T := T) P.P V
  rw [HeadTripod.outMass_outer P (P.mem_children.mp hv).2] at h
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h hf)
  rw [sum_mul]
  refine sum_le_sum fun a _ => ?_
  split
  · exact mul_nonneg (linkOut_nonneg C L hc hK a _ _) hf
  rename_i ha
  exact via_link hn C L hc hK W root a P V ha hv

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.continuing_le
