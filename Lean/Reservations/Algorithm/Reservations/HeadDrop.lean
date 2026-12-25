import Reservations.HeadT1Local
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# First drops on the initial chains
A paid direction with positive portions starts at an accepted child.
The strict priority used in §8 then keeps the chain out of removed
members. Mass that would enter one is dropped in its parent.
-/
noncomputable section
namespace Reservations.Laminar.HeadT1
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins Column
open scoped Classical
set_option maxHeartbeats 4100000

theorem same_parent {n : ℕ} {F : Family n} {P R V : F.Node}
    (hp : V ∈ F.children P) (hr : V ∈ F.children R) : P = R := by
  obtain ⟨hl,hp'⟩ := F.mem_children.mp hp
  obtain ⟨hm,hr'⟩ := F.mem_children.mp hr
  by_contra hne
  rcases F.laminar _ P.property _ R.property with h|h|h
  · exact hr' P hl (lt_of_le_of_ne h hne)
  · exact hp' R hm (lt_of_le_of_ne h (Ne.symm hne))
  obtain ⟨u,hu⟩ := F.ne _ V.property
  exact disjoint_left.mp h (hl.le hu) (hm.le hu)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)
  (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n)
  (j : Fin (Fintype.card C.Edge)) (b : Bool)
  (A : (ofBands d hn).Node)

local notation "𝔽" => ofBands d hn
local notation "D" => cellOf hn C W j b
local notation "𝕡" => portionAt (T := T) C L hc hK
local notation "Q" => traffic hn C L hc hK (T := T) W root
local notation "Y" => localMass hn C L hc hK (T := T) W root

theorem avoids_removed (hw : PrefersRemaining C L W) {e : Label n}
    (he : 0 < 𝕡 (Fin.castAdd _ j) e) (i : ℕ) : (D i).val ∉ L.removals := by
  induction i with
  | zero =>
    have hacc := paid_accept C L hc hK j he
    have hm : (D 0).val ∈ (adjOf C j).endpoints := by
      change sideOf (adjOf C j) b ∈ _
      cases b
      · exact mem_insert_self _ _
      exact mem_insert_of_mem (mem_singleton_self _)
    exact disjoint_left.mp hacc hm
  | succ i ih =>
    intro hm
    have hn' : ((𝔽).children (D i)).Nonempty := by
      by_contra he'
      have h : D (i+1) = D i := by
        have hnext : D (i+1) = (𝔽).freeNext (W j b) (D i) := Family.freeSeq_succ _ _
        rw [hnext,Family.freeNext,dite_eq_right he']
      rw [h] at hm
      exact ih hm
    have hv : D (i+1) ∈ (𝔽).children (D i) := by
      have hnext : D (i+1) = (𝔽).freeNext (W j b) (D i) := Family.freeSeq_succ _ _
      rw [hnext]
      exact Family.freeNext_child hn'
    obtain ⟨k,_,hk⟩ := mem_biUnion.mp hm
    have hc' := L.removal_parent k hk
    obtain ⟨B,hB,heB⟩ := region_node_child hn (L.site k) hc'
    have hB' : D (i+1) ∈ (𝔽).children (regionNode hn (L.site k)) :=
      (Subtype.ext heB : B = D (i+1)) ▸ hB
    have hP := same_parent hv hB'
    have hf := stays_final hn C L W j b (L.site k) hw (i := i) (congrArg Subtype.val hP)
    exact ((L.final_iff_not_removed hc').mp hf) hm

theorem no_portions (hw : PrefersRemaining C L W) {i : ℕ} (h : (D i).val ∈ L.removals) :
    ∀ e, 𝕡 (Fin.castAdd _ j) e = 0 := by
  intro e
  exact le_antisymm (not_lt.mp (fun he => avoids_removed hn C L hc hK W j b hw he i h))
    (((C.fullPrescription T).links L hc hK).nn _ e)

theorem no_traffic (hw : PrefersRemaining C L W) (h : A.val ∈ L.removals) :
    Q A = 0 := by
  unfold traffic
  refine sum_eq_zero fun a _ => ?_
  split
  · exact rfl
  rename_i hcl
  refine sum_eq_zero fun side _ => sum_eq_zero fun i _ => ?_
  split
  · rename_i hi
    apply le_antisymm
    · refine (entered_le hn C L hc hK (T := T) W root a side hcl i).trans_eq ?_
      have hv : (cellOf hn C W a side i).val ∈ L.removals := hi.symm ▸ h
      have hz := no_portions hn C L hc hK (T := T) W a side hw hv
      simp only [linkOut,hz,ite_self,sum_const_zero,zero_mul]
    refine sum_nonneg fun k _ => ?_
    split
    · exact mul_nonneg (stepLoss_nonneg hn C L hc hK W root a side k)
        (le_min zero_le_one (le_max_left _ _))
    exact le_rfl
  exact rfl

theorem no_localMass (hw : PrefersRemaining C L W) (h : A.val ∈ L.removals) :
    Y A = 0 := by
  refine le_antisymm ((localMass_le hn C L hc hK W root A).trans_eq
    (no_traffic hn C L hc hK W root A hw h)) ?_
  refine sum_nonneg fun a _ => ?_
  split
  · exact le_rfl
  refine sum_nonneg fun side _ => sum_nonneg fun i _ => ?_
  split
  · exact mul_nonneg (stepLoss_nonneg hn C L hc hK W root a side i)
      (le_min zero_le_one (le_max_left _ _))
  exact le_rfl

end Reservations.Laminar.HeadT1
#print axioms Reservations.Laminar.HeadT1.no_traffic
