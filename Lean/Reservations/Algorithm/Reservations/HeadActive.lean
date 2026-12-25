import Reservations.HeadParts
import Reservations.HeadOrdinary
import Reservations.HeadJointChild
import Reservations.CutRewrite
import Reservations.ConcreteRules
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]

-- HeadActive

/-!
# Local loss for the live directions of the cover

Application of `HeadParts` to the common portions on the concrete child tree.
The live set is read from above the cell, by the same rule as `flexDirs`.
Only directions that have reached the cell are used. In particular the
bound is not applied to a free chain continuing through a retained ancestor.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 180000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region)

abbrev Rows := Fin (Fintype.card C.Edge) × Bool

local notation "𝕎" => commonW (T := T) C L hc hK root
local notation "𝕗" => portionAt (T := T) C L hc hK

/-- Directions entering `R`, before the cell's own retention test. -/
def active : Finset (Rows C) :=
  univ.filter fun i => (starOf hn (keep := aboveKeep K R.P)
    (paidAdj C i.1) (𝕎 i.1) root i.2).val = R.P

def lands (i : Rows C) (A : Finset (Fin n)) : ℝ :=
  massIn (paidAdj C i.1) (𝕎 i.1) root i.2 A

local notation "𝕊" => active (T := T) hn C L hc hK root K R
local notation "𝕄" => lands (T := T) C L hc hK root

theorem active_sub {i : Rows C} (hi : i ∈ 𝕊) :
    R.P ⊆ sideOf (paidAdj C i.1) i.2 := by
  rw [← (mem_filter.mp hi).2]
  exact starOf_sub hn (hsingle := aboveKeep_single K R.P) _ _ _ _

theorem active_opp {i : Rows C} (hi : i ∈ 𝕊) :
    Disjoint R.P (sideOf (paidAdj C i.1) (!i.2)) :=
  (sideOf_disjoint _ _).mono_left (active_sub (T := T) hn C L hc hK root K R hi)

/-- Both orientations of one link cannot be active at the same region. -/
theorem active_unique (j : Fin (Fintype.card C.Edge)) :
    ¬ ((j,true) ∈ 𝕊 ∧ (j,false) ∈ 𝕊) := by
  rintro ⟨ht,hf⟩
  obtain ⟨v,hv⟩ := R.upper.nonempty
  exact disjoint_left.mp (active_opp (T := T) hn C L hc hK root K R ht) hv
    (active_sub (T := T) hn C L hc hK root K R hf hv)

private theorem sum_orientation {A : Type} [Fintype A] [DecidableEq A]
    (s : Finset (A × Bool)) (f : A × Bool → ℝ) (g : A → ℝ)
    (one : ∀ a : A, ¬ ((a,true) ∈ s ∧ (a,false) ∈ s))
    (nn : ∀ a, 0 ≤ g a) (ub : ∀ i ∈ s, f i ≤ g i.1) :
    ∑ i ∈ s, f i ≤ ∑ a, g a := by
  have hinj : Set.InjOn Prod.fst (↑s : Set (A × Bool)) := by
    rintro ⟨a,b⟩ hab ⟨u,v⟩ huv h
    change a = u at h
    subst u
    cases b <;> cases v
    · rfl
    · exact (one a ⟨huv,hab⟩).elim
    · exact (one a ⟨hab,huv⟩).elim
    · rfl
  calc
    ∑ i ∈ s, f i ≤ ∑ i ∈ s, g i.1 := sum_le_sum ub
    _ = ∑ a ∈ s.image Prod.fst, g a := (sum_image hinj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun a _ _ => nn a)

theorem active_cap (A : Finset (Fin n)) :
    ∑ i ∈ 𝕊, 𝕄 i A ≤ outMass x R.P A := by
  refine le_trans ?_ (sum_linkOut_le (T := T) C L hc hK R.P A)
  refine sum_orientation (𝕊) (fun i => 𝕄 i A)
    (fun j => linkOut (T := T) C L hc hK j R.P A)
    (active_unique (T := T) hn C L hc hK root K R)
    (fun j => linkOut_nonneg (T := T) C L hc hK j R.P A) ?_
  intro i hi
  exact massIn_le_out (paidAdj C i.1) (clearedPor_le (T := T) C L hc hK root i.1)
    (fun e => ((C.fullPrescription T).links L hc hK).nn (Fin.castAdd _ i.1) e) root i.2 A
    (active_opp (T := T) hn C L hc hK root K R hi)

theorem incoming_additive (i : Rows C) (hi : i ∈ 𝕊) :
    AdditiveOn R.P (𝕄 i) := by
  unfold lands
  refine ⟨fun A _ => massIn_nonneg (paidAdj C i.1)
    (commonW_nonneg (T := T) C L hc hK root i.1) root i.2 A,?_⟩
  intro A B hA hB hd
  exact massIn_union (paidAdj C i.1) (𝕎 i.1) root i.2 (E₁ := A) (E₂ := B) hd
    ((active_opp (T := T) hn C L hc hK root K R (i := i) hi).mono_left (union_subset hA hB))

theorem outside_additive (hx : x ∈ subtourLP n) :
    AdditiveOn R.P (outMass x R.P) :=
  ⟨fun A _ => outMass_nonneg (hx := hx) R.P A,
   fun A B ha _ h => outMass_union (x := x) R.P (A := A) (B := B) h ha⟩

theorem child_separation (i j : Fin R.children.card) (hij : i ≠ j) :
    Disjoint (R.kid i) (R.kid j) :=
  R.children_disjoint (R.kid_mem i) (R.kid_mem j) (fun e => hij (R.kid_inj e))

def remaining : Finset (Fin R.children.card) := univ.filter fun i => R.kid i ∉ L.removals

/-- The measured partition, instantiated entirely from the concrete data. -/
def observed : Portions (Rows C) (Fin R.children.card) (Fin n) :=
  Portions.mk (𝕊) R.P R.kid (fun i => (R.mem_children.mp (R.kid_mem i)).2)
    (child_separation R) (remaining L R) (𝕄) (outMass x R.P)
    (incoming_additive (T := T) hn C L hc hK root K R)
    (outside_additive R hx)
    (fun A _ => active_cap (T := T) hn C L hc hK root K R A)

local notation "𝔇" => observed (T := T) hn C L hc hK root K R
local notation "𝔊" => edgeGraph (C.tree R)

theorem observed_side (a b : Fin R.children.card) :
    (𝔇).side 𝔊 a b = regionSide C R a b := by
  unfold Portions.side regionSide
  ext u
  simp only [mem_biUnion,mem_splitSide,mem_filter,mem_univ,true_and]
  rfl

theorem observed_flow (i : Rows C) (A : Finset (Fin n)) :
    (𝔇).flow i A = massIn (paidAdj C i.1) (paidWeights C 𝕗 root i.1) root i.2 A := rfl

theorem observed_flag (a b : Fin R.children.card) (i : Rows C) :
    (𝔇).flex 𝔊 a b i ↔ FlexOn C 𝕗 root i.1 i.2 R a b := by
  unfold Portions.flex FlexOn
  simp only [observed_side,observed_flow]

theorem observed_flex (a b : Fin R.children.card) :
    (𝔇).flexible 𝔊 a b = flexTotal hn C 𝕗 root (aboveKeep K R.P) R.P R a b := by
  unfold Portions.flexible flexTotal
  have hset : (𝔇).live.filter ((𝔇).flex 𝔊 a b) =
      flexDirs hn C 𝕗 root (aboveKeep K R.P) R.P R a b := by
    ext i
    change i ∈ (𝕊).filter ((𝔇).flex 𝔊 a b) ↔ _
    simp only [active, flexDirs, mem_filter, mem_univ, true_and]
    exact and_congr_right fun _ => observed_flag (T := T) hn C L hc hK root K R a b i
  exact sum_congr hset (fun i _ => observed_flow (T := T) hn C L hc hK root K R i R.P)

theorem observed_excess : (𝔇).matrix.e = cutSum x R.P - 2 := by
  change outMass x R.P R.P - 2 = _
  rw [outMass_self]

theorem child_connected : (𝔊).Preconnected := by
  intro a b
  rw [(C.forest R).reach]
  exact R.full_reach a b

theorem observed_noSplit (hr : root ∉ R.P)
    (hd : ¬ RuleI hn C 𝕗 root (aboveKeep K R.P) R.P) :
    ∀ a b, (𝔊).Adj a b → (𝔇).flexible 𝔊 a b ≤ 1 + (𝔇).matrix.e := by
  intro a b hab
  rw [observed_flex,observed_excess]
  refine le_of_not_gt fun hgt => hd ?_
  obtain ⟨he,hne⟩ := edgeGraph_adj.mp hab
  refine ⟨⟨R,rfl,a,b,he,hne⟩,?_⟩
  change cutSum (splitPoint x root) (Family.lift R.P) - 1 <
    flexTotal hn C 𝕗 root (aboveKeep K R.P) R.P R a b
  rw [cutSum_splitPoint_lift root R.P hr]
  linarith

/-- First and second losses at a discarded cell with three large children
when the first retention rule is enabled. -/
theorem observed_three (hr : root ∉ R.P)
    (hd : ¬ RuleI hn C 𝕗 root (aboveKeep K R.P) R.P)
    (hk : 3 ≤ (𝔇).matrix.large.card) :
    (𝔇).loss ≤ outMass x R.P (𝔇).first + (𝔇).matrix.debit + 3/2 * (cutSum x R.P - 2) := by
  have h := (𝔇).three 𝔊 (child_connected C R) (observed_noSplit (T := T) hn C L hc hK root K R hr hd) hk
  rw [observed_excess] at h
  exact h

end Reservations.Laminar.HeadTripod

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region)

local notation "𝕗" => portionAt (T := T) C L hc hK
local notation "𝔇" => observed (T := T) hn C L hc hK root K R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝕂" => aboveKeep K R.P

/-- When even the strengthened two-pole charge fails to cover the loss,
the pole-path split admits a witness to (8.2) in the `AdmIn` family used
for the concrete retention tests. -/
theorem observed_witness (hr : root ∉ R.P)
    (hd : ¬ RuleI hn C 𝕗 root 𝕂 R.P) (hd3 : ¬ RuleIII hn C 𝕗 root 𝕂 R.P)
    (he : cutSum x R.P ≤ 3)
    {v w : Fin R.children.card} (hvw : v ≠ w) (hl : (𝔇).matrix.large = {v,w})
    (j : Fin R.children.card → ℝ) (hj : ∀ u ∈ (𝔇).rem, 0 ≤ j u)
    (hg : (𝔇).matrix.extraDebit j + 3/2 * (𝔇).matrix.e - Cell.relief (𝔇).matrix.e < (𝔇).matrix.loss) :
    (𝔇).matrix.Eligible j v w ∧
    ∃ b, (𝔊).Adj v b ∧ ((𝔊).deleteEdges {s(v,b)}).Reachable b w ∧
      ∃ I, AdmIn hn root (d := d) 𝕂 R.P I ∧
        (flexIn hn C 𝕗 root 𝕂 R.P R v b I <
          Admissible.missing (splitPoint x root) (Family.lift R.P) I ∨
         flexIn hn C 𝕗 root 𝕂 R.P R v b (Family.lift R.P ∪ I)ᶜ <
          ((cutSum (splitPoint x root) (Family.lift R.P) - 2) -
            (cutSum (splitPoint x root) I - 2)) / 2) := by
  have hn0 : 0 ≤ (𝔇).matrix.e := by
    rw [observed_excess]
    exact sub_nonneg.mpr (hx.2.2 _ R.upper.nonempty
      (fun h => hr (h.symm ▸ mem_univ root)))
  have hp (u : Fin R.children.card) : u ∈ (𝔇).matrix.large ↔ u = v ∨ u = w := by
    rw [hl]
    simp
  have con := child_connected C R
  have hel := (𝔇).matrix.eligible_of_gap con
    ((𝔇).noSplit 𝔊 (observed_noSplit (T := T) hn C L hc hK root K R hr hd)) hn0 hvw (by
      ext u
      simpa only [mem_insert,mem_singleton] using hp u) j hj hg
  obtain ⟨b,hb,hbw⟩ := first_edge (con v w) hvw
  have hf := ((𝔇).matrix.forced_flex hvw (by
      ext u
      simpa only [mem_insert,mem_singleton] using hp u) j hj hn0 hel (a := v) (b := b) (.refl _) hbw).trans_le
    ((𝔇).split_le 𝔊 v b)
  rw [observed_excess,observed_flex] at hf
  refine ⟨hel,b,hb,hbw,?_⟩
  by_contra hbad
  apply hd3
  have hadj := edgeGraph_adj.mp hb
  refine ⟨⟨R,rfl,v,b,hadj.1,hadj.2⟩,?_,?_,?_⟩
  · rwa [cutSum_splitPoint_lift root R.P hr]
  · intro I hI
    exact ⟨le_of_not_gt (fun h => hbad ⟨I,hI,.inl h⟩),
      le_of_not_gt (fun h => hbad ⟨I,hI,.inr h⟩)⟩
  · rw [cutSum_splitPoint_lift root R.P hr]
    exact hf.le

section Process
variable (en1 en2 en3 : Finset (Fin n) → Prop) (z : ℝ)
local notation "ℛ" => concreteRule hn C 𝕗 root en1 en2 en3
local notation "𝕡" => procKeep x root ℛ z
local notation "𝔓" => observed (T := T) hn C L hc hK root 𝕡 R

/-- Discarding a root-free cell precludes all its enabled retention rules
with precisely the live directions read from above. -/
theorem discarded (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P) :
    ¬ ℛ 𝕡 R.P := by
  have he : 2 + Retention.eta z < cutSum (splitPoint x root) (Family.lift R.P) := by
    apply lt_of_not_ge
    intro h
    have hi : initKeep x root (Retention.eta z) R.P := .inr (.inr ⟨hr,h⟩)
    exact hd ((retProc_unfold _ _ _).mpr (.inl hi))
  exact procKeep_discarded x root (concreteRule_local hn C 𝕗 root en1 en2 en3) z hd hr he

/-- The discarded-cell loss bound for the actual downward process. -/
theorem discarded_three (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P) (hen : en1 R.P)
    (hk : 3 ≤ (𝔓).matrix.large.card) :
    (𝔓).loss ≤ outMass x R.P (𝔓).first + (𝔓).matrix.debit + 3/2 * (cutSum x R.P - 2) := by
  have bad := discarded (T := T) hn C L hc hK root R en1 en2 en3 z hr hd
  exact observed_three (T := T) hn C L hc hK root 𝕡 R hr (fun h => bad (.inl ⟨hen,h⟩)) hk

end Process
end Reservations.Laminar.HeadTripod
end
-- HeadActiveChain

/-!
# The measured local bound controls the actual one-step chain loss

Region children are children in the full band family. The concrete chain's
maximizing choice therefore does at least as well for the present step as
keeping a maximum among the remaining children, even in ties.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region)

def asNode : (ofBands d hn).Node :=
  ⟨R.P, (mem_ofBands d hn).mpr (.inl ⟨_,R.upper⟩)⟩

theorem band_child (u : Fin R.children.card) :
    ∃ v ∈ (ofBands d hn).children (asNode hn R), v.val = R.kid u := by
  have hu := R.kid_mem u
  obtain ⟨hcell,hsub⟩ := R.mem_children.mp hu
  let v : (ofBands d hn).Node := ⟨R.kid u,(mem_ofBands d hn).mpr (.inl ⟨_,hcell⟩)⟩
  refine ⟨v,(ofBands d hn).mem_children.mpr ⟨?_,?_⟩,rfl⟩
  · apply (ofBands d hn).lt_iff.mpr
    change R.kid u ⊂ R.P
    refine Finset.ssubset_iff_subset_ne.mpr ⟨hsub,fun he => R.not_lower le_rfl ?_⟩
    rwa [← he]
  · intro q hq hlt
    refine ((ofBands d hn).lt_iff.mp hlt).2 ?_
    intro a ha
    obtain ⟨U,hU,haU⟩ := R.children_cover ha
    exact above_child d hn R hu hU q.2 ((ofBands d hn).lt_iff.mp hq) haU

local notation "𝔇" => observed (T := T) hn C L hc hK root K R
local notation "𝕄" => lands (T := T) C L hc hK root

def afterStep (i : Rows C) : ℝ :=
  𝕄 i ((ofBands d hn).chainNext K (𝕄 i) (asNode hn R)).val

def stepPaid : ℝ :=
  ∑ i ∈ (𝔇).live, (𝕄 i R.P - afterStep (T := T) hn C L hc hK root K R i)

theorem stepPaid_le (hs : ∀ v, K {v}) (hd : ¬ K R.P) :
    stepPaid (T := T) hn C L hc hK root K R ≤ (𝔇).loss := by
  apply (𝔇).loss_of_kept (afterStep (T := T) hn C L hc hK root K R)
  · intro i _
    exact massIn_nonneg (paidAdj C i.1) (commonW_nonneg (T := T) C L hc hK root i.1) root i.2 _
  · intro i _ u _
    obtain ⟨v,hv,hvu⟩ := band_child hn R u
    change 𝕄 i (R.kid u) ≤ _
    rw [← hvu]
    exact (Family.chainNext_spec (w := 𝕄 i) (p := asNode hn R) hs hd).2 v hv

local notation "𝕗" => portionAt (T := T) C L hc hK
local notation "ℐ" => presentMass hn C 𝕗 root K R.P

theorem present_eq : ∑ i ∈ (𝔇).matrix.live, (𝔇).matrix.mass i = ℐ := by
  change ∑ i ∈ active (T := T) hn C L hc hK root K R, 𝕄 i R.P = _
  unfold active presentMass
  rw [sum_filter,Fintype.sum_prod_type]
  rfl

/-- Ordinary incoming credit, with the actual present mass. -/
theorem stepPaid_ordinary (hs : ∀ v, K {v}) (hd : ¬ K R.P)
    (h : (cutSum x R.P - 2 ≤ 1/3 ∧ ℐ ≤ 2) ∨ (cutSum x R.P - 2 < 1/2 ∧ ℐ ≤ 1)) :
    stepPaid (T := T) hn C L hc hK root K R ≤
      outMass x R.P (𝔇).first + (ℐ/2 + (𝔇).matrix.debit/2) :=
  (stepPaid_le (T := T) hn C L hc hK root K R hs hd).trans
    ((𝔇).loss_le.trans (add_le_add le_rfl ((𝔇).matrix.ordinary ℐ
      (present_eq (T := T) hn C L hc hK root K R).le (by rwa [observed_excess]))))

variable (en1 en2 en3 : Finset (Fin n) → Prop) (z : ℝ)
local notation "ℛ" => concreteRule hn C 𝕗 root en1 en2 en3
local notation "𝕡" => procKeep x root ℛ z
local notation "𝔓" => observed (T := T) hn C L hc hK root 𝕡 R

/-- Actual loss of the live directions at this step of the concrete chain. -/
theorem stepPaid_three (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P) (hen : en1 R.P)
    (hk : 3 ≤ (𝔓).matrix.large.card) :
    stepPaid (T := T) hn C L hc hK root 𝕡 R ≤
      outMass x R.P (𝔓).first + (𝔓).matrix.debit + 3/2 * (cutSum x R.P - 2) :=
  (stepPaid_le (T := T) hn C L hc hK root 𝕡 R (procKeep_single x root ℛ z) hd).trans
    (discarded_three (T := T) hn C L hc hK root R en1 en2 en3 z hr hd hen hk)

end Reservations.Laminar.HeadTripod
end
-- HeadActivePair

/-!
# The two-pole alternative for the concrete downward process

The loss charge uses exactly the local extra fee of Lemma `head:joint`.
If the local strengthened payment is insufficient, rule (iii) provides
a witness in the test family defined by `Reservations.Laminar.AdmIn`.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod
open Finset TSPGap RecursiveTSP RecursiveTSP.Price Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix SimpleGraph
open scoped Classical
set_option maxHeartbeats 350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region)

theorem outMass_outer {U : Finset (Fin n)} (hu : U ⊆ R.P) :
    outMass x R.P U = R.outer U := by
  have hd : Disjoint U R.Pᶜ := disjoint_left.mpr fun _ h h' => mem_compl.mp h' (hu h)
  unfold Bands.Region.outer outMass
  rw [← sum_betweenEdges x hd]
  have he : betweenEdges U R.Pᶜ =
      univ.filter fun e : Label n => ∃ u ∈ U, ∃ w, w ∉ R.P ∧ s(u,w) = e := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      simp only [mem_betweenEdges_pair,mem_compl,mem_filter,mem_univ,true_and]
      constructor
      · rintro (⟨ha,hb⟩|⟨hb,ha⟩)
        · exact ⟨a,ha,b,hb,rfl⟩
        · exact ⟨b,hb,a,ha,Sym2.eq_swap⟩
      · rintro ⟨u,hU,w,hw,huw⟩
        rcases Sym2.eq_iff.mp huw with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact Or.inl ⟨hU,hw⟩
        · exact Or.inr ⟨hU,hw⟩
  rw [he,sum_filter]
  refine sum_congr rfl fun e _ => ?_
  split_ifs with h
  · obtain ⟨u,hU,w,hw,rfl⟩ := h
    have hne : u ≠ w := fun e => hw (e ▸ hu hU)
    exact ite_eq_left (show s(u,w) ∈ TSPGap.edgeFinset n by simp [TSPGap.edgeFinset,hne])
  · rfl

local notation "𝔇" => observed (T := T) hn C L hc hK root K R

theorem observed_b (u : Fin R.children.card) : (𝔇).matrix.b u = R.outer (R.kid u) :=
  outMass_outer R (R.mem_children.mp (R.kid_mem u)).2

def poleFee (u : Fin R.children.card) : ℝ :=
  HeadPole.extra (Grid.excess x R.P) (Grid.excess x (R.kid u)) (R.outer (R.kid u))

theorem poleFee_nn (hx : x ∈ subtourLP n) (u : Fin R.children.card) : 0 ≤ poleFee R u := by
  apply HeadPole.extra_nn
  rw [HeadPole.child_excess_eq R (R.kid_mem u)]
  exact R.child_excess hx (R.kid_mem u)

variable (en1 en2 en3 : Finset (Fin n) → Prop) (z : ℝ)
local notation "𝕗" => portionAt (T := T) C L hc hK
local notation "ℛ" => concreteRule hn C 𝕗 root en1 en2 en3
local notation "𝕡" => procKeep x root ℛ z
local notation "𝔓" => observed (T := T) hn C L hc hK root 𝕡 R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝕂" => aboveKeep 𝕡 R.P

theorem stepPaid_pair (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P)
    (hen : en1 R.P) (hen3 : en3 R.P) (he : cutSum x R.P ≤ 3)
    {v w : Fin R.children.card} (hvw : v ≠ w) (hl : (𝔓).matrix.large = {v,w}) :
    stepPaid (T := T) hn C L hc hK root 𝕡 R ≤
      outMass x R.P (𝔓).first + ((𝔓).matrix.extraDebit (poleFee R) +
        3/2 * (cutSum x R.P - 2) - Cell.relief (cutSum x R.P - 2)) ∨
    ((𝔓).matrix.Eligible (poleFee R) v w ∧
    ∃ b, (𝔊).Adj v b ∧ ((𝔊).deleteEdges {s(v,b)}).Reachable b w ∧
      ∃ I, AdmIn hn root (d := d) 𝕂 R.P I ∧
        (flexIn hn C 𝕗 root 𝕂 R.P R v b I <
          Admissible.missing (splitPoint x root) (Family.lift R.P) I ∨
         flexIn hn C 𝕗 root 𝕂 R.P R v b (Family.lift R.P ∪ I)ᶜ <
          ((cutSum (splitPoint x root) (Family.lift R.P) - 2) -
            (cutSum (splitPoint x root) I - 2)) / 2)) := by
  have bad := discarded (T := T) hn C L hc hK root R en1 en2 en3 z hr hd
  refine or_iff_not_imp_left.mpr fun hgap =>
    observed_witness (T := T) hn C L hc hK root 𝕡 R hr (fun h => bad (.inl ⟨hen,h⟩))
      (fun h => bad (.inr (.inr ⟨hen3,h⟩))) he hvw hl (poleFee R)
      (fun u _ => poleFee_nn R hx u) ?_
  rw [observed_excess]
  refine lt_of_not_ge fun h => hgap ?_
  exact (stepPaid_le (T := T) hn C L hc hK root 𝕡 R (procKeep_single x root ℛ z) hd).trans
    ((𝔓).loss_le.trans (add_le_add le_rfl h))

end Reservations.Laminar.HeadTripod
end
-- HeadAncestor

/-!
# The numerical step of Lemma `head:ancestor`

This isolates the two estimates on lesser shares, one when the deficient
side is opposite a whole pole and the other for a crossing pole. The graph
uncrossing and admissibility arguments that furnish these hypotheses are
separate. The relief, eligibility, and pole fee are those in §8.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Cell
open Finset
open scoped Classical
variable {I V : Type*} (D : Cell I V)

theorem relief_lt (c : ℝ) : relief c < 0.015 := by
  unfold relief
  split_ifs with h
  · linarith [h.2]
  · norm_num

theorem extra_limit {e r b : ℝ} (hr : 0 ≤ r) :
    r ≤ HeadPole.extra e r b + 0.0091 := by
  by_cases h : 0.0091 < r
  · rw [HeadPole.extra,ite_eq_left h]
    linarith
  · linarith [HeadPole.extra_nn hr e b]

theorem small_crossing {c a r b : ℝ} (hc : 2*a < c) (hr : 0 ≤ r)
    (h : c/4 + HeadPole.extra c r b < a/2 + relief c) :
    0.28299968382075 < c ∧ 0.110 < a ∧ HeadPole.extra c r b < 0.015 ∧ r < 2*a := by
  have j := HeadPole.extra_nn hr c b
  have lim := relief_lt c
  have hc' : 0.28299968382075 < c := by
    by_contra hn
    have eh : relief c = 0 := ite_eq_right fun p => hn p.1
    linarith
  have ha : 0.110 < a := by linarith
  exact ⟨hc',ha,by linarith,by linarith [extra_limit (e := c) (b := b) hr]⟩

/-- The exterior amount off the two poles is below 0.515 at an eligible cell. -/
theorem exterior_gap {v w : V} {j : V → ℝ} (h : D.Eligible j v w)
    (h0 : 0 ≤ j v) (h1 : 0 ≤ j w) (hl : D.lesser v w ≤ (1+D.e)/2) :
    2 + D.e - D.b v - D.b w < 0.515 := by
  have h2 := h.2
  unfold target topDef at h2
  linarith [relief_lt D.e,le_max_right (0:ℝ) (1-D.b v),le_max_right (0:ℝ) (1-D.b w)]

/-- Bounds from the two comparisons of flexible shares. -/
theorem ancestor_amount {v w : V} {j : V → ℝ} (h : D.Eligible j v w)
    (h0 : 0 ≤ j v) (h1 : 0 ≤ j w) {a dU dV k loss : ℝ} (ha : 0 ≤ a)
    (hd : dU + dV = D.e) (hk : k ≤ (a+D.e)/2) (hu : dU+k ≤ D.e + a/2)
    (hx : loss ≤ (a+D.e)/2)
    (cases :
      D.lesser v w ≤ D.e/4+dU/2+k ∨
      (D.lesser v w ≤ D.topDef v + D.topDef w + dU + k + max (D.e/4) (dV/2) ∧
      ∃ r, 0 ≤ r ∧ j v = HeadPole.extra D.e r (D.b v) ∧ loss ≤ (a+r)/2)) :
    loss ≤ 1.5*a := by
  by_cases hc : D.e ≤ 2*a
  · linarith
  have he : 0 ≤ D.e := by linarith
  have h2 := h.2
  unfold target at h2
  rcases cases with left | ⟨right,r,hr,hj,hx'⟩
  · have nv : 0 ≤ D.topDef v := le_max_left _ _
    have nw : 0 ≤ D.topDef w := le_max_left _ _
    linarith [relief_le he]
  · have ht : dU + k + max (D.e/4) (dV/2) ≤ 1.25 * D.e + a/2 := by
      rcases le_total (D.e/4) (dV/2) with h|h
      · rw [max_eq_right h]
        linarith
      · rw [max_eq_left h]
        linarith
    have bound : D.e/4 + HeadPole.extra D.e r (D.b v) < a/2 + relief D.e := by
      rw [← hj]
      linarith
    linarith [(small_crossing (lt_of_not_ge hc) hr bound).2.2.2]

end Reservations.Laminar.HeadTripod.Cell
end
end
