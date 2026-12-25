import Reservations.HeadActive
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Rule (iii) on a chosen split, including the condition on original cells

Here the admissible sets live on the original cities and include the
condition on every original cell disjoint from the wall. Section 8 uses
this condition when it splits the opposite cells of the flexible links.
The previous test `AdmIn` in `ConcreteRules` is larger.

`rule` is a local retention rule for the existing downward process. Its
other special stops may be specified separately. The caller specifies
which cells enable rule (i) and which split is tested for rule (iii).
The theorem `pair` applies to the formalization's live directions and a
chosen edge separating the poles. A failure of the ordinary payment
forces an admissible witness on that edge, with a deficient side.
-/

noncomputable section
namespace Reservations.Laminar.HeadTripod.Witness
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins SimpleGraph
open scoped Classical
set_option maxHeartbeats 350000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀) (root : Fin n)
  (K : Finset (Fin n) → Prop) (R : d.Region)

/-- A candidate inner set in the original ground set. Its containment in
every retained strict ancestor expresses containment in the nearest one. -/
def admissible (D I : Finset (Fin n)) : Prop :=
  Admissible.Side x D root I ∧
  (∀ E ∈ (ofBands d hn).sets, D ⊂ E → K E → I ⊆ E) ∧
  (∀ A ∈ (ofBands d hn).sets, Disjoint A D → A ⊆ I ∨ A ⊆ (D ∪ I)ᶜ)

def shortfall (D : Finset (Fin n)) (m : Finset (Fin n) → ℝ) (I : Finset (Fin n)) : Prop :=
  m I < Admissible.missing x D I ∨ m (D ∪ I)ᶜ < ((cutSum x D - 2) - (cutSum x I - 2))/2

def deficient (D : Finset (Fin n)) (m : Finset (Fin n) → ℝ) (I : Finset (Fin n)) : Prop :=
  ∃ W, (W = I ∨ W = (D ∪ I)ᶜ) ∧
    m W < min ((cutSum x D - 2)/2) (pairSum x D W - 1)

/-- Both branches of the witness inequality yield the two simultaneous
bounds needed on the deficient side in Lemma `head:ancestor`. -/
theorem deficient_of_shortfall (hx : x ∈ subtourLP n) {D I : Finset (Fin n)}
    {root : Fin n} (hr : root ∉ D) (h : Admissible.Side x D root I)
    {m : Finset (Fin n) → ℝ} (hm : shortfall (x := x) D m I) :
    deficient (x := x) D m I := by
  have gi := Admissible.cut_ge hx h.ne h.root
  have dy : Disjoint D (D ∪ I)ᶜ :=
    disjoint_left.mpr fun _ hv hw => (mem_compl.mp hw) (mem_union_left _ hv)
  rcases hm with hI|hY
  · refine ⟨I,Or.inl rfl,lt_min (hI.trans_le (Admissible.missing_le hx hr h)) ?_⟩
    have ci := Admissible.cut_two (x := x) dy (Admissible.compl_side h.off)
    unfold Admissible.missing at hI
    linarith only [gi,ci,hI,pairSum_comm x I D]
  · refine ⟨(D ∪ I)ᶜ,Or.inr rfl,lt_min (by linarith only [hY,gi]) ?_⟩
    obtain ⟨i,hi⟩ := h.ne
    have gy := Admissible.cut_ge hx (r := i)
      (S := (D ∪ I)ᶜ) ⟨root,mem_compl.mpr fun h' => (mem_union.mp h').elim hr h.root⟩
      (fun h' => (mem_compl.mp h') (mem_union_right _ hi))
    have cy := Admissible.cut_two (x := x) h.off.symm (compl_compl (D ∪ I))
    have de := Admissible.missing_eq (x := x) h.off
    unfold Admissible.missing at de
    linarith only [hY,gy,cy,de,pairSum_comm x D (D ∪ I)ᶜ,pairSum_comm x I (D ∪ I)ᶜ]

local notation "𝕗" => portionAt (T := T) C L hc hK

/-- The flexible mass whose opposite original cell is contained in B. -/
def amount (a b : Fin R.children.card) (B : Finset (Fin n)) : ℝ :=
  flexIn hn C 𝕗 root K R.P R a b (Family.lift B)

theorem amount_original (a b : Fin R.children.card) (B : Finset (Fin n)) :
    amount (T := T) hn C L hc hK root K R a b B =
      ∑ i ∈ (flexDirs hn C 𝕗 root K R.P R a b).filter
        (fun i => sideOf (paidAdj C i.1) (!i.2) ⊆ B), lands (T := T) C L hc hK root i R.P := by
  unfold amount flexIn
  refine sum_congr ?_ (fun _ _ => rfl)
  ext i
  simp only [mem_filter, Family.lift_sub]

local notation "𝕞" => amount (T := T) hn C L hc hK root K R

/-- The enabled split passes the retention test when there is no witness. -/
def stop (a b : Fin R.children.card) : Prop :=
  cutSum x R.P - 2 ≤ flexTotal hn C 𝕗 root K R.P R a b ∧
  ¬ ∃ I, admissible (d := d) hn root K R.P I ∧ shortfall (x := x) R.P (𝕞 a b) I

variable (enable other : RetRule n)
  (pick : (Finset (Fin n) → Prop) → (P : d.Region) →
    Fin P.children.card → Fin P.children.card → Prop)

def rule : RetRule n := fun A D =>
  let B := aboveKeep A D
  (enable B D ∧ RuleI hn C 𝕗 root B D) ∨ (enable B D ∧ other B D) ∨
    ∃ S : WallSplit C D, pick B S.R S.a S.a' ∧
      stop (T := T) hn C L hc hK root B S.R S.a S.a'

local notation "ℛ" => rule (T := T) hn C L hc hK root enable other pick

theorem local_rule : (ℛ).Local := by
  intro A B D h
  unfold rule
  rw [aboveKeep_congr h]

variable (z : ℝ)
local notation "𝕡" => procKeep x root ℛ z
local notation "𝕂" => aboveKeep 𝕡 R.P
local notation "𝔓" => observed (T := T) hn C L hc hK root 𝕡 R
local notation "𝔊" => edgeGraph (C.tree R)
local notation "𝕄" => amount (T := T) hn C L hc hK root 𝕂 R

theorem failure (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P) : ¬ ℛ 𝕡 R.P := by
  apply procKeep_discarded x root
    (local_rule (T := T) hn C L hc hK root enable other pick) z hd hr
  apply lt_of_not_ge
  intro h
  have hi : initKeep x root (Retention.eta z) R.P := .inr (.inr ⟨hr,h⟩)
  exact hd ((retProc_unfold _ _ _).mpr (.inl hi))

/-- The strengthened two-pole alternative with admissibility in the original
cities. It applies on any chosen edge of the path between the two poles. -/
theorem pair (hr : root ∉ R.P) (hd : ¬ 𝕡 R.P) (hen : enable 𝕂 R.P)
    {v w : Fin R.children.card} (hvw : v ≠ w) (hl : (𝔓).matrix.large = {v,w})
    {a b : Fin R.children.card} (hab : (𝔊).Adj a b) (hpick : pick 𝕂 R a b)
    (ha : ((𝔊).deleteEdges {s(a,b)}).Reachable a v)
    (hb : ((𝔊).deleteEdges {s(a,b)}).Reachable b w) :
    stepPaid (T := T) hn C L hc hK root 𝕡 R ≤
      outMass x R.P (𝔓).first + ((𝔓).matrix.extraDebit (poleFee R) +
        3/2 * (cutSum x R.P - 2) - Cell.relief (cutSum x R.P - 2)) ∨
    ((𝔓).matrix.Eligible (poleFee R) v w ∧
      ∃ I, admissible (d := d) hn root 𝕡 R.P I ∧ shortfall (x := x) R.P (𝕄 a b) I ∧
        deficient (x := x) R.P (𝕄 a b) I) := by
  have bad := failure (T := T) hn C L hc hK root R enable other pick z hr hd
  refine or_iff_not_imp_left.mpr fun hgap => ?_
  have gap : (𝔓).matrix.extraDebit (poleFee R) +
      3/2 * (𝔓).matrix.e - Cell.relief (𝔓).matrix.e < (𝔓).matrix.loss := by
    rw [observed_excess]
    refine lt_of_not_ge fun h => hgap ?_
    exact (stepPaid_le (T := T) hn C L hc hK root 𝕡 R (procKeep_single x root ℛ z) hd).trans
      ((𝔓).loss_le.trans (add_le_add le_rfl h))
  have nn : 0 ≤ (𝔓).matrix.e := by
    rw [observed_excess]
    exact sub_nonneg.mpr (Admissible.cut_ge hx R.upper.nonempty hr)
  have hp (u : Fin R.children.card) : u ∈ (𝔓).matrix.large ↔ u = v ∨ u = w := by
    rw [hl]
    simp
  have el := (𝔓).matrix.eligible_of_gap (child_connected C R)
    ((𝔓).noSplit 𝔊 (observed_noSplit (T := T) hn C L hc hK root 𝕡 R hr
      (fun h => bad (.inl ⟨hen,h⟩)))) nn hvw (by
        ext u
        simpa only [mem_insert,mem_singleton] using hp u)
      (poleFee R) (fun u _ => poleFee_nn R hx u) gap
  have hf := ((𝔓).matrix.forced_flex hvw (by
      ext u
      simpa only [mem_insert,mem_singleton] using hp u)
      (poleFee R) (fun u _ => poleFee_nn R hx u) nn el ha hb).trans_le ((𝔓).split_le 𝔊 a b)
  rw [observed_excess,observed_flex] at hf
  have existsI : ∃ I, admissible (d := d) hn root 𝕂 R.P I ∧ shortfall (x := x) R.P (𝕄 a b) I := by
    by_contra h
    obtain ⟨he,hne⟩ := edgeGraph_adj.mp hab
    exact bad (.inr (.inr ⟨⟨R,rfl,a,b,he,hne⟩,hpick,hf.le,h⟩))
  obtain ⟨I,hi,hs⟩ := existsI
  refine ⟨el,I,⟨hi.1,?_,hi.2.2⟩,hs,deficient_of_shortfall hx hr hi.1 hs⟩
  intro E hE hlt hkept
  exact hi.2.1 E hE hlt ((aboveKeep_above R.upper.nonempty hlt).mpr hkept)

end Reservations.Laminar.HeadTripod.Witness
