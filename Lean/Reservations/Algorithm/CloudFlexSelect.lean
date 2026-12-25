import CloudFlexChoice
import CloudFlexSteps
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Exact agreement of the successor table with the mathematical descent

Every entry lists all children of a node. The winning child has a
greatest score. If several children are tied for first place, agreement
with the current mathematical specification requires ordering that
resolves the tie in the same way as its abstract choice.
-/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar SmallCut
open scoped Classical
set_option maxHeartbeats 750000

variable {n : ℕ} {L : Laminar.Family n} {w : Finset (Fin n) → ℝ}
    {q p : L.Node} {a : Menu} {M : Priority} {F : Shares} {J : Atlas}

structure ListsChildren (L : Laminar.Family n) (q : L.Node) (a : Menu) : Prop where
  source : members n a.1 = q.val
  listed : ∀ U ∈ a.2, ∃ i ∈ L.children q, members n U = i.val
  complete : ∀ i ∈ L.children q, ∃ U ∈ a.2, members n U = i.val

def ListedBelow (L : Laminar.Family n) (p : L.Node) (J : Atlas) : Prop :=
  ∀ q : L.Node, q ≤ p →
    (∃ a ∈ J, members n a.1 = q.val) ∧
    (∀ a ∈ J, members n a.1 = q.val → ListsChildren L q a)

def RatedBelow (L : Laminar.Family n) (p : L.Node) (w : Finset (Fin n) → ℝ)
    (M : Priority) (F : Shares) : Prop :=
  ∀ U, members n U ⊆ p.val → (score n M F U : ℝ) = w (members n U)

def HonorsTies (L : Laminar.Family n) (p : L.Node) (w : Finset (Fin n) → ℝ) (J : Atlas) :=
  ∀ q : L.Node, q ≤ p → ∀ a ∈ J, members n a.1 = q.val →
    (∃ i ∈ L.children q, i ≠ L.freeNext w q ∧ w i.val = w (L.freeNext w q).val) →
      ∃ Z U W, a.2 = Z ++ U :: W ∧ members n U = (L.freeNext w q).val ∧
        ∀ v ∈ Z, w (members n v) < w (L.freeNext w q).val

theorem ListsChildren.rate (h : ListsChildren L q a)
    (hscore : RatedBelow L p w M F) (hq : q ≤ p) {U : Cell} (hu : U ∈ a.2) :
    (score n M F U : ℝ) = w (members n U) := by
  obtain ⟨i,hi,he⟩ := h.listed U hu
  apply hscore
  rw [he]
  exact L.le_iff.mp (((L.mem_children.mp hi).1).le.trans hq)

theorem chooseChild_spec (h : ListsChildren L q a)
    (hscore : RatedBelow L p w M F) (hq : q ≤ p)
    (tie : (∃ i ∈ L.children q, i ≠ L.freeNext w q ∧ w i.val = w (L.freeNext w q).val) →
      ∃ Z U W, a.2 = Z ++ U :: W ∧ members n U = (L.freeNext w q).val ∧
        ∀ v ∈ Z, w (members n v) < w (L.freeNext w q).val) :
    members n (chooseChild n M F a) = (L.freeNext w q).val := by
  by_cases hc : (L.children q).Nonempty
  · have hw := Laminar.Family.freeNext_child (w:=w) hc
    obtain ⟨U,hU,eU⟩ := h.complete _ hw
    have hne : a.2 ≠ [] := List.ne_nil_of_mem hU
    obtain ⟨hchosen,hmax⟩ := chooseChild_max n M F a hne
    obtain ⟨i,hi,ei⟩ := h.listed _ hchosen
    by_cases e : i = L.freeNext w q
    · exact ei.trans (congrArg Subtype.val e)
    have hgt := (Rat.cast_le (K:=ℝ)).mpr (hmax U hU)
    rw [h.rate hscore hq hU,h.rate hscore hq hchosen,ei,eU] at hgt
    have hle := Laminar.Family.freeNext_max (w:=w) hc i hi
    obtain ⟨Y,z,Z,hz,ez,hY⟩ := tie ⟨i,hi,e,le_antisymm hle hgt⟩
    have hfirst : z ∈ winners n M F a.2 := by
      have hz' : z ∈ a.2 := by rw [hz]; simp
      refine (winner_iff ..).mpr ⟨hz',fun v hv => ?_⟩
      obtain ⟨j,hj,ej⟩ := h.listed v hv
      apply (Rat.cast_le (K:=ℝ)).mp
      rw [h.rate hscore hq hv,h.rate hscore hq hz',ej,ez]
      exact Laminar.Family.freeNext_max hc j hj
    have htest : (a.2.filter fun v => decide (score n M F z < score n M F v)).isEmpty = true := by
      simpa only [List.isEmpty_iff,List.filter_eq_nil_iff,decide_eq_true_eq,not_lt]
        using ((winner_iff ..).mp hfirst).2
    let best := fun v => (a.2.filter fun u => decide (score n M F v < score n M F u)).isEmpty
    have noBest : Y.filter best = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro v hv hb
      have vh : v ∈ a.2 := by rw [hz]; simp [hv]
      have hw' : v ∈ winners n M F a.2 := List.mem_filter.mpr ⟨vh,hb⟩
      have hg := (Rat.cast_le (K:=ℝ)).mpr (((winner_iff ..).mp hw').2 U hU)
      rw [h.rate hscore hq hU,h.rate hscore hq vh,eU] at hg
      exact (hY v hv).not_ge hg
    have ht : best z = true := htest
    change members n ((a.2.filter best).headD a.1) = _
    rw [hz,List.filter_append,noBest,List.nil_append,List.filter_cons,if_pos ht]
    exact ez
  · have hempty : a.2 = [] := by
      by_contra hne
      obtain ⟨U,hU⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨i,hi,_⟩ := h.listed _ hU
      exact hc ⟨i,hi⟩
    rw [chooseChild_leaf _ _ _ _ hempty,h.source,Laminar.Family.freeNext,dif_neg hc]

theorem transitions_spec (h : ListedBelow L p J) (hs : RatedBelow L p w M F)
    (ht : HonorsTies L p w J) : NextFor L w p (transitions n M F J) := by
  intro q hq
  obtain ⟨⟨a,ha,he⟩,hv⟩ := h q hq
  refine ⟨⟨_,List.mem_map.mpr ⟨a,ha,rfl⟩,he⟩,?_⟩
  intro v vv ev
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp vv
  exact chooseChild_spec (hv b hb ev) hs hq (ht q hq b hb ev)

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.transitions_spec
