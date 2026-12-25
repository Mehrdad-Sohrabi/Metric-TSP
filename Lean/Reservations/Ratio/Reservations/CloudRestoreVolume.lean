import Reservations.CloudRestoreScan
import Reservations.RestoreCost

/-! A tail can be charged by the mass outside a collection of intact
blocks, with one additional unit for each block after the first. -/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)]
   (A : PrimaryFlow F x c s) (D : Diagram F H)


def Together (U : Finset (Cities n)) (v w : Cities n) : Prop :=
  ∀ (q : P) (X : Test (V q)), X.Valid (D.adj q) → X.wallSize = 1 →
    ∀ l ∈ A.losses H X, D.tail l.1 = U →
    pairSum (splitPoint x F.root) (H.expand X.inside \ U)
      (U ∪ (H.expand X.inside \ U))ᶜ < 1 →
    (v ∈ H.expand X.inside ↔ w ∈ H.expand X.inside)

def GroupLimit (U : Finset (Cities n)) (limit : ℝ) : Prop :=
  ∃ (k : ℕ) (b : ℝ) (reps : Finset (Heads.Outside U)), k + max 0 (b-1) ≤ limit ∧
    reps.card ≤ k+1 ∧
    ∀ R : Finset (Heads.Outside U), (∀ v ∈ R, ∀ w ∈ reps, ¬A.Together D U v.val w.val) →
      pairSum (splitPoint x F.root) (Heads.ground U R) U ≤ b

namespace Program
variable {A} {S} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ} [Fintype C] (Q : A.Program H S z y)

variable [Fintype P]

theorem grouped_volume (vir : D.Virtual) (lam : D.Nested)
    (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y)
    [LinearOrder Q.events] (ord : Q.Ordered D) (d : Dir I) {limit : ℝ}
    (groupLimit : A.GroupLimit D (D.tail d) limit) :
    Q.scan.total Q.scan.buy (group D (D.tail d)) ≤ limit := by
  set U := D.tail d with hU
  obtain ⟨k,b,reps,cap,size,remote⟩ := groupLimit
  refine le_trans ?_ cap
  have hUlast : Fin.last n ∉ U := fun h => (D.exterior _).mpr rfl
    ((H.order _ _).mpr (D.below _) (D.within _ _ _ (Set.mem_toFinset.mp h)))
  let twin : Heads.Outside U := ⟨Fin.last n,mem_compl.mpr hUlast⟩
  have he : 0 < Retention.eta z := by rw [Retention.threshold]; linarith [hz.1]
  have he' : Retention.eta z < 2 := by rw [Retention.threshold]; linarith [hz.2]
  have selected : ∀ t, Q.scan.selected (group D U) t →
      ∃ l, t.val.2 = .inl l ∧ D.tail l.1 = U ∧ l ∈ A.losses H t.val.1.snd.val := by
    rintro ⟨⟨r,b⟩,hy,one,off⟩ ⟨hg,_⟩
    cases b with
    | inr j => exact hg.elim
    | inl l => exact ⟨l,rfl,hg,off⟩
  have headv : ∀ l, D.tail l.1 = U → 0 < A.weight l →
      (headOut (C := C) U twin (.inl l)).val = l.2.1 := by
    intro l hl pos
    have h : l.2.1 ∈ Uᶜ := mem_compl.mpr (hl ▸ head_out D pos)
    simp only [headOut,dite_eq_left h]
  have lpos : ∀ {r : Rows S} {l}, l ∈ A.losses H r.snd.val → 0 < A.weight l :=
    fun hl => (mem_filter.mp hl).2.1
  refine Heads.Scan.grouped_discarded U Q.scan (group D U) (headOut U twin) (Q.shore U)
    (split_feasible hx F.root) (Diagram.tail_ne D d) reps size ?_ twin ?_ he.le he' ?_ ?_ ?_
  · intro R hr
    refine remote R fun v hv w hw same => hr v hv w hw ?_
    intro t ht
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    have pos : 0 < Q.scan.buy t := ht.2
    have lo := Q.floor D vir lam ok hx hz ord hb pos
    have hi := Q.scan.stop pos
    have sub : Q.scan.through Q.scan.buy t
          (fun b => ¬ group D (D.tail l.1) b ∧ Q.scan.enters (Q.scan.row t) b) ≤
        Q.scan.through Q.scan.buy t (Q.scan.enters (Q.scan.row t)) := by
      unfold Heads.Scan.through
      refine sum_le_sum fun u _ => ?_
      split_ifs with h h'
      · exact le_rfl
      · exact absurd ⟨h.1,h.2.2⟩ h'
      · exact Q.scan.nonneg u
      exact le_rfl
    have product := lo.trans ((add_le_add le_rfl sub).trans hi)
    have gt : 1 < factor z := by
      unfold factor
      rw [Retention.threshold]
      exact (one_lt_inv₀ (by linarith [hz.2])).mpr (by linarith [hz.1])
    have strict : pairSum (splitPoint x F.root) (inner H t.val.1 \ D.tail l.1)
          (D.tail l.1 ∪ (inner H t.val.1 \ D.tail l.1))ᶜ < 1 := by
      by_contra! ge
      exact gt.not_ge ((le_mul_of_one_le_right (zero_le_one.trans gt.le) ge).trans product)
    rw [hl] at strict
    have h := same t.val.1.fst t.val.1.snd.val
      ((ok _ _).mp t.val.1.snd.property) t.property.2.1 l mem hl strict
    simp only [shore,mem_filter,mem_univ,true_and]
    exact h
  · intro t h
    have := (mem_filter.mp h).2
    exact (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below _) (H.expand_sub this))
  · intro t ht
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (headOut U twin t.val.2).val ∈ inner H t.val.1
    rw [hb,headv l hl (lpos mem)]
    exact (mem_filter.mp mem).2.2.2.1
  · intro t ht u hut hu hm
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    obtain ⟨k,hk,hkU,kmem⟩ := selected u hu
    have hm' := (mem_filter.mp hm).2
    change (headOut U twin u.val.2).val ∈ inner H t.val.1 at hm'
    rw [hk,headv k hkU (lpos kmem)] at hm'
    have back := back_tail D ok (by convert la) u.2.1 t.2.1 (ord.rows u t hut)
      (mem_filter.mp kmem).2.2.2.1 (mem_filter.mp kmem).2.2.2.2 hm'
    change incidence S (F.arcs H) F.target (.inl t.val.1) (A.label u.val.2) = 1
    rw [hk]
    exact A.enters_of t.val.1.snd.val (lpos kmem) hm' back
  · intro t ht
    obtain ⟨l,hb,hl,mem⟩ := selected t ht
    have f := Q.floor D vir lam ok hx hz ord hb ht.2
    rw [hl] at f
    rw [ground_shore,ground_rest]
    have eq : 2 / (2 - Retention.eta z) = factor z := by
      unfold factor
      field_simp
    rw [eq]
    exact f

end Program
end Reservations.Purchase.Offer.PrimaryFlow
#print axioms Reservations.Purchase.Offer.PrimaryFlow.Program.grouped_volume
