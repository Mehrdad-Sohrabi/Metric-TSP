import Reservations.RestoreCost
import Reservations.RestoreChargeOn

/-!
# The supplementary volume bought at one wall

At a positive supplementary purchase all lost portions of its row have
already been restored, since the scan treats the label portions of a row
first. Hence the whole scaled incoming flow of the row is present, which is
the stopping inequality with `U = D` and `B = W`. Earlier supplementary
purchases at rows of the same node and wall carry to later rows by the
reverse ordering of outer sets. The last-record bound then caps the
volume bought at all rows of one node with one wall cell, as in the proof
of Lemma `head:cover` for rules (i) and (ii).
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [∀ q, DecidableEq (V q)] [Fintype C]
   {A : PrimaryFlow F x c s} (D : Diagram F H)
   {S : ∀ q, Finset (Test (V q))} {z : ℝ} {y : Rows S ⊕ Dir I → ℝ}

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem coeff_one {q : P} (X : Test (V q)) (j : C) :
    Test.coeff (F.arcs H q j) X = 1 ↔
      (F.scope j).counts F.parent q ∧ (F.edge j).1 ∈ H.expand X.inside ∧
        (F.edge j).2 ∉ H.expand X.outside := by
  unfold arcs Cells.arcs
  split_ifs with h
  · rw [H.local_coeff]
    by_cases a : (F.edge j).1 ∈ H.expand X.inside ∧ (F.edge j).2 ∉ H.expand X.outside
    · simp [Test.coeff,h,a]
    · simp only [Test.coeff,ite_eq_right a]
      constructor
      · intro e
        exact absurd e (by norm_num)
      · intro e
        exact absurd ⟨e.2.1,e.2.2⟩ a
  · simp [Test.coeff,h]

omit [Fintype I] [Fintype C] in
theorem incidence_one (r : Rows S) (j : C) :
    incidence S (F.arcs H) F.target (.inl r) j = 1 ↔
      (F.scope j).counts F.parent r.fst ∧ (F.edge j).1 ∈ inner H r ∧
        (F.edge j).2 ∉ outer H r := by
  obtain ⟨q,X⟩ := r
  exact coeff_one X.val j

namespace Program
variable (Q : A.Program H S z y) [Fintype P]

/-- Supplementary purchases at rows of node `p` whose wall cell is `U`. -/
def atWall (p : P) (U : Finset (Cities n)) (t : Q.events) : Prop :=
  (Q.scan.atom t).isRight ∧ t.val.1.fst = p ∧ outer H t.val.1 \ inner H t.val.1 = U

/-- The head of a supplementary column outside the wall cell, with the twin as default. -/
def supplyHead (U : Finset (Cities n)) (twin : Heads.Outside U) : Token n I C → Heads.Outside U
  | .inr j => if h : (F.edge j).1 ∈ Uᶜ then ⟨(F.edge j).1,h⟩ else twin
  | .inl _ => twin

variable [LinearOrder Q.events]

/-- The volume of supplementary purchases at the rows of one node with one wall cell. -/
theorem supply_volume (ok : ∀ q X, X ∈ S q ↔ X.Valid (D.adj q))
    (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) (la : Laminar y) (ord : Q.Ordered D)
    (p : P) (U : Finset (Cities n)) (hU : U.Nonempty) (hl : Fin.last n ∉ U) :
    Q.scan.totalOn (Q.atWall p U) ≤ volumeCap x F.root z U := by
  let twin : Heads.Outside U := ⟨Fin.last n,mem_compl.mpr hl⟩
  have he : 0 < Retention.eta z := by rw [Retention.threshold]; linarith [hz.1]
  have he' : Retention.eta z < 2 := by rw [Retention.threshold]; linarith [hz.2]
  have picked : ∀ t, Q.scan.picked (Q.atWall p U) t →
      ∃ j, t.val.2 = .inr j ∧ t.val.1.fst = p ∧ outer H t.val.1 \ inner H t.val.1 = U ∧
        j ∈ Q.add t.val.1 := by
    rintro ⟨⟨r,b⟩,hy,one,off⟩ ⟨⟨hb,hp,hw⟩,_⟩
    cases b with
    | inl l => simp [Program.scan] at hb
    | inr j => exact ⟨j,rfl,hp,hw,off⟩
  have eligible : ∀ (r : Rows S) j, j ∈ Q.add r →
      (F.scope j).counts F.parent r.fst ∧ (F.edge j).1 ∈ inner H r ∧ (F.edge j).2 ∉ outer H r := by
    intro r j hj
    exact (incidence_one r j).mp (Q.eligible _ j hj)
  have headv : ∀ (r : Rows S) j, j ∈ Q.add r → outer H r \ inner H r = U →
      (supplyHead (F := F) U twin (.inr j)).val = (F.edge j).1 := by
    intro r j hj hw
    have h : (F.edge j).1 ∈ Uᶜ := by
      rw [mem_compl,← hw,mem_sdiff,not_and,not_not]
      exact fun _ => (eligible r j hj).2.1
    simp only [supplyHead,dite_eq_left h]
  unfold volumeCap
  refine Heads.Scan.discarded_on U Q.scan (Q.atWall p U) (supplyHead (F := F) U twin) (Q.shore U)
    (split_feasible hx F.root) hU twin ?_ he.le he' ?_ ?_ ?_
  · intro t h
    have := (mem_filter.mp h).2
    exact (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below _) (H.expand_sub this))
  · intro t ht
    obtain ⟨j,hb,_,hw,hj⟩ := picked t ht
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    change (supplyHead (F := F) U twin t.val.2).val ∈ inner H t.val.1
    rw [hb,headv _ j hj hw]
    exact (eligible _ j hj).2.1
  · intro t ht u hut hu hm
    obtain ⟨j,hb,hp,hw,hj⟩ := picked t ht
    obtain ⟨k,hk,hkp,hkw,hkj⟩ := picked u hu
    have hm' := (mem_filter.mp hm).2
    change (supplyHead (F := F) U twin u.val.2).val ∈ inner H t.val.1 at hm'
    rw [hk,headv _ k hkj hkw] at hm'
    obtain ⟨cnt,hh,ht'⟩ := eligible _ k hkj
    have back := back_tail D ok (by convert la) u.2.1 t.2.1 (ord.rows u t hut) hh ht' hm'
    have cnt' : (F.scope k).counts F.parent t.val.1.fst := by
      rw [hp,← hkp]
      exact cnt
    change incidence S (F.arcs H) F.target (.inl t.val.1) (A.label u.val.2) = 1
    rw [hk]
    exact (incidence_one _ _).mpr ⟨cnt',hm',back⟩
  · intro t ht
    obtain ⟨j,hb,hp,hw,hj⟩ := picked t ht
    obtain ⟨⟨⟨q,X⟩,b⟩,hy,one,off⟩ := t
    simp only at hb hw
    subst hb
    rw [ground_shore,ground_rest]
    have valid : X.val.Valid (D.adj q) := (ok q X.val).mp X.property
    have sub : inner H (⟨q,X⟩ : Rows S) ⊆ outer H ⟨q,X⟩ := H.expands valid.1.sub
    have e1 : inner H (⟨q,X⟩ : Rows S) \ U = inner H ⟨q,X⟩ := by
      rw [← hw]
      ext v
      simp only [mem_sdiff]
      tauto
    have e2 : U ∪ inner H (⟨q,X⟩ : Rows S) = outer H ⟨q,X⟩ := by
      rw [← hw,sdiff_union_of_subset sub]
    rw [e1,e2]
    have eq : 2 / (2 - Retention.eta z) = factor z := by
      unfold factor
      field_simp
    rw [eq]
    have last : Fin.last n ∉ inner H (⟨q,X⟩ : Rows S) := fun h =>
      (D.exterior _).mpr rfl ((H.order _ _).mpr (D.below q) (H.expand_sub h))
    rw [← incoming_eq x F.root (factor z) last]
    have c1 : incoming x F.root (factor z) (inner H (⟨q,X⟩ : Rows S)) (outer H ⟨q,X⟩) ≤
        (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) +
          ∑ l ∈ A.losses H X.val, A.weight l := by
      have h := A.comparison H S hx hz q X
      rw [← removed,← A.exactly H X.val] at h
      exact h
    have c2 : (incidence S (F.arcs H) F.target *ᵥ A.start z) (.inl ⟨q,X⟩) ≤
        A.baseRow H S z Q.initial (.inl ⟨q,X⟩) := by
      rw [baseRow,mulVec_add,Pi.add_apply]
      exact le_add_of_nonneg_right (nonneg_row S F H Q.nn _)
    set t : Q.events := ⟨(⟨q,X⟩,.inr j),hy,one,off⟩
    have pos : 0 < Q.scan.buy t := ht.2
    have c3 : (∑ k ∈ A.losses H X.val, A.weight k) ≤
        Q.scan.through Q.scan.buy t (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) := by
      have e := Q.scan.earlier_sum pos ((A.losses H X.val).map ⟨Sum.inl,Sum.inl_injective⟩)
        (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) ?_
      · rw [sum_map] at e
        exact e
      intro b hb
      obtain ⟨k,hk,rfl⟩ := mem_map.mp hb
      refine ⟨⟨rfl,A.entry H X.val hk⟩,⟨⟨(⟨q,X⟩,.inl k),hy,one,hk⟩,?_,rfl,rfl⟩⟩
      have ne := Diagram.tail_ne D k.1
      exact ord.labels ⟨(⟨q,X⟩,.inl k),hy,one,hk⟩ t rfl
        ⟨empty_subset _,fun h => by
          obtain ⟨v,hv⟩ := ne
          exact notMem_empty v (h hv)⟩
    have c4 : Q.scan.through Q.scan.buy t (fun b => b.isLeft ∧ Q.scan.enters (Q.scan.row t) b) ≤
        Q.scan.amountOn (fun u => ¬ Q.atWall p U u ∧ Q.scan.enters (Q.scan.row t) (Q.scan.atom u)) t := by
      unfold Heads.Scan.through Heads.Scan.amountOn
      refine sum_le_sum fun u _ => ?_
      by_cases h : u ≤ t ∧ (Q.scan.atom u).isLeft ∧ Q.scan.enters (Q.scan.row t) (Q.scan.atom u)
      · have hn : ¬ Q.atWall p U u := fun g => by
          have h1 := g.1
          have h2 := h.2.1
          cases hb : Q.scan.atom u <;> simp_all
        simp only [h,hn,not_false_eq_true,and_self,↓reduceIte,le_refl]
      · rw [ite_eq_right (by tauto)]
        split_ifs
        · exact Q.scan.nonneg u
        · exact le_rfl
    change _ ≤ A.baseRow H S z Q.initial (.inl ⟨q,X⟩) + _
    linarith only [c1,c2,c3,c4]

end Program
end Reservations.Purchase.Offer.PrimaryFlow
