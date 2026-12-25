import Reservations.OriginalGeometry
import Reservations.Selection

/-!
# Ordering the chords by original ancestry

Original cells are laminar. A group chord uses a tree edge of another
group only if both ends of that tree edge lie in one original cell of
the chord. The other group has strictly smaller combined cell size.
-/
noncomputable section
namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy
open scoped Classical
set_option maxHeartbeats 1200000

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)

def Nested : Prop :=
  ∀ i b k a, ∀ x ∈ D.region i b, x ∈ D.region k a →
    D.region i b ⊆ D.region k a ∨ D.region k a ⊆ D.region i b

def size (i : I) := (D.region i false ∪ D.region i true).toFinset.card

theorem size_le (i : I) : D.size i ≤ n + 1 := by
  simpa only [size,Fintype.card_fin] using
    card_le_univ (D.region i false ∪ D.region i true).toFinset

variable [Fintype I] [Fintype C]
    {c : Edge n → ℝ} {cost : C → ℝ} {x : C → ℝ} {take : Dir I ↪ Units x}
    {M : Packets c x take cost} (m : F.Issued M) (r : F.Root M)

theorem ends (i : I) (b : Bool) :
    ((m.physical r).basis.primary i b).1 ∈ D.region i b ∧
    ((m.physical r).basis.primary i b).2 ∈ D.region i (!b) := by
  have eq : (m.physical r).basis.primary i b = F.edge (take (i,b)).1 := m.main_eq _ (i,b)
  rw [eq]
  obtain ⟨ha,hb⟩ := D.eligible _ _ _ _ (m.main (i,b))
  exact ⟨D.contained _ _ _ ha,hb⟩

theorem smaller (lam : D.Nested) (i k : I) (b : Bool)
    (h1 : ((m.physical r).basis.left i).1 ∈ D.region k b)
    (h2 : ((m.physical r).basis.left i).2 ∈ D.region k b) :
    D.size i < D.size k := by
  obtain ⟨a,t⟩ := D.ends m r i false
  have sub : D.region i false ∪ D.region i true ⊆ D.region k b := by
    apply Set.union_subset
    · exact (lam _ _ _ _ _ a h1).resolve_right (fun h =>
        Set.disjoint_left.mp (D.disjoint i) t (h h2))
    · exact (lam i true _ _ _ t h2).resolve_right (fun h =>
        Set.disjoint_left.mp (D.disjoint i) (h h1) a)
  apply card_lt_card
  constructor
  · intro z hz
    have hh := sub (Set.mem_toFinset.mp hz)
    apply Set.mem_toFinset.mpr
    cases b
    · exact .inl hh
    · exact .inr hh
  · intro rev
    have ht := (D.ends m r k (!b)).1
    apply Set.disjoint_left.mp (D.sides k b) _ ht
    apply sub
    apply Set.mem_toFinset.mp
    apply rev
    apply Set.mem_toFinset.mpr
    cases b
    · exact .inr ht
    · exact .inl ht

variable {s : Physical.Sides (I := I) (n := n)}

theorem later_zero (lam : D.Nested) (cut : (m.physical r).Elementary s)
    (i k : I) (ne : k ≠ i) (order : D.size k ≤ D.size i) :
    ((m.physical r).rows s).left i (.inl k) = 0 := by
  let A := m.physical r
  let f := s (some i)
  have other (l : I) (hl : l ≠ i) : f (A.basis.left l).1 = f (A.basis.left l).2 :=
    sub_eq_zero.mp ((cut (some i) (some l)).trans (ite_eq_right (by simpa using hl)))
  have eq (b : Bool) : ∀ u ∈ D.region k b, ∀ v ∈ D.region k b, f u = f v := by
    apply ((D.original k b).tree m r).holds (R := fun u v => f u = f v)
      ⟨fun _ => rfl,Eq.symm,Eq.trans⟩
    intro j hj hk
    apply other
    rintro rfl
    exact order.not_gt (D.smaller m r lam _ k b hj hk)
  obtain ⟨x1,x2⟩ := D.ends m r k false
  obtain ⟨y1,y2⟩ := D.ends m r k true
  apply sub_eq_zero.mpr
  exact (eq true _ y1 _ x2).trans ((other k ne).symm.trans (eq false _ x1 _ y2))


def place (i : I) := (n + 1 - D.size i) * Fintype.card I + (Fintype.equivFin I i).val

omit [Fintype C] in
theorem earlier {i k : I} (h : D.size i < D.size k) : D.place k < D.place i := by
  have hk := D.size_le k
  have hm := Nat.mul_le_mul_right (Fintype.card I)
    (show n+1-D.size k+1 ≤ n+1-D.size i by omega)
  rw [Nat.succ_mul] at hm
  have he := (Fintype.equivFin I k).isLt
  unfold place
  omega

omit [Fintype C] in
theorem place_injective : Function.Injective D.place := by
  intro i k h
  rcases lt_trichotomy (D.size i) (D.size k) with lt|eq|gt
  · exact False.elim ((D.earlier lt).ne h.symm)
  · unfold place at h
    rw [eq] at h
    exact (Fintype.equivFin I).injective (Fin.ext (Nat.add_left_cancel h))
  · exact False.elim ((D.earlier gt).ne h)

/-- The gaps in this indexing are allowed to be zero linear tests.
Every extra chord comes first. -/
def index (j : (m.physical r).Chord) : ℕ :=
  Sum.elim (fun i => Fintype.card (F.Slot take) + D.place i)
    (fun e => (Fintype.equivFin (F.Slot take) e.val).val) j

theorem index_injective : Function.Injective (D.index m r) := by
  rintro (i|a) (k|b) he <;> simp only [index, Sum.elim_inl,Sum.elim_inr] at he
  · exact congrArg Sum.inl (D.place_injective (Nat.add_left_cancel he))
  · have hh := (Fintype.equivFin (F.Slot take) b.val).isLt
    omega
  · have hh := (Fintype.equivFin (F.Slot take) a.val).isLt
    omega
  · exact congrArg Sum.inr (Subtype.ext ((Fintype.equivFin _).injective (Fin.ext he)))

theorem triangular (lam : D.Nested) (cut : (m.physical r).Elementary s)
    (i : I) (j : (m.physical r).Chord) (lt : D.index m r (.inl i) < D.index m r j) :
    ((m.physical r).rows s).left i j = 0 ∧ ((m.physical r).rows s).right i j = 0 := by
  cases j with
  | inr e =>
    have hh := (Fintype.equivFin (F.Slot take) e.val).isLt
    simp only [index,Sum.elim_inl,Sum.elim_inr] at lt
    omega
  | inl k =>
    have ne : k ≠ i := by rintro rfl; exact lt_irrefl _ lt
    have order : D.size k ≤ D.size i := by
      simp only [index,Sum.elim_inl, Nat.add_lt_add_iff_left] at lt
      exact le_of_not_gt fun h => (D.earlier h).not_ge lt.le
    exact ⟨D.later_zero m r lam cut i k ne order,by
      simp [Physical.rows,edgeRows,Physical.basis,ne]⟩

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Purchase.Offer.Diagram.triangular
