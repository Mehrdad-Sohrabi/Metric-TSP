import Reservations.Cographic
import Reservations.CycleOrder
import Reservations.Biased

/-!
# The actual selection system of the split occurrence graph

The owners are representatives of the distinct nonzero group sums outside
the ordinary rows. Coordinate tests are supplied at every chord index.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Selection
open scoped Classical
set_option maxHeartbeats 1200000

variable {V I J : Type}

def testAt (idx : J → ℕ) (k : ℕ) : (J → F) →ₗ[F] F :=
  if h : ∃ j, idx j = k then LinearMap.proj h.choose else 0

theorem at_index {idx : J → ℕ} (hi : Function.Injective idx) (j : J) (f : J → F) :
    testAt idx (idx j) f = f j := by
  have h : ∃ i, idx i = idx j := ⟨j,rfl⟩
  simp only [testAt,dite_eq_left h,hi h.choose_spec]
  rfl

variable (B : Basis V I J) (s : Option I → V → F)


def primaryRow (i : I) := raw s B.chord (.inl (some i))
def partnerRow (i : I) := raw s B.chord (.inr (B.partner i))
def groupSum (i : I) := primaryRow B s i + partnerRow B s i

def Eligible (r : J → F) : Prop :=
  (∃ i, groupSum B s i = r) ∧ (∀ k, raw s B.chord k ≠ r)

abbrev Owners := {r // Eligible B s r}

def owner (j : Owners B s) : I := j.property.1.choose

theorem owner_value (j : Owners B s) : groupSum B s (owner B s j) = j.val :=
  j.property.1.choose_spec

theorem owner_injective : Function.Injective (owner B s) := by
  intro j k h
  exact Subtype.ext ((owner_value B s j).symm.trans ((congrArg (groupSum B s) h).trans
    (owner_value B s k)))

structure Order (idx : J → ℕ) : Prop where
  inj : Function.Injective idx
  partner : Function.Injective B.partner
  pair : ∀ i, primaryRow B s i (B.partner i) = 1
  later : ∀ i j, idx (B.partner i) < idx j → primaryRow B s i j = 0

variable [Fintype J] {B s} {idx : J → ℕ} (o : Order B s idx)

def Order.system (o : Order B s idx) :
    Selection.System (Option I ⊕ J) (Owners B s) (J → F) where
  raw := raw s B.chord
  p j := .inl (some (owner B s j))
  v j := .inr (B.partner (owner B s j))
  ht j := idx (B.partner (owner B s j))
  n := univ.sup idx + 1
  test := testAt idx
  bound _ := Nat.lt_succ_of_le (le_sup (mem_univ _))
  inj _ _ h := owner_injective _ _ (o.partner (o.inj h))
  first j := by rw [at_index o.inj]; exact o.pair _
  second j := by rw [at_index o.inj]; simp [raw]
  later j k hk := by
    by_cases h : ∃ l, idx l = k
    · obtain ⟨l,rfl⟩ := h
      rw [at_index o.inj,at_index o.inj]
      have ne : l ≠ B.partner (owner B s j) := by rintro rfl; exact lt_irrefl _ hk
      exact ⟨o.later _ _ hk,by simp [raw,ne]⟩
    · simp [testAt,h]

theorem Order.coordinates : o.system.Coordinates := by
  intro a ha
  have hn : (univ.filter fun j => a j ≠ 0).Nonempty := by
    by_contra bad
    exact ha (funext fun j => by
      by_contra ne
      exact bad ⟨j,mem_filter.mpr ⟨mem_univ _,ne⟩⟩)
  obtain ⟨j,hj,hmax⟩ := exists_max_image _ idx hn
  refine ⟨idx j,?_,?_⟩
  · intro k hk
    change testAt idx k a = 0
    by_cases h : ∃ l, idx l = k
    · obtain ⟨l,rfl⟩ := h
      rw [at_index o.inj]
      by_contra ne
      exact (Nat.not_lt_of_ge (hmax l (mem_filter.mpr ⟨mem_univ _,ne⟩))) hk
    · simp [testAt,h]
  · change testAt idx (idx j) a = 1
    rw [at_index o.inj]
    exact (Parity.binary _).resolve_left (mem_filter.mp hj).2

theorem Order.mark (j : Owners B s) : o.system.mark j = j.val := owner_value _ _ _

theorem Order.distinct (nz : ∀ i, groupSum B s i ≠ 0) : o.system.Distinct := by
  refine ⟨fun j => nz (owner B s j),?_,?_⟩
  · intro j i b h
    rw [o.mark] at h
    exact j.property.2 (o.system.slot i b) h.symm
  · intro i j h
    rw [o.mark,o.mark] at h
    exact Subtype.ext h

section PhysicalRows
variable {n : ℕ} {K E : Type} {G : Groups n I K} (A : Physical G E)
    (f : Physical.Sides (I := I) (n := n))

theorem sum_eq (i : I) : groupSum A.basis f i = (A.rows f).mark i := by
  funext j
  simp only [groupSum,Pi.add_apply,primaryRow,partnerRow,raw,Sum.elim_inl,Sum.elim_inr,Physical.rows,edgeRows]
  exact (by decide : ∀ a b : F, a+b=a-b) _ _

theorem ordinary_in (u : A.Chord → F) (h : (A.rows f).Ordinary u) :
    ∃ e, raw f A.basis.chord e = u := by
  rcases h with ⟨i,rfl⟩|⟨i,rfl⟩|⟨k,rfl⟩
  · exact ⟨.inl (some i),rfl⟩
  · exact ⟨.inr (.inl i),rfl⟩
  · by_cases h : A.keep k = A.root
    · refine ⟨.inl none,?_⟩
      funext j
      cases j with
      | inl i => simp [raw,Physical.rows,edgeRows,Physical.extraRow,h]
      | inr e => simp [raw,Physical.rows,edgeRows,Physical.extraRow,h,Ne.symm e.property]
    · refine ⟨.inr (.inr ⟨A.keep k,h⟩),?_⟩
      funext j
      cases j with
      | inl i => simp [raw,Physical.rows,edgeRows,Physical.extraRow,h]
      | inr e => simp [raw,Physical.rows,edgeRows,Physical.extraRow,h,Subtype.ext_iff,eq_comm]

theorem nonzero (hs : A.basis.Deletable) (cut : A.Elementary f) (i : I) :
    groupSum A.basis f i ≠ 0 := by
  rw [sum_eq]
  have hf : A.basis.Fundamental (A.rows f) column :=
    fundamental _ _ cut _
  exact marks_ne_zero (A.rows f) column at_zero (at_mark _ _ _ _ _)
    (A.basis.separates _ _ hs hf) i

end PhysicalRows

omit [Fintype J] in
theorem mask_value (l : List J) (u : J → F) :
    mask column l u = asBool ((l.map u).sum) := by
  induction l with
  | nil => simp [mask,asBool]
  | cons j l ih =>
    have xor : ∀ x y : F, (asBool x ^^ asBool y) = asBool (x+y) := by decide
    simp only [mask, ih, List.map_cons, List.sum_cons, column,xor]

/-- A linear functional on chord rows is exactly a list of chords. -/
theorem functional_mask (y : (J → F) →ₗ[F] F) :
    ∃ l, ∀ u, mask column l u = asBool (y u) := by
  let e : J → J → F := fun j k => if k=j then 1 else 0
  let S := univ.filter (fun j => y (e j) = 1)
  refine ⟨S.toList,fun u => ?_⟩
  have eq : ∑ j, u j • e j = u := by
    funext k
    simp [Finset.sum_apply,e,mul_ite]
  have h := congrArg y eq
  rw [map_sum] at h
  simp only [map_smul,smul_eq_mul] at h
  rw [mask_value]
  apply congrArg asBool
  have sum : (S.toList.map u).sum = ∑ i ∈ S,u i := by simp
  rw [sum,← h]
  unfold S
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases Parity.binary (y (e i)) with hi|hi <;> simp [hi]

end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy
open scoped Classical
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C]
    {c : Edge n → ℝ} {cost : C → ℝ} {x : C → ℝ} {take : Dir I ↪ Units x}
    {M : Packets c x take cost} (m : F.Issued M) (r : F.Root M)
    {s : Physical.Sides (I := I) (n := n)}

theorem ordered (lam : D.Nested) (span : Spans M.groups Set.univ)
    (cut : (m.physical r).Elementary s) :
    CycleTree.Order (m.physical r).basis s (D.index m r) := by
  refine ⟨D.index_injective m r,fun _ _ h => Sum.inl.inj h,?_,?_⟩
  · intro i
    exact (Parity.binary _).resolve_left ((m.physical r).pair_crosses span cut i)
  · intro i j h
    exact (D.triangular m r lam cut i j h).1

end Reservations.Purchase.Offer.Diagram
#print axioms Reservations.Cover.CycleTree.Order.distinct
#print axioms Reservations.Cover.CycleTree.functional_mask
#print axioms Reservations.Purchase.Offer.Diagram.ordered

namespace Reservations.Cover.CycleTree.Physical
open Finset TSPGap
open scoped Classical
variable {n : ℕ} {I K E : Type} {G : Groups n I K} (A : Physical G E)
    {f : Sides (I := I) (n := n)} {idx : A.Chord → ℕ}
    (o : CycleTree.Order A.basis f idx)

theorem mark_in [Fintype I] [Fintype E] (i : I)
    (outside : ∀ k, o.system.raw k ≠ (A.rows f).mark i) :
    ∃ j, o.system.mark j = (A.rows f).mark i := by
  let j : Owners A.basis f := ⟨(A.rows f).mark i,⟨i,sum_eq _ _ _⟩,outside⟩
  exact ⟨j,o.mark j⟩

theorem system_cographic [Fintype I] [Fintype E] (span : Spans G Set.univ)
    (cut : A.Elementary f) :
    Parity.Cographic (graph (labels A.basis.tree A.basis.chord))
      (embed (labels A.basis.tree A.basis.chord)) o.system.raw := by
  have h := cographic A.basis.tree A.basis.chord (A.connected span) f (by
    intro i k
    rw [cut]
    split <;> simp_all)
  convert h using 1
  rfl

theorem system_distinct [Fintype I] [Fintype E] (del : A.basis.Deletable)
    (cut : A.Elementary f) : o.system.Distinct :=
  o.distinct (nonzero A f del cut)

end Reservations.Cover.CycleTree.Physical
#print axioms Reservations.Cover.CycleTree.Physical.system_cographic
#print axioms Reservations.Cover.CycleTree.Physical.system_distinct
