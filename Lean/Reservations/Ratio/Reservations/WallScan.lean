import Reservations.RestoreLabels

/-!
# Running the ordered scan on the actual wall rows
Each candidate is either a reversible primary portion or a supplementary
column. The latter has unit capacity, since a wall demands only one.
-/
noncomputable section
namespace Reservations.Purchase.Offer.PrimaryFlow
open Finset TSPGap Cover Hierarchy Multi Wall Matrix Twins
open scoped Classical
set_option maxHeartbeats 2000000
variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
   {F : Offer n I P C} {H : Cells (Cities n) V} {x c : Edge n → ℝ} {s : I → ℝ}
   [Fintype I] [DecidableEq I] [Fintype C] [∀ q, DecidableEq (V q)]
   {S : ∀ q, Finset (Test (V q))} (A : PrimaryFlow F x c s) {z : ℝ}

abbrev Token (n : ℕ) (I C : Type) := LabelPart n I ⊕ C

def label : Token n I C → C := Sum.elim A.column id
def stock : Token n I C → ℝ := Sum.elim A.weight (fun _ => 1)

def baseRow (A : PrimaryFlow F x c s) (H : Cells (Cities n) V)
    (S : ∀ q, Finset (Test (V q))) (z : ℝ) (initial : C → ℝ) :=
  incidence S (F.arcs H) F.target *ᵥ (A.start z + initial)

structure Program (A : PrimaryFlow F x c s) (H : Cells (Cities n) V)
    (S : ∀ q, Finset (Test (V q))) (z : ℝ) (y : Rows S ⊕ Dir I → ℝ) where
  initial : C → ℝ
  nn : 0 ≤ initial
  add : Rows S → Finset C
  eligible : ∀ r j, j ∈ add r → incidence S (F.arcs H) F.target (.inl r) j = 1
  reserve : ∀ q (X : ↥(S q)), 0 < y (.inl ⟨q,X⟩) → X.val.wallSize = 1 →
    2 + Retention.eta z < cutSum (splitPoint x F.root) (H.expand X.val.outside \ H.expand X.val.inside) →
    A.baseRow H S z initial (.inl ⟨q,X⟩) + A.removed H X.val < 1 → (add ⟨q,X⟩).Nonempty

namespace Program
variable {A} {y : Rows S ⊕ Dir I → ℝ} (Q : A.Program H S z y)

def offered (r : Rows S) (b : Token n I C) : Prop :=
  match b with
  | .inl l => l ∈ A.losses H r.snd.val
  | .inr j => j ∈ Q.add r

abbrev events :=
  {e : Rows S × Token n I C // 0 < y (.inl e.1) ∧ e.1.snd.val.wallSize = 1 ∧ Q.offered e.1 e.2}

def scan : Heads.Scan Q.events (Rows S ⊕ Dir I) (Token n I C) where
  row t := .inl t.val.1
  atom t := t.val.2
  enters i b := incidence S (F.arcs H) F.target i (A.label b) = 1
  hit := by
    rintro ⟨⟨⟨q,X⟩,l|j⟩,_,_,h⟩
    · exact A.entry H X.val h
    · exact Q.eligible _ _ h
  capacity := A.stock
  nn := by
    rintro (l|j)
    · exact A.nn _ _ _
    · exact zero_le_one
  initial := A.baseRow H S z Q.initial

theorem coeff (i : Rows S ⊕ Dir I) (b : Token n I C) :
    incidence S (F.arcs H) F.target i (A.label b) =
       if Q.scan.enters i b then 1 else 0 := by
  rcases Multi.binary (S := S) (arcs := F.arcs H) (target := F.target) i (A.label b) with h|h <;>
    simp [scan,h]

variable [Fintype P] [LinearOrder Q.events]

theorem recovered (q : P) (X : ↥(S q)) (hi : 0 < y (.inl ⟨q,X⟩)) (hw : X.val.wallSize = 1) :
    min (A.removed H X.val) (1 - A.baseRow H S z Q.initial (.inl ⟨q,X⟩)) ≤
    (incidence S (F.arcs H) F.target *ᵥ Q.scan.issue A.label) (.inl ⟨q,X⟩) := by
  let B : LabelPart n I ↪ Token n I C := ⟨Sum.inl,Sum.inl_injective⟩
  let R := (A.losses H X.val).map B
  rw [Q.scan.contribution _ _ Q.coeff,min_comm]
  have eq : A.removed H X.val = ∑ b ∈ R, Q.scan.capacity b := by
    unfold R
    rw [sum_map,← A.exactly]
    rfl
  rw [eq]
  refine Q.scan.restore _ R ?_
  intro b hb
  obtain ⟨l,hl,rfl⟩ := mem_map.mp hb
  exact ⟨⟨(⟨q,X⟩,B l),hi,hw,hl⟩,rfl,rfl⟩

theorem topup (q : P) (X : ↥(S q)) (hi : 0 < y (.inl ⟨q,X⟩)) (hw : X.val.wallSize = 1)
    (j : C) (hj : j ∈ Q.add ⟨q,X⟩) :
    min 1 (1 - A.baseRow H S z Q.initial (.inl ⟨q,X⟩)) ≤
    (incidence S (F.arcs H) F.target *ᵥ Q.scan.issue A.label) (.inl ⟨q,X⟩) := by
  rw [Q.scan.contribution _ _ Q.coeff,min_comm]
  have h := Q.scan.restore (.inl ⟨q,X⟩) {Sum.inr j} (by
    intro b h
    rw [mem_singleton.mp h]
    exact ⟨⟨(⟨q,X⟩,.inr j),hi,hw,hj⟩,rfl,rfl⟩)
  rw [sum_singleton] at h
  exact h

def corrected (hx : x ∈ subtourLP n) (hz : z ∈ Set.Ioo (0:ℝ) 1) : A.Restore H S z y where
  restore := Q.scan.issue A.label
  special := Q.initial
  nn := Q.scan.issue_nn _
  nn' := Q.nn
  reclassified := by
    intro q X hi hw
    have h := Q.recovered q X hi hw
    rw [baseRow,mulVec_add,Pi.add_apply,← sub_sub] at h
    exact h
  deficient := by
    intro q X hi hw he
    have h := Q.recovered q X hi hw
    let i : Rows S ⊕ Dir I := .inl ⟨q,X⟩
    have nn := nonneg_row S F H (add_nonneg (A.nonnegative hx hz) Q.nn) i
    have sat : 1 - A.baseRow H S z Q.initial i ≤
        (incidence S (F.arcs H) F.target *ᵥ Q.scan.issue A.label) i := by
      by_contra! bad
      have low := (min_le_iff.mp h).resolve_right bad.not_ge
      have lt : A.baseRow H S z Q.initial i + A.removed H X.val < 1 := by
        unfold i at bad ⊢
        linarith only [bad,low]
      obtain ⟨j,hj⟩ := Q.reserve q X hi hw he lt
      have ht := Q.topup q X hi hw j hj
      apply bad.not_ge
      exact (le_min (sub_le_self _ nn) le_rfl).trans ht
    refine (min_le_right _ _).trans ?_
    unfold baseRow i at sat
    rw [mulVec_add,Pi.add_apply] at sat
    linarith only [sat]

end Program
end Reservations.Purchase.Offer.PrimaryFlow
