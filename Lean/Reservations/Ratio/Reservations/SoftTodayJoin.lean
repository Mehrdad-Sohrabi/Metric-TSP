import Reservations.SoftTodayLaw

/-!
# Coupling two laws along an adjacent separator

The same one-bit and two-bit moments determine all four cells on a shared
edge. We use the product of the conditional laws within each such cell.
The proof includes separators having cells of probability zero.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon
set_option maxHeartbeats 2200000
variable {V ι κ : Type} [Fintype ι] [Fintype κ]
  {D L R : Finset V} {G : V → V → Prop} {x : V → ℝ} {d : V → V → ℝ}
  {a b : V}

namespace Law
variable (A : Law V ι) (B : Law V κ) (a b : V)

def fiber (u v : Bool) := cell A.w (A.bit a) (A.bit b) u v

theorem le_fiber (i : ι) : A.w i ≤ A.fiber a b (A.bit a i) (A.bit b i) := by
  have h := single_le_sum (s:=univ)
    (f:=fun j => if A.bit a j = A.bit a i ∧ A.bit b j = A.bit b i then A.w j else 0)
    (fun j _ => by split; exact A.nonneg _; exact le_rfl) (mem_univ i)
  rw [ite_eq_left ⟨rfl,rfl⟩] at h
  exact h

def coupling (p : ι × κ) :=
  if B.bit a p.2 = A.bit a p.1 ∧ B.bit b p.2 = A.bit b p.1 then
    A.w p.1 / A.fiber a b (A.bit a p.1) (A.bit b p.1) * B.w p.2 else 0

theorem coupling_nn (p : ι × κ) : 0 ≤ A.coupling B a b p := by
  unfold coupling
  split
  · exact mul_nonneg (div_nonneg (A.nonneg _) ((A.nonneg _).trans (A.le_fiber ..))) (B.nonneg _)
  exact le_rfl

theorem row (h : ∀ u v, A.fiber a b u v = B.fiber a b u v) (i : ι) :
    ∑ j, A.coupling B a b (i,j) = A.w i := by
  have h₁ : (∑ j, A.coupling B a b (i,j)) =
      A.w i / A.fiber a b (A.bit a i) (A.bit b i) * B.fiber a b (A.bit a i) (A.bit b i) := by
    conv_rhs => rhs; unfold fiber cell
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    simp only [coupling,mul_ite,mul_zero]
  rw [h₁,← h]
  rcases (A.nonneg i).eq_or_lt with hi|hi
  · simp [← hi]
  exact div_mul_cancel₀ _ (hi.trans_le (A.le_fiber ..)).ne'

theorem column (h : ∀ u v, A.fiber a b u v = B.fiber a b u v) (j : κ) :
    ∑ i, A.coupling B a b (i,j) = B.w j := by
  refine Eq.trans ?_ (B.row A a b (fun _ _ => (h _ _).symm) j)
  refine sum_congr rfl fun i _ => ?_
  simp only [coupling]
  split
  next he =>
    rw [ite_eq_left (And.intro he.1.symm he.2.symm),h,he.1,he.2]
    ring
  next he => exact (ite_eq_right (fun p => he ⟨p.1.symm,p.2.symm⟩)).symm

theorem combined (h : ∀ u v, A.fiber a b u v = B.fiber a b u v)
    (P : V → Prop)
    (hp : ∀ i ∈ L, ¬ P i → i = a ∨ i = b)
    (hq : ∀ i ∈ R, P i → i = a ∨ i = b) :
    ∃ M : Law V (ι × κ),
      (∀ i ∈ L, mass M.w (M.bit i) = mass A.w (A.bit i)) ∧
      (∀ i ∈ L, ∀ j ∈ L, pair M.w (M.bit i) (M.bit j) = pair A.w (A.bit i) (A.bit j)) ∧
      (∀ i ∈ R, mass M.w (M.bit i) = mass B.w (B.bit i)) ∧
      (∀ i ∈ R, ∀ j ∈ R, pair M.w (M.bit i) (M.bit j) = pair B.w (B.bit i) (B.bit j)) := by
  let M : Law V (ι × κ) := ⟨A.coupling B a b,
    fun i z => if P i then A.bit i z.1 else B.bit i z.2, A.coupling_nn B a b,
    by rw [Fintype.sum_prod_type];simp_rw [A.row B a b h];exact A.unit⟩
  have same (p : ι × κ) (hn : M.w p ≠ 0) :
      B.bit a p.2 = A.bit a p.1 ∧ B.bit b p.2 = A.bit b p.1 := by
    by_contra no
    exact hn (ite_eq_right no)
  have left (i) (hi : i ∈ L) (p) (hn : M.w p ≠ 0) : M.bit i p = A.bit i p.1 := by
    change (if P i then A.bit i p.1 else B.bit i p.2) = _
    split
    · rfl
    next u =>
      rcases hp i hi u with rfl|rfl
      · exact (same p hn).1
      exact (same p hn).2
  have right (i) (hi : i ∈ R) (p) (hn : M.w p ≠ 0) : M.bit i p = B.bit i p.2 := by
    change (if P i then A.bit i p.1 else B.bit i p.2) = _
    split
    next u =>
      rcases hq i hi u with rfl|rfl
      · exact (same p hn).1.symm
      exact (same p hn).2.symm
    rfl
  have fst (f : ι × κ → Bool) (g : ι → Bool)
      (eq : ∀ p, M.w p ≠ 0 → f p = g p.1) : mass M.w f = mass A.w g := by
    rw [mass,Fintype.sum_prod_type,mass]
    refine sum_congr rfl fun i _ => ?_
    rw [← A.row B a b h i,ite_sum_zero]
    refine sum_congr rfl fun j _ => ?_
    by_cases hz : M.w (i,j) = 0
    · change (if _ then _ else _) = if _ then M.w (i,j) else _
      simp [hz]
    rw [eq _ hz]
  have snd (f : ι × κ → Bool) (g : κ → Bool)
      (eq : ∀ p, M.w p ≠ 0 → f p = g p.2) : mass M.w f = mass B.w g := by
    rw [mass,Fintype.sum_prod_type,sum_comm,mass]
    refine sum_congr rfl fun j _ => ?_
    rw [← A.column B a b h j,ite_sum_zero]
    refine sum_congr rfl fun i _ => ?_
    by_cases hz : M.w (i,j) = 0
    · change (if _ then _ else _) = if _ then M.w (i,j) else _
      simp [hz]
    rw [eq _ hz]
  refine ⟨M,fun i hi => fst _ _ (left _ hi),?_,fun i hi => snd _ _ (right _ hi),?_⟩
  · intro i hi j hj
    apply fst
    intro p hn
    rw [left _ hi _ hn,left _ hj _ hn]
  intro i hi j hj
  apply snd
  intro p hn
  rw [right _ hi _ hn,right _ hj _ hn]
end Law

theorem join (h : Realized L G x d) (h' : Realized R G x d)
    (al : a ∈ L) (bl : b ∈ L) (ar : a ∈ R) (br : b ∈ R) (e : G a b)
    (P : V → Prop)
    (hp : ∀ i ∈ L, ¬ P i → i = a ∨ i = b)
    (hq : ∀ i ∈ R, P i → i = a ∨ i = b)
    (cover : ∀ i ∈ D, i ∈ L ∨ i ∈ R)
    (edges : ∀ i ∈ D, ∀ j ∈ D, G i j → (i ∈ L ∧ j ∈ L) ∨ (i ∈ R ∧ j ∈ R)) :
    Realized D G x d := by
  obtain ⟨ι,iA,A,left⟩ := h
  obtain ⟨κ,iB,B,right⟩ := h'
  have same : ∀ u v, A.fiber a b u v = B.fiber a b u v := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := four A.w (A.bit a) (A.bit b)
    obtain ⟨g₁,g₂,g₃,g₄⟩ := four B.w (B.bit a) (B.bit b)
    rw [A.unit] at h₁
    rw [B.unit] at g₁
    rw [left.1 _ al] at h₂
    rw [left.1 _ bl] at h₃
    rw [left.2 _ al _ bl e] at h₄
    rw [right.1 _ ar] at g₂
    rw [right.1 _ br] at g₃
    rw [right.2 _ ar _ br e] at g₄
    intro u v
    unfold Law.fiber
    cases u <;> cases v <;> linarith only [h₁,h₂,h₃,h₄,g₁,g₂,g₃,g₄]
  obtain ⟨M,mA,pA,mB,pB⟩ := A.combined B a b same P hp hq
  refine ⟨ι × κ,inferInstance,M,?_,?_⟩
  · intro i hi
    rcases cover _ hi with h|h
    · exact (mA _ h).trans (left.1 _ h)
    exact (mB _ h).trans (right.1 _ h)
  intro i hi j hj adj
  rcases edges _ hi _ hj adj with h|h
  · exact (pA _ h.1 _ h.2).trans (left.2 _ h.1 _ h.2 adj)
  exact (pB _ h.1 _ h.2).trans (right.2 _ h.1 _ h.2 adj)

end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.join
