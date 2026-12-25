import Reservations.Fano
import Reservations.Contraction

/-!
# Seven independent sums and the two-child obstruction

The color-counting exclusion is expressed here in the additive coordinates
used by the signed projection. Slots of a child and of its lower summands
supply six of the seven rows.
-/
noncomputable section
namespace Reservations.Cover.CycleTree
open Finset TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1000000

variable {A B V E : Type} [AddCommGroup A] [Module F A] [AddCommGroup B] [Module F B]

def Present (r : E → A) (S : Finset E) (x : A) := ∃ e ∈ S, r e = x

def Triple (a b p : A) :=
  a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ ∀ x y : F, p ≠ x • a + y • b

def eval3 (a b p : A) : (Fin 3 → F) →ₗ[F] A := combination ![a,b,p]

theorem eval3_apply (a b p : A) (x : Fin 3 → F) :
    eval3 a b p x = x 0 • a + x 1 • b + x 2 • p := by
  simp [eval3,combination,Fin.sum_univ_succ,add_assoc]

theorem Triple.injective {a b p : A} (h : Triple a b p) :
    Function.Injective (eval3 a b p) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro x hx
  rw [eval3_apply] at hx
  have h2 : x 2 = 0 := by
    rcases binary (x 2) with e|e
    · exact e
    rw [e,one_smul] at hx
    exact False.elim (h.2.2.2 (x 0) (x 1) (add_left_cancel
      ((double_zero (x 0 • a + x 1 • b)).trans hx.symm)).symm)
  rw [h2,zero_smul,add_zero] at hx
  have h01 : x 0 = 0 ∧ x 1 = 0 := by
    rcases binary (x 0) with h0|h0 <;> rcases binary (x 1) with h1|h1 <;>
      simp [h0,h1,h.1,h.2.1] at hx ⊢
    exact h.2.2.1 (add_right_cancel (hx.trans (double_zero b).symm))
  funext j
  fin_cases j
  · exact h01.1
  · exact h01.2
  · exact h2

def code : Seven → Fin 3 → F :=
  Sum.elim (fun i j => if j=i then 1 else 0) (fun i j => if j ∈ pattern i then 1 else 0)

theorem code_distinct : Function.Injective code := by
  intro i j h
  have eq := fun k => congrFun h k
  have h' : ∀ i j, code i 0 = code j 0 → code i 1 = code j 1 → code i 2 = code j 2 →
      i = j := by decide
  exact h' i j (eq 0) (eq 1) (eq 2)

theorem code_nonzero (i : Seven) : code i ≠ 0 := by
  have h : ∀ i, code i 0 = 0 → code i 1 = 0 → code i 2 ≠ 0 := by decide
  intro e
  exact h i (congrFun e 0) (congrFun e 1) (congrFun e 2)

theorem eval_unit (a b p : A) (i : Fin 3) :
    eval3 a b p (code (.inl i)) = ![a,b,p] i := by
  rw [eval3_apply]
  fin_cases i <;> simp [code]

theorem eval_pattern (a b p : A) (i : Fin 4) :
    eval3 a b p (code (.inr i)) = ∑ j ∈ pattern i, ![a,b,p] j := by
  unfold eval3
  rw [combination_eq]
  have eq : univ.filter (fun j => code (.inr i) j = 1) = pattern i := by
    ext j
    simp [code]
  rw [eq]

theorem Represents.not_plane {l : E → V × V} {r : E → A} {S : Finset E}
    (hg : Represents l r S) {a b p : A} (ind : Triple a b p)
    (ha : Present r S a) (hb : Present r S b) (hp : Present r S p)
    (hab : Present r S (a+b)) (hap : Present r S (a+p))
    (hbp : Present r S (b+p)) (ht : Present r S (a+b+p)) : False := by
  have avail (i : Seven) : Present r S (eval3 a b p (code i)) := by
    rcases i with i|i
    · rw [eval_unit]
      fin_cases i
      · exact ha
      · exact hb
      · exact hp
    · rw [eval3_apply]
      fin_cases i
      · simpa [code,pattern] using hab
      · simpa [code,pattern] using hap
      · simpa [code,pattern] using hbp
      · simpa [code,pattern] using ht
  choose z hz hr using avail
  refine no_fano hg z hz ?_ ?_ ?_
  · intro i j h
    simp only [Function.comp_apply,hr] at h
    exact code_distinct (ind.injective h)
  · intro i h
    rw [hr] at h
    exact code_nonzero i (ind.injective (h.trans (map_zero _).symm))
  · intro i
    simp only [hr,eval_pattern,eval_unit]

end Reservations.Cover.CycleTree
#print axioms Reservations.Cover.CycleTree.Represents.not_plane
