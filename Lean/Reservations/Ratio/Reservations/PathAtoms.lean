import Reservations.PathEar
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.Field.Basic

/-!
# Lifting a two-bit law to three bits
A separator has four fibers. Each fiber is split proportionately to
assign the required mass to a new bit, preserving all previous events.
The zero-mass case is included.
-/
noncomputable section
namespace Reservations.Paths.Polygon
open Finset Classical Marginals
set_option maxHeartbeats 1600000

variable {ι : Type} [Fintype ι]

def mass (w : ι → ℝ) (p : ι → Bool) := ∑ i, if p i then w i else 0

def pair (w : ι → ℝ) (p q : ι → Bool) := mass w (fun i => p i && q i)

theorem pair_symm (w : ι → ℝ) (p q : ι → Bool) : pair w p q = pair w q p := by
  simp only [pair,Bool.and_comm]

def cell (w : ι → ℝ) (p q : ι → Bool) (a b : Bool) :=
  ∑ i, if p i = a ∧ q i = b then w i else 0

theorem four (w : ι → ℝ) (p q : ι → Bool) :
    cell w p q false false + cell w p q true false +
      cell w p q false true + cell w p q true true = ∑ i, w i ∧
    cell w p q true false + cell w p q true true = mass w p ∧
    cell w p q false true + cell w p q true true = mass w q ∧
    cell w p q true true = pair w p q := by
  simp only [cell,mass,pair,← sum_add_distrib]
  refine ⟨?_,?_,?_,?_⟩ <;> refine sum_congr rfl fun i _ => ?_ <;>
    by_cases hp : p i = true <;> by_cases hq : q i = true <;> simp [hp,hq]

theorem split_fibers (w : ι → ℝ) (p q : ι → Bool) (hn : ∀ i, 0 ≤ w i)
    (T : Bool → Bool → ℝ) (h : ∀ a b, 0 ≤ T a b ∧ T a b ≤ cell w p q a b) :
    ∃ y : ι → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ w i) ∧ ∀ a b, cell y p q a b = T a b := by
  let f := fun a b => T a b / cell w p q a b
  have hf (a b) : 0 ≤ f a b ∧ f a b ≤ 1 ∧ f a b * cell w p q a b = T a b := by
    obtain ⟨h₁,h₂⟩ := h a b
    unfold f
    rcases (h₁.trans h₂).eq_or_lt with he|he
    · rw [← he] at h₂ ⊢
      rw [le_antisymm h₂ h₁]
      norm_num
    exact ⟨div_nonneg h₁ he.le,(div_le_one he).mpr h₂,div_mul_cancel₀ _ he.ne'⟩
  refine ⟨fun i => f (p i) (q i)*w i,?_,?_⟩
  · intro i
    exact ⟨mul_nonneg (hf _ _).1 (hn i),mul_le_of_le_one_left (hn i) (hf _ _).2.1⟩
  intro a b
  rw [← (hf a b).2.2,cell,cell,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : p i = a ∧ q i = b
  · rw [ite_eq_left he,ite_eq_left he,he.1,he.2]
  · rw [ite_eq_right he,ite_eq_right he,mul_zero]

theorem split_moments (w : ι → ℝ) (p q : ι → Bool)
    (hn : ∀ i, 0 ≤ w i) (hu : ∑ i, w i = 1) {x y z a b c : ℝ}
    (hp : mass w p = x) (hq : mass w q = y) (hpq : pair w p q = (x+y-a)/2)
    (h₁ : Compatible x y a) (h₂ : Compatible x z b)
    (h₃ : Compatible y z c) (h₄ : Compatible a b c) :
    ∃ δ : ι → ℝ, (∀ i, 0 ≤ δ i ∧ δ i ≤ w i) ∧
      (∑ i, δ i) = z ∧ mass δ p = (x+z-b)/2 ∧ mass δ q = (y+z-c)/2 := by
  obtain ⟨p₀,p₁,p₂,p₃,p₄,p₅,p₆,p₇,h0,h1,h2,h3,h4,h5,h6,h7,hS,
    hx,hy,hz,ha,hb,hc⟩ := local_table h₁ h₂ h₃ h₄
  let T := fun a b : Bool => if a then (if b then p₇ else p₅) else (if b then p₆ else p₄)
  obtain ⟨hA,hB,hC,hD⟩ := four w p q
  have he : ∀ a b, 0 ≤ T a b ∧ T a b ≤ cell w p q a b := by
    intro u v
    cases u <;> cases v <;> simp only [T,Bool.false_eq_true,↓reduceIte] <;>
      constructor <;> linarith only [h0,h1,h2,h3,h4,h5,h6,h7,hS,hx,hy,ha,hA,hB,hC,hD,hp,hq,hpq,hu]
  obtain ⟨δ,hδ,hh⟩ := split_fibers w p q hn T he
  obtain ⟨hE,hF,hG,-⟩ := four δ p q
  simp only [hh,T,Bool.false_eq_true,↓reduceIte] at hE hF hG
  exact ⟨δ,hδ,by linarith only [hE,hz],by linarith only [hF,hx,hz,hb],
    by linarith only [hG,hy,hz,hc]⟩

structure Law (ι : Type) [Fintype ι] where
  w : ι → ℝ
  bit : ℕ → ι → Bool
  nonneg : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1

namespace Law
variable (L : Law ι) (j : ℕ) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ L.w i)

def addBit (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ L.w i) : Law (ι × Bool) where
  w := fun p => if p.2 then δ p.1 else L.w p.1 - δ p.1
  bit := fun a p => if a = j then p.2 else L.bit a p.1
  nonneg := by
    rintro ⟨i,b⟩
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
    · exact sub_nonneg.mpr (hδ i).2
    · exact (hδ i).1
  unit := by
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,add_sub_cancel] using L.unit

theorem old_mass {a : ℕ} (ha : a ≠ j) :
    mass (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) = mass L.w (L.bit a) := by
  rw [mass,Fintype.sum_prod_type,mass]
  refine sum_congr rfl fun i _ => ?_
  cases he : L.bit a i <;> simp [addBit,ha,he]

theorem old_pair {a b : ℕ} (ha : a ≠ j) (hb : b ≠ j) :
    pair (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) ((L.addBit j δ hδ).bit b) =
      pair L.w (L.bit a) (L.bit b) := by
  simp only [pair,mass,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : L.bit a i = true <;> by_cases he' : L.bit b i = true <;>
    simp [addBit,ha,hb,he,he']

theorem new_mass :
    mass (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit j) = ∑ i, δ i := by
  simp [mass,Fintype.sum_prod_type,addBit]

theorem new_pair {a : ℕ} (ha : a ≠ j) :
    pair (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) ((L.addBit j δ hδ).bit j) =
      mass δ (L.bit a) := by
  simp [pair,mass,Fintype.sum_prod_type,addBit,ha]

end Law
end Reservations.Paths.Polygon
