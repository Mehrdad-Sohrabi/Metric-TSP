import CloudCoverFairSymmetry
import Reservations.Means
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The two independent sources of fair bits in the donor comparison
are put in one coordinate list. The block of pivot bits comes first,
followed by one designation bit per owner. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System
open scoped Classical
set_option maxHeartbeats 1300000
set_option maxRecDepth 7600

variable {J : Type} {m n : ℕ}

def code (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) (i : ℕ) :=
  if h : i < n then b ⟨i,h⟩ else if g : i-n < m then s (e.symm ⟨i-n,g⟩) else false

def pack (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) :=
  (List.range (n+m)).filter (code e b s)

theorem pack_pivot (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) (i : Fin n) :
    (pack e b s).contains i.val = b i := by
  apply Bool.eq_iff_iff.mpr
  have h : i.val < n+m := Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)
  simp [pack,code,h,i.isLt]

theorem pack_coin (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) (j : J) :
    (pack e b s).contains (n+(e j).val) = s j := by
  apply Bool.eq_iff_iff.mpr
  simp [pack,code,(e j).isLt]

theorem coord_cases (e : J ≃ Fin m) {i : ℕ} (h : i < n+m) :
    (∃ a : Fin n, i = a.val) ∨ (∃ j, i = n+(e j).val) := by
  by_cases hi : i < n
  · exact Or.inl ⟨⟨i,hi⟩,rfl⟩
  refine Or.inr ⟨e.symm ⟨i-n,by omega⟩,?_⟩
  rw [e.apply_symm_apply]
  exact (Nat.add_sub_of_le (Nat.le_of_not_gt hi)).symm

theorem pivot_twist (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) (a : Fin n) :
    Twist (n+m) a.val (pack e b s) (pack e (Selection.flip a b) s) := by
  intro i hi
  rcases coord_cases e hi with ⟨t,rfl⟩|⟨j,rfl⟩
  · simp only [pack_pivot,Selection.flip,Fin.val_inj]
    split_ifs <;> rfl
  have h : n+(e j).val ≠ a.val := by omega
  rw [pack_coin,pack_coin,if_neg h]

theorem coin_twist (e : J ≃ Fin m) (b : Fin n → Bool) (s : J → Bool) (j : J) :
    Twist (n+m) (n+(e j).val) (pack e b s) (pack e b (Selection.flip j s)) := by
  intro i hi
  rcases coord_cases e hi with ⟨t,rfl⟩|⟨l,rfl⟩
  · have h : t.val ≠ n+(e j).val := by omega
    rw [pack_pivot,pack_pivot,if_neg h]
  simp only [pack_coin,Selection.flip,Nat.add_right_inj,Fin.val_inj,e.injective.eq_iff]

def uniform {K : Type} [Fintype K] (f : (K → Bool) → ℝ) :=
  (∑ s, f s) / samples K

theorem uniform_const {K : Type} [Fintype K] (c : ℝ) :
    uniform (fun _ : K → Bool => c) = c := by
  rw [uniform,sum_const,nsmul_eq_mul,card_univ,mul_comm]
  exact mul_div_cancel_right₀ _ samples_pos.ne'

theorem uniform_flip {K : Type} [Fintype K] (i : K) (f g : (K → Bool) → ℝ)
    (h : ∀ b, f b = g (Selection.flip i b)) : uniform f = uniform g := by
  rw [uniform,uniform,funext h]
  exact congrArg (fun a => a / samples K) ((flipEquiv i).sum_comp g)

variable [Fintype J]

def both (n : ℕ) (e : J ≃ Fin m) (f : Bits → ℝ) :=
  uniform (fun b : Fin n → Bool => uniform (fun s => f (pack e b s)))

theorem both_symmetric (n : ℕ) (e : J ≃ Fin m) :
    Symmetric (n+m) (both n e) := by
  constructor
  · intro f g
    simp only [both,uniform,sum_add_distrib,add_div]
  · intro c f
    simp only [both,uniform,← mul_sum,mul_div_assoc]
  · simp only [both,uniform_const]
  intro k hk f g h
  rcases coord_cases e hk with ⟨i,rfl⟩|⟨j,rfl⟩
  · exact uniform_flip i _ _ (fun b => congrArg uniform (funext fun s =>
      h _ _ (pivot_twist e b s i)))
  unfold both
  apply congrArg uniform
  funext b
  exact uniform_flip j _ _ (fun s => h _ _ (coin_twist e b s j))

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.both_symmetric
