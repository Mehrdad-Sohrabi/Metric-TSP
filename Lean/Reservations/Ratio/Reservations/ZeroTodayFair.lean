import Reservations.ZeroTodayEqualRate

/-!
# §13. Pairwise-independent triple sign tests

The common top coin complements all tests at once. Every pair has
a separate coin. These facts already determine unions of two and
three signs, even when higher and lower labels reuse indices.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Signs
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2300000
set_option linter.unusedSectionVars false
variable {J : Type} [Fintype J] {M : J}

abbrev Event (J : Type) := (J → Bool) → Prop
def chance (a : Event J) := (∑ s, ind (a s)) / samples J

def Toggles (a : Event J) (i : J) := ∀ s, a (flip i s) ↔ ¬a s
def Separate (a b : Event J) := ∃ i, Toggles a i ∧ ∀ s, b (flip i s) ↔ b s

variable {a b c : Event J}

theorem total : (∑ _ : J → Bool, (1:ℝ)) = samples J := by simp [samples]

theorem count (a : Event J) : chance a * samples J = ∑ s, ind (a s) := by
  unfold chance
  exact div_mul_cancel₀ _ (ne_of_gt (by unfold samples; positivity))

theorem norm (J : Type) [Fintype J] : 0 < samples J := by unfold samples;positivity

theorem bound (a : Event J) : chance a ≤ 1 := by
  apply (div_le_iff₀ (norm J)).mpr
  rw [one_mul,←total]
  exact sum_le_sum fun i _ => ind_le_one _

theorem chance_empty : chance (fun _ : J → Bool => False) = 0 := by simp [chance,ind]

theorem half (h : Toggles a M) : chance a = 1/2 := by
  have swap : (∑ s, ind (a (flip M s))) = ∑ s, ind (a s) :=
    (flipEquiv M).sum_comp (fun t => ind (a t))
  have both (s) : ind (a s) + ind (a (flip M s)) = 1 := by
    by_cases x : a s <;> simp [h s,x,ind]
  have s := sum_congr (s₁:=univ) rfl (fun t _ => both t)
  rw [sum_add_distrib,total,swap] at s
  apply (div_eq_iff (norm J).ne').mpr
  linarith only [s]

theorem quarter (h : Separate a b) (t : Toggles b M) :
    chance (fun s => a s ∧ b s) = 1/4 := by
  obtain ⟨i,h,t'⟩ := h
  have swap : (∑ s, ind (a (flip i s) ∧ b (flip i s))) = ∑ s, ind (a s ∧ b s) :=
    (flipEquiv i).sum_comp (fun u => ind (a u ∧ b u))
  have both (s) : ind (a s ∧ b s) + ind (a (flip i s) ∧ b (flip i s)) = ind (b s) := by
    by_cases x : a s <;> simp [h s,t' s,x,ind]
  have u := sum_congr (s₁:=univ) rfl (fun t _ => both t)
  rw [sum_add_distrib,swap,←count b,half t] at u
  apply (div_eq_iff (norm J).ne').mpr
  linarith only [u]

theorem two (ta : Toggles a M) (tb : Toggles b M) (h : Separate a b) :
    chance (fun s => a s ∨ b s) = 3/4 := by
  have split (s) : ind (a s ∨ b s) + ind (a s ∧ b s) = ind (a s) + ind (b s) := by
    by_cases x : a s <;> by_cases y : b s <;> simp [ind,x,y]
  have u := sum_congr (s₁:=univ) rfl (fun t _ => split t)
  rw [sum_add_distrib,sum_add_distrib,←count (fun s => a s ∧ b s),←count a,←count b,
    half ta,half tb,quarter h tb] at u
  apply (div_eq_iff (norm J).ne').mpr
  linarith only [u]

theorem three (ta : Toggles a M) (tb : Toggles b M) (tc : Toggles c M)
    (ab : Separate a b) (ac : Separate a c) (bc : Separate b c) :
    chance (fun s => a s ∨ b s ∨ c s) = 7/8 := by
  have swap : (∑ s, ind (a (flip M s) ∨ b (flip M s) ∨ c (flip M s))) =
      ∑ s, ind (a s ∨ b s ∨ c s) :=
    (flipEquiv M).sum_comp (fun t => ind (a t ∨ b t ∨ c t))
  have split (s) : ind (a s ∨ b s ∨ c s) + ind (a (flip M s) ∨ b (flip M s) ∨ c (flip M s)) +
      (ind (a s ∧ b s) + ind (a s ∧ c s) + ind (b s ∧ c s)) =
      1 + (ind (a s) + ind (b s) + ind (c s)) := by
    by_cases x : a s <;> by_cases y : b s <;> by_cases z : c s <;>
      norm_num [ind,ta s,tb s,tc s,x,y,z]
  have u := sum_congr (s₁:=univ) rfl (fun t _ => split t)
  simp only [sum_add_distrib] at u
  rw [swap,total,←count (fun s => a s ∧ b s),←count (fun s => a s ∧ c s),
    ←count (fun s => b s ∧ c s),←count a,←count b,←count c,
    half ta,half tb,half tc,quarter ab tb,quarter ac tc,quarter bc tc] at u
  apply (div_eq_iff (norm J).ne').mpr
  linarith only [u]

end Reservations.Selection.System.Transfer.ZeroData.Signs
#print axioms Reservations.Selection.System.Transfer.ZeroData.Signs.three
