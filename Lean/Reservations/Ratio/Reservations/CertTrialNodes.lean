import Reservations.CertCoordinates
import Reservations.CertBinomial

/-!
# Reciprocal sample points

The Poisson endpoint has index 0. Finite trial counts through 65 are
tested directly. The successive intervals after 65 cover every larger
integer and have reciprocal width at most 1/2000.
-/
namespace Reservations.Exterior.CertKernel
set_option maxRecDepth 5000

def largeNodes : List ℕ :=
  [65, 67, 69, 71, 73, 75, 77, 80, 83, 86, 89, 93, 97, 101, 106, 111, 117,
   124, 132, 141, 151, 163, 177, 194, 214, 239, 271, 313, 371, 455, 588, 832,
   1424, 2000, 0]

def TrialNode (n : ℕ) : Prop := (1 ≤ n ∧ n ≤ 65) ∨ n ∈ largeNodes

def verifyTail (n : ℕ) : List ℕ → Bool
  | [] => false
  | m :: r => if m = 0 then decide (2000 ≤ n)
              else decide (n < m ∧ 2000*(m-n) ≤ n*m) && verifyTail m r

theorem tail_pass : verifyTail 65 largeNodes.tail = true := by decide +kernel

theorem tail_interval {n m : ℕ} {r : List ℕ} (ok : verifyTail n r = true) (hn : n ≤ m) :
    ∃ l ∈ n::r, ∃ h ∈ n::r,
      n ≤ l ∧ l ≤ m ∧ ((h = 0 ∧ 2000 ≤ l) ∨ (m ≤ h ∧ 2000*(h-l) ≤ l*h)) := by
  induction r generalizing n with
  | nil => simp [verifyTail] at ok
  | cons a rest ih =>
    by_cases ha : a = 0
    · subst a
      have hl : 2000 ≤ n := by simpa [verifyTail] using ok
      exact ⟨n, by simp, 0, by simp, le_rfl, hn, .inl ⟨rfl,hl⟩⟩
    simp only [verifyTail,ite_eq_right ha,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases le_total m a with hma|ham
    · exact ⟨n,by simp,a,by simp, le_rfl, hn,.inr ⟨hma,ok.1.2⟩⟩
    obtain ⟨l,hl,h,hh,hal,hlm,c⟩ := ih ok.2 ham
    exact ⟨l,List.mem_cons_of_mem _ hl,h,List.mem_cons_of_mem _ hh,
      ok.1.1.le.trans hal,hlm,c⟩

theorem reciprocal_cover {m : ℕ} (hm : 65 ≤ m) :
    ∃ l h : ℕ, TrialNode l ∧ TrialNode h ∧ 65 ≤ l ∧ (h = 0 ∨ 65 ≤ h) ∧
      (1:ℝ)/h ≤ 1/(m:ℝ) ∧ (1:ℝ)/m ≤ 1/(l:ℝ) ∧ (1:ℝ)/l - 1/(h:ℝ) ≤ 1/2000 := by
  obtain ⟨l,hl,h,hh,hal,hlm,c⟩ := tail_interval tail_pass hm
  have pl : (0:ℝ) < l := by exact_mod_cast (by omega : 0 < l)
  have pm : (0:ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  refine ⟨l,h,.inr hl,.inr hh,hal,?_,?_,one_div_le_one_div_of_le pl (by exact_mod_cast hlm),?_⟩
  · omega
  · rcases c with ⟨rfl,_⟩ | ⟨hmh,_⟩
    · simp [pm.le]
    · exact one_div_le_one_div_of_le pm (by exact_mod_cast hmh)
  · rcases c with ⟨rfl,hu⟩ | ⟨hmh,hu⟩
    · simpa using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 2000)
        (show (2000:ℝ) ≤ l by exact_mod_cast hu)
    have ph : (0:ℝ) < h := pm.trans_le (by exact_mod_cast hmh)
    have hf : (2000:ℝ)*((h:ℝ)-l) ≤ (l:ℝ)*h := by
      have hn := Nat.cast_le (α:=ℝ) |>.mpr hu
      rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub (hlm.trans hmh)] at hn
      exact hn
    field_simp
    linarith only [hf]

end Reservations.Exterior.CertKernel
