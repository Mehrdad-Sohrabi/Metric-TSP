import Shift.Rationals

/-!
# Reducing positive prices to one grid period

The explicit search uses at most sixteen times the bit length in each
direction, since the fixed paper multiplier raised to 16 exceeds two.
-/

namespace Reservations.ShiftMachine
open Column Turing Turing.MultiTapeTM

lemma mu_gt_one : 1 < mu := by decide +kernel
lemma mu_power : 2 ≤ mu ^ 16 := by decide +kernel
lemma mu_pos : 0 < mu := one_pos.trans mu_gt_one

attribute [local irreducible] mu

def budget (q : ℚ) : ℕ := 16 * (encRat q).length

def scaleList (q : ℚ) : List ℚ :=
  let ks := List.range (budget q + 1)
  ks.map (fun k => q / mu^k) ++ ks.map (fun k => q * mu^k)

def inside (q : ℚ) := decide (1 ≤ q) && decide (q < mu)

def reduce (q : ℚ) := ((scaleList q).filter inside).headD 1

lemma digit_bounds {q : ℚ} (hq : 0 < q) : q < mu ^ budget q ∧ q⁻¹ < mu ^ budget q := by
  have hd : (1 : ℚ) ≤ (q.den : ℚ) := by exact_mod_cast q.den_pos
  have hn : (1 : ℚ) ≤ (q.num : ℚ) := by exact_mod_cast (show 1 ≤ q.num from Rat.num_pos.mpr hq)
  have hn' : (q.num : ℚ) < 2 ^ (encRat q).length := by
    have h : (q.num.natAbs : ℚ) < 2 ^ (encRat q).length := by
      exact_mod_cast natAbs_num_lt_two_pow_length_encRat q
    rwa [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hq.le)] at h
  have hd' : (q.den : ℚ) < 2 ^ (encRat q).length := by
    exact_mod_cast den_lt_two_pow_length_encRat q
  have hp : (2 : ℚ) ^ (encRat q).length ≤ mu ^ budget q := by
    rw [budget,pow_mul]
    exact pow_le_pow_left₀ (by norm_num) mu_power _
  have h1 := (div_le_self (zero_le_one.trans hn) hd).trans_lt (hn'.trans_le hp)
  have h2 := (div_le_self (zero_le_one.trans hd) hn).trans_lt (hd'.trans_le hp)
  rw [q.num_div_den] at h1
  exact ⟨h1, by nth_rw 1 [← q.num_div_den]; rw [inv_div]; exact h2⟩

lemma scale_bounds {q : ℚ} (hq : 0 < q) {i : ℤ}
    (h : ((mu : ℝ)^i ≤ (q : ℝ) ∧ (q : ℝ) < (mu : ℝ)^(i+1))) :
    -(budget q : ℤ) ≤ i ∧ i ≤ (budget q : ℤ) := by
  have hp : (0 : ℝ) < mu := Rat.cast_pos.mpr mu_pos
  have h1 : (q : ℝ) < (mu : ℝ)^(budget q : ℤ) := by
    rw [zpow_natCast,← Rat.cast_pow]
    exact Rat.cast_lt.mpr (digit_bounds hq).1
  have h2 : (q : ℝ)⁻¹ < (mu : ℝ)^(budget q : ℤ) := by
    rw [zpow_natCast,← Rat.cast_pow,← Rat.cast_inv]
    exact Rat.cast_lt.mpr (digit_bounds hq).2
  have hlow : (mu : ℝ)^(-(budget q : ℤ)) < (q : ℝ) := by
    rw [zpow_neg]
    exact (inv_lt_comm₀ (by positivity) (Rat.cast_pos.mpr hq)).mpr h2
  have hu := (zpow_lt_zpow_iff_right₀ mu_gt).mp (h.1.trans_lt h1)
  have hl := (zpow_lt_zpow_iff_right₀ mu_gt).mp (hlow.trans h.2)
  omega

lemma scaleList_mem (q : ℚ) {i : ℤ} (h : -(budget q : ℤ) ≤ i ∧ i ≤ (budget q : ℤ)) :
    q / mu^i ∈ scaleList q := by
  rw [scaleList,List.mem_append]
  by_cases hi : 0 ≤ i
  · left
    exact List.mem_map.mpr ⟨i.toNat,List.mem_range.mpr (by omega),
      by rw [← zpow_natCast, Int.toNat_of_nonneg hi]⟩
  · right
    refine List.mem_map.mpr ⟨(-i).toNat,List.mem_range.mpr (by omega),?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ -i),zpow_neg,div_eq_mul_inv]

lemma scaleList_factor {q z : ℚ} (hz : z ∈ scaleList q) :
    ∃ i : ℤ, q = z * mu^i := by
  have hn := mu_pos.ne'
  rw [scaleList,List.mem_append] at hz
  rcases hz with h | h
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨i, by rw [zpow_natCast,div_mul_cancel₀ _ (pow_ne_zero _ hn)]⟩
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
    exact ⟨-(i:ℤ),by rw [zpow_neg,zpow_natCast,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hn),mul_one]⟩

lemma scale_window {q z : ℝ} {i : ℤ} (he : q = z * (mu : ℝ)^i)
    (hz : 1 ≤ z ∧ z < (mu : ℝ)) :
    (mu : ℝ)^i ≤ q ∧ q < (mu : ℝ)^(i+1) := by
  have hp : (0 : ℝ) < mu := Rat.cast_pos.mpr mu_pos
  rw [he,zpow_add₀ hp.ne',zpow_one,mul_comm ((mu:ℝ)^i)]
  exact ⟨le_mul_of_one_le_left (by positivity) hz.1,
    mul_lt_mul_of_pos_right hz.2 (by positivity)⟩

lemma inside_iff (q : ℚ) : inside q = true ↔ 1 ≤ (q:ℝ) ∧ (q:ℝ) < (mu:ℝ) := by
  rw [inside,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  norm_cast

lemma scales_unique {q z : ℚ} (hm : z ∈ (scaleList q).filter inside) :
    (z:ℝ) = Grid.reduced q := by
  obtain ⟨hz,hin⟩ := List.mem_filter.mp hm
  obtain ⟨i,hi⟩ := scaleList_factor hz
  have he : (q:ℝ) = (z:ℝ) * (mu:ℝ)^i := by exact_mod_cast hi
  have hwin := scale_window he ((inside_iff _).mp hin)
  have hp : (0:ℝ) < mu := Rat.cast_pos.mpr mu_pos
  have hq := lt_of_lt_of_le (by positivity : (0:ℝ) < (mu:ℝ)^i) hwin.1
  obtain ⟨j,hj,hlo,hhi⟩ := Grid.reduced_spec hq
  have hwin' := scale_window hj ⟨hlo,hhi⟩
  have h1 := (zpow_lt_zpow_iff_right₀ mu_gt).mp (hwin.1.trans_lt hwin'.2)
  have h2 := (zpow_lt_zpow_iff_right₀ mu_gt).mp (hwin'.1.trans_lt hwin.2)
  have hij : i = j := by omega
  subst j
  exact mul_right_cancel₀ (by positivity : (mu:ℝ)^i ≠ 0) (he.symm.trans hj)

theorem reduce_correct (q : ℚ) : (reduce q : ℝ) = Grid.reduced q := by
  by_cases hnil : (scaleList q).filter inside = []
  · have hq : ¬ 0 < (q:ℝ) := by
      intro hq
      obtain ⟨i,he,hlo,hhi⟩ := Grid.reduced_spec hq
      have hb := scale_bounds (Rat.cast_pos.mp hq) (scale_window he ⟨hlo,hhi⟩)
      have hz : ((q / mu^i : ℚ):ℝ) = Grid.reduced q := by
        rw [Rat.cast_div,Rat.cast_zpow,div_eq_iff]
        · exact he
        · have := mu_pos
          positivity
      have hm : q / mu^i ∈ (scaleList q).filter inside :=
        List.mem_filter.mpr ⟨scaleList_mem q hb,(inside_iff _).mpr (by rw [hz]; exact ⟨hlo,hhi⟩)⟩
      rw [hnil] at hm
      exact List.not_mem_nil hm
    simp [reduce,hnil,Grid.reduced,hq]
  apply scales_unique
  unfold reduce
  cases h : (scaleList q).filter inside with
  | nil => exact (hnil h).elim
  | cons x l => exact List.mem_cons_self ..

section
open ComputableInPolyTime
attribute [local irreducible] encUnary encNat encRat encList encPair

theorem budget_poly : ComputableInPolyTime budget encRat encUnary :=
  unary_mul' (const 16) (encoding_length encRat)

theorem scaleList_poly : ComputableInPolyTime scaleList encRat vectorEncoding := by
  have hk := ComputableInPolyTime.range.comp (unary_add' budget_poly (const 1))
  have hq := fst encRat encUnary
  have hp := rat_pow' (const mu) (snd encRat encUnary)
  have hd := mapWith (rat_div' hq hp) id' hk
  have hm := mapWith (rat_mul' hq hp) id' hk
  exact (listAppend encRat).comp (hd.prod hm)

theorem inside_poly : ComputableInPolyTime inside encRat encBool :=
  bool_and' (rat_le' (const 1) id') (rat_lt' id' (const mu))

theorem reduce_poly : ComputableInPolyTime reduce encRat encRat :=
  (ComputableInPolyTime.headD (encA := encRat) (encL := vectorEncoding) 1).comp
    ((ComputableInPolyTime.filter inside_poly).comp scaleList_poly)

end
end Reservations.ShiftMachine
