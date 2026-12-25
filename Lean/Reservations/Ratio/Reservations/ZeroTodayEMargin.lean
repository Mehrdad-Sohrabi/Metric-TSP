import Reservations.ZeroTodayEPrice

/-!
# §13. Recovering boundary savings from the represented load

At a special vertex the half-integral load exceeds one, hence it is at
least 3/2. A uniform price bound a below the scale therefore saves at
least 3(d−a)/2. This applies to the complementary row with a = 2.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2600000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k : J} {r : J × Bool}

theorem net_at (hh : D.Distinct) (T : ZeroData Z) (z : zeroOwner D j)
    (h : touched D {j} k) : T.net {j} k = 1-T.room k := by
  have a : adj D k j := by
    obtain ⟨_,x,hx,r,e⟩ := h
    rw [mem_singleton.mp hx] at e
    exact ⟨r,e⟩
  rw [net,ite_eq_left h,sum_singleton,T.boundary_charge hh z h.1,ind_oneP a]

theorem load_round (hh : D.Distinct) (Z : D.Family) (z : zeroOwner D j)
    (big : 1 < (seed Z).burden {j}) : 3/2 ≤ (seed Z).burden {j} := by
  have coin (k : J) : ∃ n : ℕ, 2 * (seed Z).net {j} k = n := by
    by_cases h : touched D {j} k
    swap
    · exact ⟨0,by simp [net,h]⟩
    rw [net_at hh (seed Z) z h]
    have eq : (seed Z).room k = peerRoom D k := by simp [seed,configure,h.1]
    rw [eq,peerRoom]
    split
    · exact ⟨2,by norm_num⟩
    exact ⟨1,by norm_num⟩
  choose n hn using coin
  have sum : 2 * (seed Z).burden {j} = ↑(∑ k, n k) := by
    simp only [burden,mul_sum,hn,Nat.cast_sum]
  have three : 2 < ∑ k, n k := by
    have t : (2:ℝ) < ↑(∑ k, n k) := by linarith only [sum,big]
    exact_mod_cast t
  have le : (3:ℝ) ≤ ↑(∑ k, n k) := by exact_mod_cast (show 3 ≤ ∑ k, n k from three)
  linarith only [le,sum]

theorem price_saving (hh : D.Distinct) (T : ZeroData Z) (z : zeroOwner D j)
    {a : ℝ} (small : a ≤ T.scale j)
    (cap : ∀ k r, boundary D k j r → cost Z j k r ≤ a) :
    T.margin j ≤ (a - T.scale j) * T.burden {j} := by
  have off (k r) : T.correction j k r ≤ 0 := by
    by_cases h : boundary D k j r
    · exact T.correction_nonpos ((cap _ _ h).trans small)
    simp [correction,h]
  unfold margin burden
  rw [mul_sum]
  apply sum_le_sum
  intro k _
  by_cases h : touched D {j} k
  swap
  · rw [net,ite_eq_right h,mul_zero]
    exact sum_nonpos fun r _ => off _ _
  rw [net_at hh T z h]
  obtain ⟨nz,x,hx,r,e⟩ := h
  rw [mem_singleton.mp hx] at e
  have b : boundary D k j r := ⟨nz,z,e⟩
  have low : - T.correction j k r ≤ ∑ y, -T.correction j k y :=
    single_le_sum (fun y _ => neg_nonneg.mpr (off k y)) (mem_univ r)
  rw [sum_neg_distrib] at low
  refine (neg_le_neg_iff.mp low).trans ?_
  rw [correction,ite_eq_left b]
  have pos := T.nn k
  have upper := T.small k nz
  have le := sub_le_sub_left pos (1:ℝ)
  rw [sub_zero] at le
  have lo : 0 ≤ 1 - T.room k := by linarith only [upper]
  have d : cost Z j k r - T.scale j ≤ a - T.scale j := sub_le_sub_right (cap _ _ b) _
  exact max_le (d.trans (by nlinarith only [le,small])) (mul_le_mul_of_nonneg_right d lo)

theorem E_chart (reg : D.Regular) (hh : D.Distinct)
    [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (Z : D.Family) (η : J → ℝ) (z : zeroOwner D j)
    (comp : band D j = .E)
    (loads : (seed Z).specialNode j → 1 < (seed Z).burden {j}) :
    8 * tripleRate D j + (chart Z η).scale j * (chart Z η).room j +
      (chart Z η).margin j ≤ 8 := by
  have shape := exceptional_shape comp
  have rate := E_rate reg hh shape
  have small : 2 ≤ (chart Z η).scale j := by
    rw [chart_d,comp]
    simp [Band.scale]
    split <;> norm_num
  have save := price_saving hh (chart Z η) z small (by
    rintro k ⟨i,b⟩ h
    exact E_cost reg hh hg Z shape h)
  have eq : (chart Z η).burden {j} = (seed Z).burden {j} := by
    unfold chart
    exact configure_burden _ _ _ _ _ _ _ (by simp [z])
  rw [eq,chart_d,comp] at save
  rw [chart_d,chart_c _ _ z,comp]
  by_cases sp : (seed Z).specialNode j
  · have pay := load_round hh Z z (loads sp)
    simp only [Band.scale,Band.cap,sp,↓reduceIte,reduceCtorEq] at save ⊢
    linarith only [save,pay,rate]
  simp only [Band.scale,Band.cap,sp,↓reduceIte,reduceCtorEq] at save ⊢
  linarith only [save,rate]

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.E_chart
