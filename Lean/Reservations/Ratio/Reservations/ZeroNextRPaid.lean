import Reservations.ZeroNextRDistinct
/-! # §13. The spare primary allowance pays both neighboring R charges -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  LowerOne SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {l : J} {raw : J → ℕ}

theorem none (hp : Z j = .single p) (no : ¬Eligible p) : ticket D (taken Z) j k = 0 := by
  have h (x : Mask A) (s : J → Bool) : ¬taken Z j k x s := by
    rintro ⟨p',_,_,_,hp',_,yes,_⟩
    obtain rfl := Profile.single.inj (hp.symm.trans hp')
    exact no yes
  simp [ticket,ticks,ind,h,D.mean_const]

theorem room (a : Adj Z j k) (hp : Z j = .single p) (yes : Eligible p) :
    bill Z p - primaryCount Z j ≤ surplus Z (Isolated.revise Z (raised Z raw)) j := by
  rw [surplus,ite_eq_left a.actual_path,local_single _ p hp,on hp yes,firstCount,ite_eq_left yes.1]
  exact (sub_le_sub (Nat.le_ceil _) (le_refl _)).trans (le_max_right ..)

include reg hh

theorem contains (a : Adj Z j k) (hp : Z j = .single p) (yes : Eligible p)
    (h : primary Z j x s) : invoice Z p x s := by
  obtain ⟨p',hp',off⟩ := single_of_code (Z:=Z) a.facts.1.1
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  exact .inl (preliminary_contains reg hh p hp off yes.1 h)

theorem one (a : Adj Z j k) :
    ticket D (taken Z) j k ≤ surplus Z (Isolated.revise Z (raised Z raw)) j := by
  obtain ⟨p,hp⟩ := a.is_single
  by_cases yes : Eligible p
  swap
  · rw [none hp yes]
    exact surplus_nn .. 
  apply le_trans _ (room a hp yes)
  unfold ticket ticks bill primaryCount chargeMean
  rw [←mul_sub,←mul_sub,←D.mean_sub,←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : taken Z j k x s
  · obtain ⟨m,z,n⟩ := restore reg hh a hp h
    simp [ind,h,m,z,n,miss]
  rw [ind_zeroP h]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ind_imp (contains reg hh a hp yes)) (miss_bounds _ _).1)

theorem two (a : Adj Z j k) (g : Adj Z j l) (ne : k ≠ l) :
    ticket D (taken Z) j k + ticket D (taken Z) j l ≤
      surplus Z (Isolated.revise Z (raised Z raw)) j := by
  obtain ⟨p,hp⟩ := a.is_single
  by_cases yes : Eligible p
  swap
  · rw [none hp yes,none hp yes,add_zero]
    exact surplus_nn ..
  apply le_trans _ (room a hp yes)
  unfold ticket ticks bill primaryCount chargeMean
  rw [←mul_sub,←mul_sub,←D.mean_sub,←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,
    ←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : taken Z j k x s
  · obtain ⟨m,z,n⟩ := restore reg hh a hp h
    simp [ind,h,(show ¬taken Z j l x s from distinct reg hh a g ne h),m,z,n,miss]
  rw [ind_zeroP h,zero_add]
  by_cases v : taken Z j l x s
  · obtain ⟨m,z,n⟩ := restore reg hh g hp v
    simp [ind,v,m,z,n,miss]
  rw [ind_zeroP v]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ind_imp (contains reg hh a hp yes)) (miss_bounds _ _).1)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RSingle.two
