import Reservations.PrimaryLocalPath
/-!
# From the scalar path and type-zero estimates to a valid allocation

A fixed allocation handles all shares outside the ordinary represented
paths. Once its cost is deducted, the remaining capacity is available
to the state-copy Hall calculation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2200000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family}
    (F₀ : FixedShares Z) (c : PathHall.Room J)

def fees (j : J) (C : Bool) : ℝ :=
  ∑ r : J × J × Bool, ∑ B : Bool, mass Z j r.1 r.2.1 r.2.2 / 2 *
    (if StateTable.forced D r.1 then 1 else F₀.portion j r.1 r.2.1 r.2.2 C B)

theorem fixed_cost (j : J) (C : Bool) : (F₀.schedule c).overhead j C = F₀.fees j C := rfl

def OwnerRoom (raw : J → ℕ) : Prop :=
  ∀ j (q : D.SinglePair j), Z j = .single q → ¬ D.pairedChild j →
    (incident D j ∨ D.Represented (row q)) →
    let p := firstCount q (raw j)
    ∀ C, 16384 * F₀.fees j C + c j C ≤ price q p C - p

theorem limits {raw : J → ℕ} (zero : F₀.ZeroPaid) (one : F₀.OwnerRoom c raw)
    (path : PathHall.Fits (demand Z) c) : (F₀.schedule c).Limits raw where
  hall := PathHall.sufficient _ c (demand_nn Z) (demand_symm Z) path
  zero j M top no inc C := by
    have hz : number (Z j).code = 0 := no_code no
    refine ⟨0,le_rfl,fun v e => ?_,?_⟩
    · have h := F₀.weight c j C v e
      change 16384 * _ = demand Z j v.1 e / 2 at h
      simp [demand,shared,hz] at h
      rw [h,mul_zero,zero_mul]
    rw [fixed_zero F₀ c j C hz,zero_mul,add_zero]
    exact zero j M top no inc C
  one j q hz hp pos C := by
    refine ⟨1,by norm_num,fun v e => ?_,?_⟩
    · rw [F₀.weight,one_mul]
    rw [one_mul]
    exact one j q hz hp pos C

def Funded (Z : D.Family) (raw : J → ℕ) :=
  ∃ (F₀ : FixedShares Z) (c : PathHall.Room J),
    F₀.ZeroPaid ∧ F₀.OwnerRoom c raw ∧ PathHall.Fits (demand Z) c

theorem Funded.route {raw : J → ℕ} (pay : Funded Z raw) : ∃ S : Schedule Z, S.Limits raw := by
  obtain ⟨F₀,c,zero,one,path⟩ := pay
  exact ⟨F₀.schedule c,F₀.limits c zero one path⟩

#print axioms Funded.route
end Reservations.Selection.System.Transfer.FixedShares
