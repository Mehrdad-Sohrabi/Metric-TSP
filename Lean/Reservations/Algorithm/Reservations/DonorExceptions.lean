import Reservations.DonorRebate

/-!
# §13, charging individual omitted incidences to an owner's unused budget

An exception can depend on the endpoint and the singleton. Disjointness
is required only among exceptions charged to the same owner on one path.
All probabilities below use the original joint law of masks and signs.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares
open Finset Parity LocalBits Classical PathHall DonorTickets SharedBits
set_option maxHeartbeats 2700000
set_option maxRecDepth 14000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {raw : J → ℕ} {i j k l : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k}

abbrev Omitted (J A : Type) [AddCommGroup A] [Module F A] :=
  J → J → SharedBits.Event J A

def ticket (D : System I J A) (E : Omitted J A) (j k : J) := ticks D (E j k)

def remainder (Z : D.Family) (E : Omitted J A) (j k i : J) (b : Bool) : SharedBits.Event J A :=
  fun x s => live Z j k i b x s ∧ ¬ E j k x s ∧ ¬ E k j x s

theorem remainder.flip {E : Omitted J A} {x : Mask A} {s : J → Bool}
    (h : remainder Z E j k i b x s) : remainder Z E k j i b x s :=
  ⟨h.1.swap,h.2.2,h.2.1⟩

theorem adjusted_upper (hh : D.Distinct) (adj : Adj Z j k)
    (e : D.mark j = D.mark k + D.value i b) (E : Omitted J A) :
    adjusted Z (ticket D E) j k ≤ ticks D (remainder Z E j k i b) := by
  rw [adjusted,edgeCount_ticks hh adj e,sub_le_iff_le_add]
  simp only [ticket,ticks,← mul_add,← D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : live Z j k i b x s <;> by_cases u : E j k x s <;>
    by_cases v : E k j x s <;> norm_num [ind,remainder,h,u,v]

/-- An envelope between the actual primary bill and its allowed count. -/
structure Envelopes (Z : D.Family) (raw : J → ℕ) (E : Omitted J A) where
  cap : J → SharedBits.Event J A
  paid : ∀ {j k}, Adj Z j k → 16384 * D.chargeMean j (fun x s => ind (cap j x s)) ≤
    localCount Z raw j
  contains : ∀ {j k}, Adj Z j k → ∀ x s, primary Z j x s → cap j x s
  restore : ∀ {j k}, Adj Z j k → ∀ x s, E j k x s →
    x (D.mark j) = 0 ∧ cap j x s ∧ ¬primary Z j x s
  distinct : ∀ {j k l}, Adj Z j k → Adj Z j l → k ≠ l →
    ∀ x s, E j k x s → ¬ E j l x s

namespace Envelopes
variable {E : Omitted J A} (C : Envelopes Z raw E)

theorem room_left (C : Envelopes Z raw E) (adj : Adj Z j k) :
    16384 * D.chargeMean j (fun x s => ind (C.cap j x s)) - primaryCount Z j ≤
      surplus Z raw j := by
  rw [surplus,ite_eq_left adj.actual_path]
  exact (sub_le_sub (C.paid adj) (le_refl _)).trans (le_max_right ..)

include C
theorem one (a : Adj Z j k) : ticket D E j k ≤ surplus Z raw j := by
  apply le_trans _ (C.room_left a)
  unfold ticket ticks primaryCount chargeMean
  rw [←mul_sub,←mul_sub,←D.mean_sub,←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : E j k x s
  · obtain ⟨m,z,n⟩ := C.restore a x s h
    simp [ind,h,m,z,n,miss]
  rw [ind_zeroP h]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ind_imp (C.contains a x s)) (miss_bounds _ _).1)

theorem two (a : Adj Z j k) (b : Adj Z j l) (ne : k ≠ l) :
    ticket D E j k + ticket D E j l ≤ surplus Z raw j := by
  apply le_trans _ (C.room_left a)
  unfold ticket ticks primaryCount chargeMean
  rw [←mul_sub,←mul_sub,←D.mean_sub,←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,
    ←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases h : E j k x s
  · obtain ⟨m,z,n⟩ := C.restore a x s h
    simp [ind,h,C.distinct a b ne x s h,m,z,n,miss]
  rw [ind_zeroP h,zero_add]
  by_cases v : E j l x s
  · obtain ⟨m,z,n⟩ := C.restore b x s v
    simp [ind,v,m,z,n,miss]
  rw [ind_zeroP v]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (ind_imp (C.contains a x s)) (miss_bounds _ _).1)

theorem splits : Splits Z raw (ticket D E) where
  nn := by
    intro j k _
    unfold ticket ticks
    apply mul_nonneg (by norm_num)
    rw [←D.mean_const 0]
    exact D.mean_mono fun _ _ => ind_nonneg _
  one := C.one
  two := C.two

end Envelopes
end Reservations.Selection.System.Transfer.FixedShares
#print axioms Reservations.Selection.System.Transfer.FixedShares.Envelopes.splits
