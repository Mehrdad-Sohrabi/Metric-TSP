import Reservations.PaperLowPrices

/-!
# The free lower panel with type-zero upper donor

At C=0,J=0 on J_C and C=1,J=0 on J_B the upper donor is in its
full regime for either sign. Each mask event has mass one quarter
given the lower slot and mark.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowPanel
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} (S : LowPanel q)

theorem regular (no : ¬D.Represented (D.mark q.k)) : ¬S.exceptional :=
  fun e => no ⟨_,_,_,_,S.lk,S.exceptional_repr e⟩

theorem key_flip {x : Mask A} {s : J → Bool} {n : ℕ}
    (a : ((Profile.single q).item x s).key = n) :
    ((Profile.single q).item x (flip S.k s)).key = n := by
  simpa only [single_key,symbol,flip,(D.ht_ne S.lk).symm,D.ht_ne S.ki,↓reduceIte] using a

theorem plain_full (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (no : ¬D.Represented (D.mark q.k)) {d : F} {n : ℕ}
    (test : n = 55 ∧ d = 0 ∨ n = 33 ∧ d = 1)
    {x : Mask A} {s : J → Bool}
    (a : ((Profile.single q).item x s).key = n) (h : S.hit d x) :
    1 ≤ w.src j q.k q.c x s := by
  have active : x (D.mark q.k) = 0 ∧ s q.k ≠ q.c ∧ x (D.value q.i q.b) = d := by
    rcases test with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨l,r⟩ := (key55_iff q x s).mp a
      exact ⟨(symbol_five.mp r).1,(symbol_five.mp r).2.2,(symbol_five.mp l).2.1⟩
    obtain ⟨l,r⟩ := (key33_iff q x s).mp a
    exact ⟨(symbol_three.mp r).1,(symbol_three.mp r).2.2,(symbol_three.mp l).2.1⟩
  have u := S.U_zero d active.1 active.2.2 h.1
  have f : x (D.mark q.k + D.value S.k S.d) = 0 := by rw [map_add,active.1,u,add_zero]
  exact src_upper_one reg hh Z w hw hfr q S.d S.top (no_code no) active.1 active.2.1 f h.2

theorem plain_offer (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (no : ¬D.Represented (D.mark q.k)) {d : F} {n : ℕ}
    (test : n = 55 ∧ d = 0 ∨ n = 33 ∧ d = 1) :
    Offers w q S.k n (fun x => ind (S.hit d x)) := by
  intro x s a
  dsimp only
  by_cases y : S.hit d x
  · have pay := add_le_add (S.plain_full reg hh w hw hfr no test a y)
      (S.plain_full reg hh w hw hfr no test (S.key_flip a) y)
    rw [ind_oneP y]
    linarith only [pay]
  rw [ind_zeroP y,mul_zero]
  exact add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1

include S in
theorem plain_C (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (no : ¬D.Represented (D.mark q.k)) (hpc : ¬D.pairedChild j)
    (one : number (Z q.i).code = 100) (hα : (w.numbers j).α ≤ 128)
    (b C : Bool) : cSide w q b C := by
  exact S.C_price reg hh w hpc one _ (fun _ => ind_nonneg _) (S.read_hit 0)
    (S.plain_offer reg hh w hw hfr no (.inl ⟨rfl,rfl⟩))
    (S.hit_mass reg hh (S.regular no) 0).ge (by linarith) b C

include S in
theorem plain_B (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (no : ¬D.Represented (D.mark q.k)) (hpc : ¬D.pairedChild j)
    (yes : D.Represented (D.mark q.i)) (hβ : (w.numbers j).β ≤ 88)
    (b C : Bool) : bSide w q b C := by
  exact S.B_price reg hh w hpc yes _ (fun _ => ind_nonneg _) (S.read_hit 1)
    (S.plain_offer reg hh w hw hfr no (.inr ⟨rfl,rfl⟩))
    (S.hit_mass reg hh (S.regular no) 1).ge (by linarith) b C

end Reservations.Selection.System.Transfer.LowPanel
