import Reservations.PaperLowUpper

/-!
# The exceptional relation J=C+D₀

When C vanishes, the upper witness is positive, namely a'.
The fresh orientation gives a full C payment or half a B payment
on one sign. The mask condition costs a factor of two.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.LowPanel
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family} (S : LowPanel q)
    {p : D.SinglePair q.k}

theorem C_mass (reg : D.Regular) (hh : D.Distinct) (d : F) :
    D.E 0 (fun x => lowMask q d x * miss (D.value S.t S.e) x) = 1/8 := by
  have f := D.pair_fresh hh (S.distinct hh).symm q.b S.e
  let test (b : F) (x : Mask A) :=
    ind (x (D.value q.i q.b) = d ∧ x (D.mark q.i) = 0 ∧
      x (D.value S.t S.e) = 0 ∧ x (D.mark S.t) = b)
  have e (b) : D.E 0 (test b) = 1/16 := fresh_atom_four reg f d 0 0 b
  have eq (x : Mask A) : lowMask q d x * miss (D.value S.t S.e) x = test 0 x + test 1 x := by
    rcases binary (x (D.mark S.t)) with h|h <;>
      simp [test,lowMask,miss,h,ind_and,mul_assoc,show ind True = 1 by simp [ind],show ind False = 0 by simp [ind]]
  rw [funext eq,D.E_add,e,e]
  norm_num

theorem exceptional_J (ex : S.exceptional) {x : Mask A}
    (a : x (D.mark q.i) = 0) (c : x (D.value S.t S.e) = 0) :
    x (D.mark S.k) = 0 := by
  rw [←show D.value S.t S.e + D.mark S.k = D.mark q.i from ex,map_add,c,zero_add] at a
  exact a

theorem exceptional_w (hh : D.Distinct) (ex : S.exceptional)
    (p : D.SinglePair q.k) : p.i = q.i ∧ p.b = !q.b :=
  (D.one_unique hh p.single p.earlier S.lk
    (p.pair.trans (add_comm _ _)) (S.exceptional_repr ex)).2.2

theorem exceptional_upper_B (hh : D.Distinct)
    (w : OwnerPlan Z) (ex : S.exceptional)
    (hp : Z q.k = .single p) (pk : p.k = S.k)
    {x : Mask A} {s : J → Bool}
    (a : ((Profile.single q).item x s).key = 33) (c : x (D.value S.t S.e) = 0)
    (pos : s S.k = p.c) : 1/2 ≤ w.src j q.k q.c x s := by
  have bnd := actual_upper_source w q (.inr rfl) a
  rw [hp] at bnd
  refine le_trans ?_ bnd
  obtain ⟨l,r⟩ := (key33_iff q x s).mp a
  obtain ⟨on,v,neg⟩ := symbol_three.mp l
  obtain ⟨hi,u,_⟩ := symbol_three.mp r
  obtain ⟨pi,pb⟩ := S.exceptional_w hh ex p
  have m : x (D.mark p.k) = 0 := pk.symm ▸ S.exceptional_J ex on c
  have val : x (D.value p.k p.c) = 1 := by
    rw [p.pair,map_add,pi,pb,active_bit _ q.b on,v] at hi
    exact add_left_cancel (hi.trans (double_zero _).symm)
  have low : D.symbol x s p.i p.b = 4 := by
    have n := bool_neP neg
    simp [symbol,pi,pb,on,active_bit _ q.b on,v,n,digit]
  have high : D.symbol x s p.k p.c = 4 := by
    have pc : s p.k = p.c := by rwa [pk]
    simp [symbol,pc,m,val,digit]
  simp only [Profile.read,singlePanel,hi,(active_bit p.zero q.c hi).trans u,low,high]
  exact source_B_half _ (single_layout p) _

theorem special_B_offer (hh : D.Distinct)
    (w : OwnerPlan Z) (ex : S.exceptional)
    (hp : Z q.k = .single p) (pk : p.k = S.k) :
    Offers w q S.k 33 (fun x => 1/4 * miss (D.value S.t S.e) x) := by
  intro x s a
  dsimp only
  by_cases c : x (D.value S.t S.e) = 0
  · rw [miss,ind_oneP c,show (2:ℝ)*(1/4*1)=1/2 by norm_num]
    by_cases pos : s S.k = p.c
    · exact le_add_of_le_of_nonneg (S.exceptional_upper_B hh w ex hp pk a c pos)
        (w.src_range _ _ _ _ _).1
    have other : flip S.k s S.k = p.c := by simp [flip,bool_shift _ _ pos]
    exact le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1
      (S.exceptional_upper_B hh w ex hp pk (S.key_flip a) c other)
  rw [miss,ind_zeroP c,mul_zero,mul_zero]
  exact add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1

theorem special_C_offer (w : OwnerPlan Z) (ex : S.exceptional)
    (hp : Z q.k = .single p) (pk : p.k = S.k) (code : (Profile.single p).code = .l100) :
    Offers w q S.k 55 (fun x => 1/2 * miss (D.value S.t S.e) x) := by
  intro x s a
  dsimp only
  by_cases c : x (D.value S.t S.e) = 0
  · have hit : S.hit 0 x :=
      ⟨c,S.exceptional_J ex (symbol_five.mp ((key55_iff q x s).mp a).1).1 c⟩
    have off := S.offer_hit w hp pk code (.inl ⟨rfl,rfl⟩) x s a
    simpa only [miss,ind_oneP c,ind_oneP hit] using off
  rw [miss,ind_zeroP c,mul_zero,mul_zero]
  exact add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1

theorem scaled_mass (reg : D.Regular) (hh : D.Distinct) (d : F) (v : ℝ) :
    D.E 0 (fun x => lowMask q d x * (v * miss (D.value S.t S.e) x)) = v * (1/8) := by
  simp_rw [mul_left_comm (lowMask q d _) v]
  rw [D.E_mul,S.C_mass reg hh]

theorem special_C (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (ex : S.exceptional) (hpc : ¬D.pairedChild j)
    (one : number (Z q.i).code = 100)
    (hp : Z q.k = .single p) (pk : p.k = S.k) (code : (Profile.single p).code = .l100)
    (hα : (w.numbers j).α ≤ 128) (b C : Bool) : cSide w q b C := by
  refine S.C_price reg hh w hpc one _ (fun x => mul_nonneg (by norm_num)
    (miss_bounds _ _).1) ?_ (S.special_C_offer w ex hp pk code)
    (S.scaled_mass reg hh 0 (1/2)).ge (by linarith) b C
  intro n hn x
  simp only [D.earlier_miss (below_of_top_lt (D.top S.t S.e) S.tk) n hn x]

theorem special_B (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (ex : S.exceptional) (hpc : ¬D.pairedChild j)
    (yes : D.Represented (D.mark q.i))
    (hp : Z q.k = .single p) (pk : p.k = S.k)
    (hβ : (w.numbers j).β ≤ 72) (b C : Bool) : bSide w q b C := by
  refine S.B_price reg hh w hpc yes _ (fun x => mul_nonneg (by norm_num)
    (miss_bounds _ _).1) ?_ (S.special_B_offer hh w ex hp pk)
    (S.scaled_mass reg hh 1 (1/4)).ge (by linarith) b C
  intro n hn x
  simp only [D.earlier_miss (below_of_top_lt (D.top S.t S.e) S.tk) n hn x]

end Reservations.Selection.System.Transfer.LowPanel
