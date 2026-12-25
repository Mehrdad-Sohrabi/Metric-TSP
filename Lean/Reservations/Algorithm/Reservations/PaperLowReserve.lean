import Reservations.PaperLowPlain

/-!
# One extra orientation for the 1502 record

When a=H+K and [a]=1, exactly one of the two lower marks is
active. With J=0 it supplies a triple for one orientation at k.
Together with the full-regime payment this also proves the high
B target. The extra freshness of D₀ in the record is unnecessary.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

namespace LowPanel
variable (S : LowPanel q)

theorem half_triple (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    (no : ¬D.Represented (D.mark q.k)) {x : Mask A} {s : J → Bool}
    (a : ((Profile.single q).item x s).key = 33)
    (u : x (D.mark S.k) = 0) (v : x (D.mark S.t) = 0) :
    1 ≤ w.src j q.k q.c x s + w.src j q.k q.c x (flip S.k s) := by
  have high : D.mark q.k = D.value q.i q.b + (D.value S.t S.e + D.value S.k S.d) := by
    rw [S.high];abel
  have pay (y : J → Bool) (h : ((Profile.single q).item x y).key = 33)
      (ev : evenSigns q.i S.t S.k q.b S.e S.d y) : 1 ≤ w.src j q.k q.c x y := by
    obtain ⟨l,r⟩ := (key33_iff q x y).mp h
    obtain ⟨act,_,neg⟩ := symbol_three.mp r
    exact triple_full reg hh Z w hw ht q (no_code no) act neg
      ⟨act,_,_,_,_,_,_,(S.distinct hh).symm,(D.ht_ne S.lk).symm,
        (D.ht_ne S.tk).symm,high,(symbol_three.mp l).1,v,u,ev⟩
  rcases flip_even q.b S.e S.d (D.ht_ne S.lk).symm (D.ht_ne S.tk).symm s with e|e
  · exact le_add_of_le_of_nonneg (pay s a e) (w.src_range _ _ _ _ _).1
  exact le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 (pay _ (S.key_flip a) e)

def reserve (x : Mask A) := ind (S.hit 1 x) + (1/2) * ind (S.hit 0 x)

theorem reserve_nn (x : Mask A) : 0 ≤ S.reserve x :=
  add_nonneg (ind_nonneg _) (mul_nonneg (by norm_num) (ind_nonneg _))

theorem reserve_read : D.Earlier (D.ht S.k) S.reserve := by
  intro n hn x
  unfold reserve
  simp only [S.read_hit 1 n hn x,S.read_hit 0 n hn x]

theorem reserve_mass (reg : D.Regular) (hh : D.Distinct) (ne : ¬S.exceptional) :
    D.E 0 (fun x => lowMask q 1 x * S.reserve x) = 3/32 := by
  have e : D.E 0 (fun x => lowMask q 1 x * ind (S.hit 0 x)) = 1/16 := by
    have h := fresh_atom_four reg (S.fresh hh ne) 1 0 0 0
    simp only [hit,lowMask,miss,ind_and,mul_assoc] at h ⊢
    exact h
  have eq (x : Mask A) : lowMask q 1 x * S.reserve x =
      lowMask q 1 x * ind (S.hit 1 x) + (1/2) * (lowMask q 1 x * ind (S.hit 0 x)) := by
    unfold reserve
    ring
  rw [funext eq,D.E_add,D.E_mul,S.hit_mass reg hh ne,e]
  norm_num

end LowPanel

namespace ResidualPair
variable (P : ResidualPair D (row q))

theorem lk (reg : D.Regular) (hh : D.Distinct) (lt : D.ht q.i < D.height (D.mark q.k)) :
    D.ht q.i < D.ht P.k := by
  have t : D.Top (D.height (D.mark q.k)) (row q) :=
    top_add_below (D.height_top reg (hh.nz _)) (below_of_top_lt (D.top _ _) lt)
  rwa [←D.unique_top t P.top]

def leftLow (h : D.ht q.i < D.ht P.k) (off : ¬paired q) : LowPanel q :=
  ⟨P.k,P.t,P.d,P.e,P.tk,h,P.left,off⟩

def rightLow (h : D.ht q.i < D.ht P.k) (off : ¬paired q) : LowPanel q :=
  ⟨P.k,P.z,!P.d,P.f,P.zk,h,P.right,off⟩

theorem low_no (hh : D.Distinct) (h : D.ht q.i < D.ht P.k) (off : ¬paired q) :
    ¬D.Represented (D.mark q.k) := by
  intro yes
  obtain ⟨p,hp,pc⟩ := single_partner (P.leftLow h off).top yes ((P.leftLow h off).off hh)
  have pd := other_bit ((P.rightLow h off).off hh) (p.pair.trans (add_comm _ _)) hp
  change p.c = !P.d at pc
  change p.c = !(!P.d) at pd
  have u := pc.symm.trans pd
  cases e : P.d <;> simp [e] at u

theorem reserve_offer (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w) (hfr : FullRegimeNeed w)
    (h : D.ht q.i < D.ht P.k) (off : ¬paired q) (eq : D.value q.i q.b = P.form .HK) :
    Offers w q P.k 33 (P.leftLow h off).reserve := by
  let S := P.leftLow h off
  have no := P.low_no hh h off
  intro x s a
  change 2 * S.reserve x ≤ _
  by_cases y : S.hit 1 x
  · have m : ¬S.hit 0 x := fun e => zero_ne_one (e.1.symm.trans y.1)
    rw [LowPanel.reserve,ind_zeroP m, mul_zero,add_zero]
    exact S.plain_offer reg hh w hw hfr no (.inr ⟨rfl,rfl⟩) x s a
  rw [LowPanel.reserve,ind_zeroP y,zero_add]
  by_cases c : S.hit 0 x
  · rw [ind_oneP c,show (2:ℝ) * (1/2*1) = 1 by norm_num]
    have bit := (symbol_three.mp ((key33_iff q x s).mp a).1).2.1
    change D.value q.i q.b = D.mark P.t + D.mark P.z at eq
    rw [eq,map_add] at bit
    rcases binary (x (D.mark P.t)) with b|b
    · exact S.half_triple reg hh w hw ht no a c.2 b
    rw [b] at bit
    have bz : x (D.mark P.z) = 0 := add_left_cancel (bit.trans (add_zero _).symm)
    exact (P.rightLow h off).half_triple reg hh w hw ht no a c.2 bz
  rw [ind_zeroP c,mul_zero,mul_zero]
  exact add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1

theorem reserve_B (reg : D.Regular) (hh : D.Distinct)
    (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w) (hfr : FullRegimeNeed w)
    (hpc : ¬D.pairedChild j) (yes : D.Represented (D.mark q.i))
    (h : D.ht q.i < D.ht P.k) (off : ¬paired q) (eq : D.value q.i q.b = P.form .HK)
    (hβ : (w.numbers j).β ≤ 96) (b C : Bool) : bSide w q b C := by
  let S := P.leftLow h off
  exact S.B_price reg hh w hpc yes S.reserve S.reserve_nn S.reserve_read
    (P.reserve_offer reg hh w hw ht hfr h off eq)
    (S.reserve_mass reg hh (S.regular (P.low_no hh h off))).ge (by linarith) b C

end ResidualPair
end Reservations.Selection.System.Transfer
