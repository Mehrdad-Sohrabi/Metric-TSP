import Reservations.PaperLowReserve

/-!
# Represented upper donor through the other residual slot

The triple U,C,a rules out code 200 by the child law. At J=0,
both upper witnesses have equal first bit. Flipping the fresh
orientation of U' makes at least one entry full when that bit is
zero. On J_C the same holds with first bit one if both are active.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j : J} {q : D.SinglePair j} {Z : D.Family}

def NoPairedTriple (D : System I J A) : Prop :=
  ∀ j (_ : D.SinglePair j), D.pairedChild j → ∀ (i k l : J) (b c e : Bool),
    i ≠ k → i ≠ l → k ≠ l →
    D.mark j = D.value i b + (D.value k c + D.value l e) → False

theorem upper_low_read :
    ∀ (d v h : F) (a b u : Bool), (v = 0 ∨ d = 0 ∧ h = 0) →
      50000000000 ≤
        smallRead .l100 d u (10*digit v h a + digit v 0 b) +
        smallRead .l100 d u (10*digit v h a + digit v 0 (!b)) := by
  decide +kernel

theorem upper_low_values (d v h : F) (a b u : Bool) (hit : v = 0 ∨ d = 0 ∧ h = 0) :
    1 ≤ tableSource .l100 ⟨d,0,u,10*digit v h a + digit v 0 b⟩ +
      tableSource .l100 ⟨d,0,u,10*digit v h a + digit v 0 (!b)⟩ := by
  refine le_trans ?_ (add_le_add (small_le _ _) (small_le _ _))
  rw [small_read,small_read,←add_div,le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast upper_low_read d v h a b u hit

theorem actual_upper_source (w : OwnerPlan Z) (q : D.SinglePair j)
    {x : Mask A} {s : J → Bool} {n : ℕ} (test : n = 55 ∨ n = 33)
    (a : ((Profile.single q).item x s).key = n) :
    tableSource (Z q.k).code ((Z q.k).read x s) ≤ w.src j q.k q.c x s := by
  have pay : x (D.mark q.k) = 0 ∧ s q.k ≠ q.c := by
    rcases test with rfl|rfl
    · obtain ⟨hi,_,hs⟩ := symbol_five.mp ((key55_iff q x s).mp a).2
      exact ⟨hi,hs⟩
    obtain ⟨hi,_,hs⟩ := symbol_three.mp ((key33_iff q x s).mp a).2
    exact ⟨hi,hs⟩
  have blind : (Z q.k).read x (flip j s) = (Z q.k).read x s := by
    apply (readable_read (Z q.k)).2
    intro t ht
    have ne : t ≠ j := by intro eq;rw [eq] at ht;have := q.below;omega
    simp only [flip,ne,↓reduceIte]
  exact src_ge_table_all Z w (D.ht_ne q.below) pay.1 pay.2 blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)

namespace LowPanel
variable (S : LowPanel q) {p : D.SinglePair q.k}

theorem selected (hh : D.Distinct) (Z : D.Family) (noPair : NoPairedTriple D)
    (upper : D.Represented (D.mark q.k)) :
    ∃ p : D.SinglePair q.k, Z q.k = .single p ∧ p.k = S.k ∧ p.c = !S.d ∧
      (Profile.single p).code = .l100 := by
  obtain ⟨p,hp,pk,pc⟩ := selected_partner Z S.top upper (S.off hh)
  have one : ¬D.pairedChild q.k := fun paired =>
    noPair q.k p paired _ _ _ _ _ _ (D.ht_ne S.tk) (D.ht_ne S.lk) (S.distinct hh) S.high
  exact ⟨p,hp,pk,pc,by simp [Profile.code,one]⟩

theorem upper_pair (w : OwnerPlan Z) (hp : Z q.k = .single p) (pk : p.k = S.k)
    (code : (Profile.single p).code = .l100)
    {x : Mask A} {s : J → Bool} {n : ℕ}
    (test : n = 55 ∨ n = 33) (a : ((Profile.single q).item x s).key = n)
    (act : x (D.mark S.k) = 0) (high : x (D.value S.k S.d) = 0 ∨
      x (D.value q.k q.c) = 0 ∧ x (D.mark p.i) = 0) :
    1 ≤ w.src j q.k q.c x s + w.src j q.k q.c x (flip S.k s) := by
  have on : x (D.mark q.k) = 0 := by
    rcases test with rfl|rfl
    · exact (symbol_five.mp ((key55_iff q x s).mp a).2).1
    exact (symbol_three.mp ((key33_iff q x s).mp a).2).1
  have wi : x (D.value p.i p.b) = x (D.value S.k S.d) := by
    rw [p.pair,map_add,pk,active_bit _ S.d act] at on
    exact add_right_cancel (on.trans (double_zero _).symm)
  have pi := p.earlier
  rw [pk] at pi
  have bound := add_le_add (actual_upper_source w q test a)
    (actual_upper_source w q test (S.key_flip a))
  rw [hp] at bound
  refine le_trans ?_ bound
  simp only [code,Profile.read,singlePanel,symbol,pk,active_bit _ S.d act,
    active_bit _ q.c on,wi,on,act,flip,D.ht_ne S.ki,(D.ht_ne pi).symm,↓reduceIte,label_flip]
  exact upper_low_values _ _ _ _ _ _ high

theorem offer_hit (w : OwnerPlan Z) (hp : Z q.k = .single p) (pk : p.k = S.k)
    (code : (Profile.single p).code = .l100)
    {d : F} {n : ℕ} (test : n = 55 ∧ d = 0 ∨ n = 33 ∧ d = 1) :
    Offers w q S.k n (fun x => 1/2 * ind (S.hit d x)) := by
  intro x s a
  dsimp only
  by_cases y : S.hit d x
  · have active : x (D.mark q.k) = 0 ∧ x (D.value q.i q.b) = d := by
      rcases test with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · obtain ⟨l,r⟩ := (key55_iff q x s).mp a
        exact ⟨(symbol_five.mp r).1,(symbol_five.mp l).2.1⟩
      obtain ⟨l,r⟩ := (key33_iff q x s).mp a
      exact ⟨(symbol_three.mp r).1,(symbol_three.mp l).2.1⟩
    rw [ind_oneP y, show (2:ℝ)*(1/2*1) = 1 by norm_num]
    exact S.upper_pair w hp pk code (test.imp And.left And.left) a y.2
      (.inl (S.U_zero _ active.1 active.2 y.1))
  rw [ind_zeroP y,mul_zero,mul_zero]
  exact add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1

end LowPanel
end Reservations.Selection.System.Transfer
