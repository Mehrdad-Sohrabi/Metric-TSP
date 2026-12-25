import Reservations.PaperSourceOne

/-!
# Geometry of two residual representations

The common upper witness and the two distinct lower witnesses
have independent mark bits. A lower donor mark with top at or above
the common witness is a fourth independent pivot.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

structure ResidualPair (D : System I J A) (r : A) where
  k : J
  t : J
  z : J
  d : Bool
  e : Bool
  f : Bool
  tk : D.ht t < D.ht k
  zk : D.ht z < D.ht k
  left : r = D.value k d + D.value t e
  right : r = D.value k (!d) + D.value z f

theorem twice.pair {r : A} (h : twice D r) : Nonempty (ResidualPair D r) := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨t,e,tk,lt⟩ := hk true
  obtain ⟨z,f,zk,rt⟩ := hk false
  exact ⟨⟨k,t,z,true,e,f,tk,zk,lt,rt⟩⟩

namespace ResidualPair
variable {r : A} (P : ResidualPair D r)

theorem top : D.Top (D.ht P.k) r := D.repr_top _ _ P.tk P.left

theorem owner : D.mark P.k = D.value P.t P.e + D.value P.z P.f := by
  have eq : D.mark P.k + (D.value P.t P.e + D.value P.z P.f) = 0 := by
    rw [←D.partner P.k P.d,add_add_add_comm,←P.left,←P.right,double_zero]
  exact add_right_cancel (eq.trans (double_zero _).symm)

theorem distinct (hh : D.Distinct) : P.t ≠ P.z := by
  intro eq
  have h := P.owner
  rw [←eq] at h
  by_cases he : P.f = P.e
  · rw [he,double_zero] at h
    exact hh.nz _ h
  rw [bool_neP he,D.partner] at h
  exact P.tk.ne (congrArg D.ht (hh.inj h).symm)

theorem independent (hh : D.Distinct) : D.mark P.k ≠ D.mark P.t + D.mark P.z := by
  intro h
  have eq : D.value P.t (!P.e) + D.value P.z (!P.f) = 0 := by
    rw [←D.mark_partner,←D.mark_partner,add_add_add_comm,←P.owner,h,double_zero]
  have same : D.value P.t (!P.e) = D.value P.z (!P.f) :=
    add_right_cancel (eq.trans (double_zero _).symm)
  exact P.distinct hh (D.slot_unique hh same).1

theorem joint_marks (reg : D.Regular) (hh : D.Distinct) :
    D.E 0 (fun x => miss (D.mark P.k) x * miss (D.mark P.t) x * miss (D.mark P.z) x) = 1/8 :=
  D.disjoint_char reg.complete (D.mark_below _) (D.mark_below _) (D.mark_below _)
    (hh.nz _) (hh.nz _) (hh.nz _)
    (fun h => D.ht_ne P.tk (hh.inj h)) (fun h => D.ht_ne P.zk (hh.inj h))
    (fun h => P.distinct hh (hh.inj h)) (P.independent hh)

theorem joint_at (reg : D.Regular) (hh : D.Distinct)
    {i : J} {m : ℕ} (ta : D.Top m (D.mark i)) (hm : D.ht P.k ≤ m) :
    D.E 0 (fun x => miss (D.mark i) x *
      (miss (D.mark P.k) x * miss (D.mark P.t) x * miss (D.mark P.z) x)) = 1/16 := by
  have e : D.Earlier m (fun x =>
      miss (D.mark P.k) x * miss (D.mark P.t) x * miss (D.mark P.z) x) := by
    have low (w : J) (hw : D.ht w ≤ m) : D.Earlier m (miss (D.mark w)) :=
      D.earlier_miss (fun l hl => D.mark_lower w l (hw.trans hl))
    intro l hl x
    simp only [low P.k hm l hl x,low P.t (P.tk.le.trans hm) l hl x,
      low P.z (P.zk.le.trans hm) l hl x]
  rw [D.fair_draw ta (D.lower_top ta (D.mark_below i)) e,P.joint_marks reg hh]
  norm_num

theorem joint_mixed (reg : D.Regular) (hh : D.Distinct)
    {i : J} {m : ℕ} (ta : D.Top m (D.mark i)) (hm : D.ht P.k ≤ m) :
    D.E 0 (fun x => (1 - miss r x) * (miss (D.mark i) x *
      ind (x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0))) ≤ 1/32 := by
  have h := P.joint_at reg hh ta hm
  have lo : D.Below D.n r := by rw [P.left];exact D.below_add (D.value_below _ _) (D.value_below _ _)
  have half := mask_four_half reg (D.mark_below i) (D.mark_below P.k)
    (D.mark_below P.t) (D.mark_below P.z) lo
  let f := fun x : Mask A => miss (D.mark i) x * miss (D.mark P.k) x * miss (D.mark P.t) x *
    miss (D.mark P.z) x
  have eq (x : Mask A) :
      (1 - miss r x) * (miss (D.mark i) x *
        ind (x (D.mark P.k) = 0 ∧ x (D.mark P.t) = 0 ∧ x (D.mark P.z) = 0)) =
      f x - f x * miss r x := by
    simp only [f,miss,ind_and]
    ring
  rw [funext eq,D.E_sub]
  unfold f
  simp_rw [←mul_assoc] at h
  linarith only [half,h]

theorem four_neq {a : A} (hh : D.Distinct) (z : a ≠ 0)
    (n : a + D.mark P.k ≠ 0) :
    outside_two a (D.mark P.k) (D.mark P.t) ∨ outside_two a (D.mark P.k) (D.mark P.z) := by
  have ne : D.mark P.t ≠ D.mark P.z := fun h => P.distinct hh (hh.inj h)
  have off := P.independent hh
  have e : D.mark P.t ≠ D.mark P.k + D.mark P.z := by
    intro eq
    apply off
    rw [eq,add_assoc,double_zero,add_zero]
  have e' : D.mark P.z ≠ D.mark P.k + D.mark P.t := by
    intro eq
    apply off
    rw [eq,add_comm (D.mark P.k),←add_assoc,double_zero,zero_add]
  have chk (u : J) (hu : ¬outside_two a (D.mark P.k) (D.mark u)) :
      a = D.mark u ∨ a + D.mark P.k = D.mark u := by
    by_cases h : a + D.mark u = 0
    · exact .inl (add_right_cancel (h.trans (double_zero _).symm))
    have g : a + D.mark P.k + D.mark u = 0 := by
      by_contra bad
      exact hu ⟨z,n,h,bad⟩
    exact .inr (add_right_cancel (g.trans (double_zero _).symm))
  by_contra! bad
  rcases chk P.t bad.1 with h|h <;> rcases chk P.z bad.2 with g|g
  · exact ne (h.symm.trans g)
  · apply e'
    rw [←g,h,add_comm]
  · apply e
    rw [←h,g,add_comm]
  exact ne (h.symm.trans g)

end ResidualPair
variable [Fintype J]
theorem double_B_regular (reg : D.Regular) (hh : D.Distinct)
    (Z : D.Family) (w : OwnerPlan Z) (hw : NeedsReadable w) (ht : TrianglesNeed w)
    {j : J} (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (no : ¬D.Represented (D.mark q.k))
    (P : ResidualPair D (row q)) (ne : D.mark q.i ≠ row q + D.mark P.k)
    (hβ : (w.numbers j).β ≤ 32) (b C : Bool) : bSide w q b C := by
  have z : row q + D.mark q.i ≠ 0 := fun he =>
    row_ne_mark hh q (add_right_cancel (he.trans (double_zero _).symm))
  have n : row q + D.mark q.i + D.mark P.k ≠ 0 := by
    intro he
    apply ne
    rw [add_right_comm] at he
    exact (add_right_cancel (he.trans (double_zero _).symm)).symm
  rcases P.four_neq hh z n with a | a
  · exact one_triple_B reg hh Z w hw ht q hpc top no P.tk P.left a hβ b C
  exact one_triple_B reg hh Z w hw ht q hpc top no P.zk P.right a hβ b C

end Reservations.Selection.System.Transfer
