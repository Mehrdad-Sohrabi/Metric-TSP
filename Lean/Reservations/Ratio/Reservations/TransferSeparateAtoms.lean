import Reservations.TransferSeparateWitness
import Reservations.TransferSeparateAverage

/-!
# Character inequalities for the double lower panel

Every nonempty sum of the four lower rows is nonzero by the
disjointness of the two slot planes. Five specified translates
by w also give mean zero. On all other translates used by the
certificates only nonnegativity is needed.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1650000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}


variable [Fintype J] (g : Frame q) (p : D.Doubled g.L) (U : Window q)

theorem two_planes (hh : D.Distinct) (a b c d : F)
    (nonzero : ¬(a = 0 ∧ b = 0 ∧ c = 0 ∧ d = 0)) :
    D.plane p.k p.b a b + D.plane p.l p.c c d ≠ 0 := by
  intro z
  have e := add_right_cancel (z.trans (double_zero _).symm)
  have y := D.planes_disjoint hh p.ne p.b p.c e
  have ab := D.plane_zero hh _ _ _ _ y
  have cd := D.plane_zero hh _ _ _ _ (e.symm.trans y)
  exact nonzero ⟨ab.1,ab.2,cd⟩

theorem atom_sign (r : Atom) (n : ℤ) (allowed : r.zero || 0 ≤ n) :
    0 ≤ (4*(n:ℝ))*U.coeff (r.row (g.rows p)) := by
  have top := g.pivot p U
  have ck := p.lt.trans_eq top
  have fl := p.lt'.trans_eq top
  have lc : D.Below (level D g.L) (D.value p.k p.b) := fun _ h => (D.top _ _).1 _ (ck.trans_le h)
  have lf : D.Below (level D g.L) (D.value p.l p.c) := fun _ h => (D.top _ _).1 _ (fl.trans_le h)
  have lh : D.Below (level D g.L) (D.mark p.k) := fun _ h => D.mark_lower _ _ (ck.le.trans h)
  have lk : D.Below (level D g.L) (D.mark p.l) := fun _ h => D.mark_lower _ _ (fl.le.trans h)
  have z (a : A) (e : U.coeff a = 0) : 0 ≤ (4*(n:ℝ))*U.coeff a := by rw [e,mul_zero]
  have nz (a : A) (h : 0 ≤ n) (e : 0 ≤ U.coeff a) : 0 ≤ (4*(n:ℝ))*U.coeff a :=
    mul_nonneg (mul_nonneg (by norm_num) (by exact_mod_cast h)) e
  cases r <;> simp only [Atom.row,Frame.rows]
  · apply z
    apply g.lowerZero U lc
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 0 0 0 (by decide)
  · apply z
    apply g.lowerZero U lf
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 0 1 0 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lc lf)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 0 1 0 (by decide)
  · apply z
    apply g.lowerZero U lh
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 1 0 0 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lc lh)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 1 0 0 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lf lh)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 1 1 0 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add (D.below_add lc lf) lh)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 1 1 0 (by decide)
  · apply z
    apply g.lowerZero U lk
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 0 0 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lc lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 0 0 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lf lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 0 1 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add (D.below_add lc lf) lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 0 1 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add lh lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 1 0 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add (D.below_add lc lh) lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 1 0 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add (D.below_add lf lh) lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 0 1 1 1 (by decide)
  · apply z
    apply g.lowerZero U (D.below_add (D.below_add (D.below_add lc lf) lh) lk)
    simpa only [plane,one_smul,zero_smul,zero_add,add_zero,add_assoc,add_left_comm,add_comm] using
      two_planes g p U.hh 1 1 1 1 (by decide)
  · exact z _ (g.zeroW U)
  · exact z _ (g.addSlot U ck ⟨p.i,p.d,p.left.trans (add_comm _ _)⟩)
  · exact z _ (g.addSlot U fl ⟨p.i,!p.d,p.right.trans (add_comm _ _)⟩)
  · rw [← p.parent]
    exact z _ (g.addMark U top.le)
  · exact z _ (g.addMark U ck.le)
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add lc lh))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add lf lh))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add (D.below_add lc lf) lh))
  · exact z _ (g.addMark U fl.le)
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add lc lk))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add lf lk))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add (D.below_add lc lf) lk))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add lh lk))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addW U (D.below_add (D.below_add (D.below_add lc lf) lh) lk))
  · exact z _ (g.zeroMark U)
  · exact z _ (g.zeroWT U)
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addWT U (D.below_add lc lf))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addWT U (D.below_add (D.below_add lc lh) lk))
  · exact nz _ (by simpa [Atom.zero] using allowed) (g.addWT U (D.below_add (D.below_add lf lh) lk))

theorem Atom.row_bits (r : Atom) (R : Rows A) (x : Mask A) :
    r.row (R.bits x) = x (r.row R) := by
  cases r <;> simp only [Atom.row,Rows.bits,map_add]

theorem weighted (d : Witness) (allowed : Witness.allowed d = true) :
    2048 ≤ U.mu (fun x _ => (cost ((g.rows p).bits x) d : ℝ)) := by
  induction d with
  | nil =>
    simp only [cost,Int.cast_ofNat,U.const,le_refl]
  | cons a d ih =>
    rcases a with ⟨n,r⟩
    rw [Witness.allowed,List.all_cons,Bool.and_eq_true] at allowed
    have e := allowed
    have h := atom_sign g p U r n e.1
    have k := ih e.2
    unfold Window.coeff at h
    simp only [cost,Int.cast_add,Int.cast_mul,Int.cast_ofNat,Atom.row_bits,sign_eq,U.plus,U.times]
    linarith only [h,k]

end Reservations.Selection.System.Transfer.Separate
#print axioms Reservations.Selection.System.Transfer.Separate.weighted
