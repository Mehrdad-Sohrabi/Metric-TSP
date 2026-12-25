import Reservations.ZeroTodayStarExtra

/-!
# §13. At H* the single-neighbor discount is always available

On the lower side a strict pivot separates G from both slot planes.
On the higher side the partner f′ or its mark is left over in the
other lower plane. This excludes the dependence in either order.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData.Star
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M i y : J} {p b a q : Bool} (S : Star D j M p)

theorem plane_low {i n} (l : D.ht i ≤ n) (a : Bool) (v w : F)
    (hi : D.ht i < n ∨ v = 0) : D.Below n (D.plane i a v w) := by
  intro k e
  rw [plane,map_add,map_smul,map_smul,D.mark_lower _ _ (l.trans e),smul_zero,add_zero]
  rcases hi with h|h
  · rw [(D.top _ _).1 _ (h.trans_le e),smul_zero]
  rw [h,zero_smul]

theorem plane_shift (hh : D.Distinct) {c f : J} (ne : c ≠ f) (b e : Bool) (v w : F) :
    D.mark c + D.value f (!e) ≠ D.plane c b v w ∧
    D.value c (!b) + D.mark f ≠ D.plane c b v w := by
  constructor
  · intro h
    apply D.slot_ne f (!e)
    have t : D.plane f (!e) 1 0 = D.plane c b v (1+w) := by
      have eq := (cancel_left h.symm).symm
      rw [show D.plane f (!e) 1 0 = D.value f (!e) by simp [plane],eq]
      rw [plane,plane,add_smul,one_smul,add_assoc,add_comm _ (D.mark c)]
    simpa [plane] using D.planes_disjoint hh ne.symm (!e) b t
  intro h
  apply hh.nz f
  have e' : D.plane f e 0 1 = D.plane c b (1+v) (1+w) := by
    rw [←add_mate,←h,←add_assoc,double_zero,zero_add]
    simp [plane]
  simpa [plane] using D.planes_disjoint hh ne.symm e b e'

theorem upper_free (reg : D.Regular) (hh : D.Distinct) (h : Higher D j M p)
    (B C : Arm D j M p) (ne : B.t ≠ C.t)
    (tail : remRow D j M (!p) = D.value B.t (!B.b) + D.value C.t (!C.b))
    (s t v w : F) :
    D.mark M ≠ D.plane B.u B.a s t + D.plane B.t B.b v w := by
  have ht : D.Top (D.ht B.u) (D.mark M) := by
    have e := top_add_below (arm_top B) (lower_below reg hh h.low B)
    rw [rem_sum] at e
    exact e
  intro bad
  have lower := plane_low B.lt.le B.b v w (.inl B.lt)
  have no (e : D.Below (D.ht B.u) (D.plane B.u B.a s t)) : False := by
    rw [bad] at ht
    exact (lt_irrefl _) (D.lower_top ht (D.below_add e lower))
  rcases D.plane_values B.u B.a s t with z|m|⟨d,l⟩
  · exact no (by rw [z];exact fun _ _ => map_zero _)
  · exact no (by rw [m];exact D.mark_lower _)
  rw [l] at bad
  have eq := cancel_left bad
  have e : remRow D j M p + remRow D j M (!p) + D.value B.u d = D.plane B.t B.b v w := by
    rw [rem_sum,eq]
  have g := plane_shift hh ne B.b C.b v w
  rw [add_right_comm] at e
  by_cases bit : d = B.a
  · rw [bit,cancel_left B.eq,tail,←add_assoc,D.partner] at e
    exact g.1 e
  have alt := C.eq
  rw [C.same_top B,other_label hh B C ne] at alt
  rw [bool_neP bit,cancel_left alt,tail,add_left_comm,D.partner] at e
  exact g.2 e

include S in
theorem free (reg : D.Regular) (hh : D.Distinct) (h : Higher D j M p)
    (ne : y ≠ i) (side : remRow D j M q = D.value y a + D.value i b) (s t v w : F) :
    D.mark M ≠ D.plane y a s t + D.plane i b v w := by
  by_cases qp : q = p
  swap
  · rw [bool_neP qp] at side
    have low : D.height (remRow D j M (!p)) < D.height (remRow D j M (!(!p))) := by
      rw [Bool.not_not];exact h.low
    obtain ⟨l,r⟩ := lower_plane reg hh low ne side
    rw [Bool.not_not] at l r
    have ht := top_add_below (rem_ge reg hh j M p)
      (show D.Below (D.height (remRow D j M p)) (remRow D j M (!p))
        from fun _ e => (rem_ge reg hh _ _ _).1 _ (h.low.trans_le e))
    rw [rem_sum] at ht
    intro e
    rw [e] at ht
    exact (lt_irrefl _) (D.lower_top ht (D.below_add (plane_low l.le a s t (.inl l))
      (plane_low r.le b v w (.inl r))))
  subst q
  obtain ⟨L,ord⟩ := pair_order ne side
  have yes (s t v w : F) : D.mark M ≠ D.plane L.u L.a s t + D.plane L.t L.b v w := by
    by_cases z : L.a = S.B.a
    · rw [L.unique hh S.B z]
      exact upper_free reg hh h S.B S.C S.ne S.tail _ _ _ _
    rw [L.unique hh S.C ((bool_neP z).trans (other_label hh S.B S.C S.ne).symm)]
    exact upper_free reg hh h S.C S.B S.ne.symm (S.tail.trans (add_comm _ _)) _ _ _ _
  rcases ord with ⟨u,f,z,g⟩|⟨u,f,z,g⟩
  · rw [←u,←f,←z,←g]
    exact yes _ _ _ _
  rw [←u,←f,←z,←g,add_comm]
  exact yes _ _ _ _

end Reservations.Selection.System.Transfer.ZeroData.Star
#print axioms Reservations.Selection.System.Transfer.ZeroData.Star.free
