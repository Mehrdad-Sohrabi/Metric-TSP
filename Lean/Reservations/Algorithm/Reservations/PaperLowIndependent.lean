import Reservations.PaperLowExtra

/-!
# Lower witness marks stay individually fair on the anomalous panel

For either witness of h_a=z+t, its mark R is outside the plane
of a, and none of R, R+h_a, R+a, R+a' is a slot. In either
exceptional form of h_w, representatives for the cosets generated
by C and J modulo this plane are 0, c, w, w'. This proves fairness
without a joint independence assumption on the two witness marks.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j}

theorem early_plus_slot (hh : D.Distinct) {k i : J} (ki : D.ht k < D.ht i)
    (b : Bool) : D.Nonslot (D.mark k + D.value i b) := by
  have lo : D.Below (D.ht i) (D.mark k) := fun n hn => D.mark_lower k n (ki.le.trans hn)
  have top := top_add_below (D.top i b) lo
  intro l e h
  rw [add_comm] at h
  have il := D.inj (D.unique_top top (h.symm ▸ D.top l e))
  subst l
  by_cases same : e = b
  · rw [same] at h
    exact hh.nz k (add_left_cancel (h.trans (add_zero _).symm))
  rw [bool_neP same] at h
  have v : D.mark k = D.mark i := by
    rw [←D.partner i b,←h,←add_assoc,double_zero,zero_add]
  exact (D.ht_ne ki).symm (hh.inj v)

theorem witness_outside (hh : D.Distinct) (q : D.SinglePair j)
    {k : J} (ki : D.ht k < D.ht q.i)
    (off : D.Nonslot (D.mark k + D.mark q.i)) :
    outside_two (D.mark k) (D.value q.i q.b) (D.mark q.i) ∧
    ∀ (l : J) (e : Bool),
      outside_two (D.mark k + D.value l e) (D.value q.i q.b) (D.mark q.i) := by
  refine ⟨outside_plane q (hh.nz k) (hh.sep _ _ _)
    (fun e => (D.ht_ne ki).symm (hh.inj e)) (hh.sep _ _ _),fun l e => ?_⟩
  apply outside_plane q
  · exact fun u => hh.sep _ _ _ (zero_sum u)
  · intro h
    exact early_plus_slot hh ki q.b l e (by rw [←h,←add_assoc,double_zero,zero_add])
  · intro h
    exact off l e (by rw [←h,←add_assoc,double_zero,zero_add])
  intro h
  exact early_plus_slot hh ki (!q.b) l e (by rw [←h,←add_assoc,double_zero,zero_add])

namespace LowPanel
variable (S : LowPanel q) {p : D.SinglePair q.k}

theorem alternate_witness (pk : p.k = S.k) (pc : p.c = !S.d) (bad : S.anomaly p) :
    D.mark S.k = D.value p.i (!p.b) + D.mark q.i ∨
    D.mark S.k = D.value p.i (!p.b) + D.value q.i (!q.b) := by
  have direct : D.mark S.k =
      D.value S.t S.e + (D.value p.i p.b + D.value q.i q.b) := by
    rw [←S.witness pk pc,←add_assoc,double_zero,zero_add]
  rcases bad with h|h
  · left
    rw [direct,←D.mark_partner p.i p.b,h,←D.partner q.i q.b]
    calc
      _ = D.value S.t S.e + (D.value p.i p.b + D.value q.i q.b) +
          (D.value q.i (!q.b) + D.value q.i (!q.b)) := by rw [double_zero,add_zero]
      _ = _ := by abel
  right
  rw [direct,←D.mark_partner p.i p.b,h,←D.mark_partner q.i q.b]
  calc
    _ = D.value S.t S.e + (D.value p.i p.b + D.value q.i q.b) +
        (D.mark q.i + D.mark q.i) := by rw [double_zero,add_zero]
    _ = _ := by abel

theorem fair_witness (reg : D.Regular) (hh : D.Distinct)
    (pk : p.k = S.k) (pc : p.c = !S.d) (bad : S.anomaly p)
    {k : J} (ki : D.ht k < D.ht q.i) (off : D.Nonslot (D.mark k + D.mark q.i)) :
    D.E 0 (fun x => miss (D.value q.i q.b) x * miss (D.mark q.i) x *
      miss (D.value S.t S.e) x * miss (D.mark S.k) x * miss (D.mark k) x) =
    D.E 0 (fun x => miss (D.value q.i q.b) x * miss (D.mark q.i) x *
      miss (D.value S.t S.e) x * miss (D.mark S.k) x) / 2 := by
  obtain ⟨first,rows⟩ := witness_outside hh q ki off
  refine fair_after_four reg (D.value_below _ _) (D.mark_below _) (D.value_below _ _)
    (D.mark_below _) (D.mark_below _) first (rows _ _) ?_ ?_
  · rcases S.alternate_witness pk pc bad with h|h
    · rw [h,←add_assoc]
      exact (rows _ _).add₂
    rw [h,←D.mark_partner q.i q.b,←add_assoc,←add_assoc]
    exact (rows _ _).add₁.add₂
  rw [add_assoc,S.witness pk pc,←add_assoc]
  exact (rows _ _).add₁

variable [Fintype J]
theorem active_mass (reg : D.Regular) (hh : D.Distinct)
    (pk : p.k = S.k) (pc : p.c = !S.d) (bad : S.anomaly p)
    (v : D.SinglePair q.i) :
    D.E 0 (fun x => lowMask q 0 x * (ind (S.hit 0 x) *
      ind (x (D.mark v.i) = 0 ∨ x (D.mark v.k) = 0))) ≤
      (3/4) * D.E 0 (fun x => lowMask q 0 x * ind (S.hit 0 x)) := by
  have off₁ : D.Nonslot (D.mark v.i + D.mark q.i) := by
    rw [v.pair,←add_assoc,add_comm (D.mark v.i),D.mark_partner]
    exact fun j b => slot_add_slot_ne hh _ _ _ _ _ _
  have off₂ : D.Nonslot (D.mark v.k + D.mark q.i) := by
    rw [v.pair,add_left_comm,add_comm (D.mark v.k),D.mark_partner]
    exact fun j b => slot_add_slot_ne hh _ _ _ _ _ _
  have h := couple_active reg (D.value_below q.i q.b) (D.mark_below q.i)
    (D.value_below S.t S.e) (D.mark_below S.k) (D.mark_below v.i) (D.mark_below v.k)
    (S.fair_witness reg hh pk pc bad (v.earlier.trans v.below) off₁)
    (S.fair_witness reg hh pk pc bad v.below off₂)
  simp only [hit,lowMask,ind_and,miss,mul_assoc] at h ⊢
  exact h

end LowPanel
end Reservations.Selection.System.Transfer
