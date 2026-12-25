import Reservations.PaperShortSpare

/-!
# Frequency of the 1612 extra triple

On the complementary mask U=1, J=0, the active witness w and its
partner must both equal the state bit. The two other witnesses both
equal its complement. The four-slot atom and the independent pivot
thus give mass 1/32. The remaining orientation halves this mass.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ResidualPair
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J} {q : D.SinglePair j} {p : D.SinglePair q.k} (P : ResidualPair D (row q))

theorem spare_mask (pk : p.k = q.i) (v : F) (x : Mask A) :
    ind (x (row q) = v) * (miss (D.mark q.i) x * (miss (D.mark p.i) x * ind (P.opposite x))) =
    (1 - miss (D.value P.k P.d) x) *
      ind (x (D.value p.i p.b) = v ∧ x (D.value p.i (!p.b)) = v ∧
        x (D.value P.t P.e) = 1+v ∧ x (D.value P.z P.f) = 1+v) := by
  have hr : x (row q) = x (D.value P.k P.d) + x (D.value P.t P.e) :=
    (congrArg x P.left).trans (map_add _ _ _)
  have hj : x (D.mark P.k) = x (D.value P.t P.e) + x (D.value P.z P.f) :=
    (congrArg x P.owner).trans (map_add _ _ _)
  have hw : x (D.mark q.i) = x (D.value p.i p.b) + x (row q) :=
    (congrArg x (partner_sum q pk)).trans (map_add _ _ _)
  rw [marked_complement]
  simp only [miss,opposite,ind_mul_ind]
  apply ind_iff
  constructor
  · rintro ⟨r,m,w,a,u⟩
    have g : x (D.value p.i p.b) = v := by
      rw [hw,r] at m
      exact add_right_cancel (m.trans (double_zero _).symm)
    have c : x (D.value P.t P.e) = 1+v := by
      rw [←r,hr,u,←add_assoc,double_zero,zero_add]
    have f : x (D.value P.z P.f) = 1+v := by
      rw [hj,c] at a
      exact add_left_cancel (a.trans (double_zero _).symm)
    exact ⟨u,g,(active_bit _ p.b w).trans g,c,f⟩
  rintro ⟨u,g,b,c,f⟩
  have r : x (row q) = v := by rw [hr,u,c,←add_assoc,double_zero,zero_add]
  exact ⟨r,by rw [hw,g,r,double_zero],by rw [←D.partner p.i p.b,map_add,g,b,double_zero],
    by rw [hj,c,f,double_zero],u⟩

theorem spare_prob (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    (rel : D.mark q.i = P.form .UHK) (v : F) :
    D.E 0 (fun x => ind (x (row q) = v) * (miss (D.mark q.i) x *
      (miss (D.mark p.i) x * ind (P.opposite x)))) = 1/32 := by
  obtain ⟨lt,nt,nz⟩ := P.record_geometry hh pk rel
  let G (x : Mask A) := ind (x (D.value p.i p.b) = v ∧ x (D.value p.i (!p.b)) = v ∧
      x (D.value P.t P.e) = 1+v ∧ x (D.value P.z P.f) = 1+v)
  have low : D.Earlier (D.ht P.k) G := by
    intro l hl x
    simp only [G,LinearMap.add_apply,(D.top p.i p.b).1 _ (lt.trans_le hl),
      (D.top p.i (!p.b)).1 _ (lt.trans_le hl),(D.top P.t P.e).1 _ (P.tk.trans_le hl),
      (D.top P.z P.f).1 _ (P.zk.trans_le hl),add_zero]
  have atom : D.E 0 G = 1/16 :=
    fresh_atom_four reg (P.distinct_four hh pk lt nt nz) v v (1+v) (1+v)
  have h := D.fair_draw (D.top P.k P.d) (D.bound P.k) low
  rw [funext (P.spare_mask pk v)]
  change D.E 0 (fun x => (1 - miss (D.value P.k P.d) x) * G x) = _
  simp_rw [sub_mul,one_mul]
  rw [D.E_sub,h,atom]
  norm_num

variable [Fintype J]
theorem spare_mass (reg : D.Regular) (hh : D.Distinct) (pk : p.k = q.i)
    (rel : D.mark q.i = P.form .UHK) (isC : Bool) :
    PartnerAmount q p isC P.spare = 1/64 := by
  let v : F := if isC then 0 else 1
  let W (x : Mask A) := ind (x (row q) = v) * (miss (D.mark q.i) x * miss (D.mark p.i) x)
  let X : Draw J A := fun x s => W x * P.spare x s
  have eq (x : Mask A) (s : J → Bool) :
      X x s + X x (flip P.k s) = W x * ind (P.opposite x) := by
    unfold X
    rw [←mul_add,P.spare_fair]
  have h := congrArg D.mean (funext fun x => funext (eq x))
  rw [D.mean_add,D.mean_flip,D.mean_ignore] at h
  have mass := P.spare_prob reg hh pk rel v
  have md : D.mean X = 1/64 := by
    unfold W at h
    simp_rw [mul_assoc] at h
    linarith only [h,mass]
  have m0 (x : Mask A) :
      (if isC then miss (row q) x else 1 - miss (row q) x) = ind (x (row q) = v) := by
    cases isC
    · exact marked_complement _ _
    rfl
  unfold PartnerAmount
  simp_rw [m0]
  unfold X W at md
  simp_rw [mul_assoc] at md
  exact md

end Reservations.Selection.System.Transfer.ResidualPair
