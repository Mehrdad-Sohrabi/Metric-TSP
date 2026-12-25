import Reservations.PaperTwinPanel

/-!
# Exact lower contribution when both donors use w

The mark and slot at each witness form two disjoint planes. Under
the lower zero mark, the positive or zero residual bit fixes both
slots when the two witness marks are zero. This four-bit event has
mass 1/16 in either state.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1700000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

theorem marked_complement (a : A) (x : Mask A) : 1 - miss a x = ind (x a = 1) := by
  rcases binary (x a) with h|h <;> simp [miss,ind,h]

theorem twin_row (q : D.SinglePair j) {p : D.SinglePair q.k} (pk : p.k = q.i)
    {h : D.SinglePair q.i} (hk : h.k = p.i) (hc : h.c = !p.b) :
    row q = D.mark p.i + D.value h.i h.b := by
  rw [mark_row q pk,h.pair,hk,hc,add_assoc,add_comm (D.value p.i _),D.partner,add_comm]

theorem twin_atom (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) {p : D.SinglePair q.k} (pk : p.k = q.i)
    {h : D.SinglePair q.i} (hk : h.k = p.i) (hc : h.c = !p.b) (v : F) :
    D.E 0 (fun x => ind (x (row q) = v) *
      (miss (D.mark q.i) x * (miss (D.mark p.i) x * miss (D.mark h.i) x))) = 1/16 := by
  have ne : p.i ≠ h.i := by rw [←hk]; exact D.ht_ne h.earlier
  have e (x : Mask A) : ind (x (row q) = v) *
      (miss (D.mark q.i) x * (miss (D.mark p.i) x * miss (D.mark h.i) x)) =
      ind (x (D.value p.i p.b) = v ∧ x (D.mark p.i) = 0 ∧
        x (D.value h.i h.b) = v ∧ x (D.mark h.i) = 0) := by
    simp only [miss,ind_mul_ind]
    apply ind_iff
    have a := congrArg x (twin_row q pk hk hc)
    have b := congrArg x (mark_row q pk)
    rw [map_add] at a b
    constructor
    · rintro ⟨r,l,w,z⟩
      rw [w,zero_add] at a
      rw [l,zero_add] at b
      exact ⟨b.symm.trans r,w,a.symm.trans r,z⟩
    rintro ⟨u,w,t,z⟩
    rw [w,zero_add,t] at a
    rw [a,u] at b
    exact ⟨a,add_right_cancel (b.symm.trans (zero_add _).symm),w,z⟩
  rw [funext e]
  exact pair_atom reg hh ne _ _ _

variable [Fintype J]
theorem twin_means (reg : D.Regular) (hh : D.Distinct)
    (q : D.SinglePair j) {p : D.SinglePair q.k} (pk : p.k = q.i)
    {h : D.SinglePair q.i} (hk : h.k = p.i) (hc : h.c = !p.b) :
    PartnerAmount q p true (twin_C D h.i h.b) = 3/32 ∧
    PartnerAmount q p false (twin_B D h.i h.b) = 1/64 := by
  let G (v : F) := fun x : Mask A => ind (x (row q) = v) *
    (miss (D.mark q.i) x * (miss (D.mark p.i) x * miss (D.mark h.i) x))
  have g1 (v : F) : D.E 0 (G v) = 1/16 := twin_atom reg hh q pk hk hc v
  constructor
  · have e (x : Mask A) (s : J → Bool) :
        miss (row q) x * (miss (D.mark q.i) x * (miss (D.mark p.i) x * twin_C D h.i h.b x s)) =
        miss (row q) x * (miss (D.mark q.i) x * miss (D.mark p.i) x) -
          G 0 x * ind (s h.i = !h.b) := by
      unfold G twin_C miss
      ring
    simp only [PartnerAmount,↓reduceIte]
    rw [funext fun x => funext (e x),D.mean_sub,D.mean_ignore,D.coin_half,g1,
      late_partner_mask reg hh q pk]
    norm_num
  have e (x : Mask A) (s : J → Bool) :
      (1 - miss (row q) x) * (miss (D.mark q.i) x * (miss (D.mark p.i) x * twin_B D h.i h.b x s)) =
        1/2 * (G 1 x * ind (s h.i = h.b)) := by
    rw [marked_complement]
    unfold G twin_B
    ring
  simp only [PartnerAmount,Bool.false_eq_true,↓reduceIte]
  rw [funext fun x => funext (e x),D.mean_mul,D.coin_half,g1]
  norm_num

theorem twin_bounds (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (ta : D.Top (D.ht p.i) (D.mark q.i)) (rep : D.Represented (D.mark q.i))
    (hα : (w.numbers j).α ≤ 416) (hβ : (w.numbers j).β ≤ 40)
    (b C : Bool) : cSide w q b C ∧ bSide w q b C := by
  obtain ⟨h,hz,hk,hc⟩ := late_partner Z q pk ta rep
  have ne : h.i ≠ p.i := by rw [←hk]; exact (D.ht_ne h.earlier).symm
  have lt := h.earlier.trans h.below
  obtain ⟨ac,ab⟩ := twin_read (D:=D) lt h.b
  obtain ⟨yc,yb⟩ := twin_offers Z w q p pk h hz hk hc
  obtain ⟨mc,mb⟩ := twin_means reg hh q pk hk hc
  constructor
  · have c := partner_base_C reg hh Z w q hpc top p pk hp _ ac
      (by intro x s; simp [twin_C,flip,ne]) yc b C
    rw [mc] at c
    unfold cSide Totals.takeC
    linarith only [c,hα]
  have d := partner_base_B reg hh Z w q hpc top p pk hp _ ab
    (by intro x s; simp [twin_B,flip,ne]) yb b C
  rw [mb] at d
  unfold bSide Totals.takeB
  linarith only [d,hβ]

end Reservations.Selection.System.Transfer
