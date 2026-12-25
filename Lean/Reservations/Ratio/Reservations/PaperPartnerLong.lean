import Reservations.PaperPartnerBase
import Reservations.PaperRecordMass

/-!
# The witness above the residual pivot

If the represented donor has witness w above R, the lower mark has
top w. At a zero lower layout its full regime supplies the missing
negative C outcome. Otherwise its representation uses the opposite
of w and another lower witness z.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1900000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

theorem partner_sum (q : D.SinglePair j) {p : D.SinglePair q.k} (pk : p.k = q.i) :
    D.mark q.i = D.value p.i p.b + row q := by
  have e := mark_row q pk
  exact (cancel_right e).symm.trans (add_comm _ _)

theorem partner_diagonal (q : D.SinglePair j) {p : D.SinglePair q.k} (pk : p.k = q.i)
    {m : ℕ} (h : D.Top m (row q)) (lt : m < D.ht p.i) :
    D.Top (D.ht p.i) (D.mark q.i) := by
  rw [partner_sum q pk]
  exact top_add_below (D.top p.i p.b) (below_of_top_lt h lt)

variable [Fintype J]
omit [Fintype J] in
theorem selected_partner (Z : D.Family) {k i : J} {b : Bool}
    (top : D.Top (D.ht i) (D.mark k)) (rep : D.Represented (D.mark k))
    (off : D.Nonslot (D.mark k + D.value i b)) :
    ∃ p : D.SinglePair k, Z k = .single p ∧ p.k = i ∧ p.c = !b := by
  cases Z k with
  | empty n => exact (n rep).elim
  | single p =>
    have e := p.pair.trans (add_comm _ _)
    have he := D.inj (D.unique_top (D.repr_top p.c p.b p.earlier e) top)
    exact ⟨p,rfl,he,other_bit off e he⟩
  | double p =>
    obtain ⟨v,_,_⟩ := single_partner top rep off
    exact (v.single p.double).elim

omit [Fintype J] in
theorem late_partner (Z : D.Family) (q : D.SinglePair j) {p : D.SinglePair q.k}
    (pk : p.k = q.i) (top : D.Top (D.ht p.i) (D.mark q.i))
    (rep : D.Represented (D.mark q.i)) :
    ∃ h : D.SinglePair q.i, Z q.i = .single h ∧ h.k = p.i ∧ h.c = !p.b := by
  apply selected_partner Z top rep
  rw [←mark_row q pk]
  exact row_off q

omit [Fintype J] in
theorem late_partner_mask (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    {p : D.SinglePair q.k} (pk : p.k = q.i) :
    D.E 0 (fun x => miss (row q) x * (miss (D.mark q.i) x * miss (D.mark p.i) x)) = 1/8 := by
  have h := mark_row q pk
  have nz := row_nz q hh
  have hi : row q ≠ D.mark p.i := by
    intro he
    have v := cancel_right h
    rw [he,add_comm,D.mark_partner] at v
    exact hh.sep _ _ _ v.symm
  have off : row q ≠ D.mark q.i + D.mark p.i := by
    intro he
    exact hh.sep _ _ _ (add_left_cancel (he.symm.trans h))
  have ne : q.i ≠ p.i := by rw [←pk];exact D.ht_ne p.earlier
  have low : D.Below D.n (row q) := D.below_add (D.mark_below _) (D.value_below _ _)
  simp_rw [←mul_assoc]
  exact D.disjoint_char reg.complete low (D.mark_below q.i) (D.mark_below p.i)
    nz (hh.nz _) (hh.nz _) (row_ne_mark hh q) hi (fun h => ne (hh.inj h)) off

theorem late_plain_C (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (hw : NeedsReadable w) (hfr : FullRegimeNeed w)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j) (top : D.Top (D.ht q.i) (D.mark q.k))
    (p : D.SinglePair q.k) (pk : p.k = q.i) (hp : Z q.k = .single p)
    (ta : D.Top (D.ht p.i) (D.mark q.i)) (no : ¬D.Represented (D.mark q.i))
    (b C : Bool) : cSide w q b C := by
  have pay : OffersPartner w q p true (fun _ _ => 1) := by
    intro x s h hm _
    have he : ((Profile.single q).item x s).key = 55 := h
    obtain ⟨a,c⟩ := (key55_iff q x s).mp he
    obtain ⟨on,v,n⟩ := symbol_five.mp a
    have z := partner_slot q p pk x 0 on v (symbol_five.mp c).1
    have full := src_lower_one reg hh Z w hw hfr q p.b ta (no_code no) on n
      (by rw [map_add,on,z,zero_add]) hm
    change 1 ≤ panelExcess (Profile.single q) 55 _ _ x s
    unfold panelExcess Profile.event
    rw [ind_oneP he,one_mul]
    exact le_min le_rfl (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 full)
  have e := partner_base_C reg hh Z w q hpc top p pk hp _ (Readable.const 1)
    (fun _ _ => rfl) pay b C
  simp only [PartnerAmount,↓reduceIte,mul_one] at e
  rw [D.mean_ignore,late_partner_mask reg hh q pk] at e
  unfold cSide Totals.takeC
  linarith only [e,(w.numbers j).alpha.2]

omit [Fintype J] in
theorem pair_atom (reg : D.Regular) (hh : D.Distinct) {u v : J}
    (ne : u ≠ v) (a d : Bool) (i : F) :
    D.E 0 (fun x => ind (x (D.value u a) = i ∧ x (D.mark u) = 0 ∧
      x (D.value v d) = i ∧ x (D.mark v) = 0)) = 1/16 := by
  let w : Fin 4 → F := ![i,0,i,0]
  let g := fun t : Fin 4 → F => ind (t = w)
  have e := uniform_precise reg (D.pair_fresh hh ne a d) g
  have eq (x : Mask A) : g (observe (D.pairRows u v a d) x) =
      ind (x (D.value u a) = i ∧ x (D.mark u) = 0 ∧ x (D.value v d) = i ∧ x (D.mark v) = 0) := by
    apply ind_iff
    constructor
    · intro h
      exact ⟨congrFun h 0,congrFun h 1,congrFun h 2,congrFun h 3⟩
    rintro ⟨a₀,a₁,a₂,a₃⟩
    funext l
    fin_cases l
    · exact a₀
    · exact a₁
    · exact a₂
    exact a₃
  rw [funext eq] at e
  rw [e]
  have count : (∑ t, g t) = 1 := by
    rw [Fintype.sum_eq_single w]
    · exact ind_oneP rfl
    intro t ht
    exact ind_zeroP ht
  rw [count]
  simp [F,ZMod.card]

end Reservations.Selection.System.Transfer
