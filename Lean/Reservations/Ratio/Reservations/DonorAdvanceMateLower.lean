import Reservations.DonorAdvanceCompanion

/-! # §13. Protect the paired D debit when the opposite incidence is lower -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
open Finset Parity Classical LocalBits DonorTickets DonorGeometry SharedBits PartnerCharge
open LowerPanel LowerPanel.Joint
open Adaptive.Model (AtLower downPanel down_mem)
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {P : ResidualPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (a : Adj Z j k) (e : Edge p q i b) (o : Ordinary p q i)
    (one : ¬twice D (row q)) (rq : D.Represented (row q)) (lo : lowPair p) (hi : high q)
    (tw : twice D (row p)) (same : p.i = P.t) (bit : p.b = !P.e)
    (pos : AtLower P.swap q i b)

include same bit in
theorem main_link : D.mark p.k + D.mark p.i = D.value P.k P.d := by
  have eq : D.mark p.k + D.value p.i p.b + D.value P.t P.e = D.value P.k P.d :=
    cancel_right P.left
  rw [same,bit,add_assoc,add_comm (D.value P.t _),D.partner] at eq
  rw [same,eq]

include reg hh hp a lo same bit
theorem reserve_call (u : reserve Z j x s) : call Z P (D.value P.k P.d) x s := by
  obtain ⟨m,v,z⟩ := u
  obtain ⟨p',w,d,hp',_,hit,eq,_⟩ := z.resolve_left (PartnerCharge.disjoint reg hh v hp lo)
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  obtain ⟨rfl,rfl⟩ := value_inj hh (eq.trans (main_link same bit))
  have ev := hit.2.1
  refine ⟨into_primary reg hh hp lo same bit a ev.1 (.inr ⟨m,v,z⟩),ev.1,
    fun h => hit.2.2.1 (.inl h),fun h => hit.2.2.1 (.inr (.inr ⟨a.facts.1.1,h⟩)),
    ev.2.2.2.1,.inl ⟨ev.2.2.2.2.1,?_⟩⟩
  rw [ev.2.2.2.2.2]

include hq e o one rq hi pos
theorem lower_bill :
    primaryCount Z j + ticks D (reserve Z j) +
      ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤ 1728 + 768 := by
  have lt := DoubleSheet.low_side reg hh P lo.1
  have ne : D.value P.k P.d ≠ singletonRow D j k := by
    rw [e.label,←pos.lower,←pos.flag]
    intro y
    exact P.zk.ne (congrArg D.ht (value_inj hh y).1.symm)
  obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
  have both := (common_claim reg hh hp off ne (low_rep reg hh lo)
    (P:=P) (fun _ _ t h => into_primary reg hh hp lo same bit a t (.inl h))).trans
    (paired_capacity P reg hh lt same bit)
  have r : ticks D (reserve Z j) ≤ ticks D (call Z P (D.value P.k P.d)) :=
    ticks_mono fun _ _ => reserve_call reg hh hp a lo same bit
  have v : ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤
      ticks D (call Z P (singletonRow D j k)) + 768 := by
    apply le_trans _ (add_le_add (le_refl _) (opposite_capacity P reg hh lt same bit))
    unfold ticks
    rw [←mul_add,←mul_add,←D.mean_add,←D.mean_add]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply D.mean_mono
    intro x s
    by_cases ev : remainder Z (HighRebate.omitted Z) j k i b x s
    swap
    · rw [ind_zeroP ev]
      exact add_nonneg (ind_nonneg _) (add_nonneg (ind_nonneg _) (ind_nonneg _))
    rw [ind_oneP ev]
    rcases down_mem reg hh a hp hq e o one rq hi pos ev with z|z
    · rw [ind_oneP (turn_call P z)]
      exact le_add_of_nonneg_right (add_nonneg (ind_nonneg _) (ind_nonneg _))
    apply le_add_of_nonneg_of_le (ind_nonneg _)
    rcases binary (x (D.value P.swap.k P.swap.d)) with y|y <;> rw [y] at z <;> rw [ind_oneP z]
    · exact le_add_of_nonneg_right (ind_nonneg _)
    exact le_add_of_nonneg_left (ind_nonneg _)
  linarith only [both,r,v]

include tw
theorem lower_debit (raw : J → ℕ) : adjusted Z (cost Z raw) j k ≤ 768 := by
  have off : ¬Boost p := fun v => v.2.2 lo.2
  have bad : ¬RSingle.Eligible p := fun g => g.2.1 tw
  have cap : Isolated.revise Z (count Z raw) j = 1728 := by
    rw [count_off (Adaptive.unchanged hp off),RSingle.off hp bad,PortLaw.unchanged hp off,
      change_eq reg hh hp lo,boundAt,ite_eq_left tw]
  have dst : target Z j k := by
    refine ⟨p,hp,lo,tw,P.k,!P.d,by rw [Bool.not_not]; exact main_link same bit,.inr ?_⟩
    rw [e.label,←pos.lower,←pos.flag,add_comm]
    exact P.right
  have lower : 1728 - primaryCount Z j - ticks D (reserve Z j) ≤ cost Z raw j k := by
    rw [cost,ite_eq_left dst]
    refine le_trans ?_ (le_max_right ..)
    rw [surplus,ite_eq_left a.actual_path,local_single _ p hp,cap,firstCount,ite_eq_left tw.repr]
    push_cast
    exact sub_le_sub (le_max_right ..) (le_refl _)
  have nil : ticket D (HighRebate.omitted Z) j k = 0 := by
    have none (x : Mask A) (s : J → Bool) : ¬HighRebate.omitted Z j k x s := by
      intro u
      obtain ⟨p',hp',v⟩ := HighRebate.eligible u
      obtain rfl := Profile.single.inj (hp.symm.trans hp')
      exact bad v
    simp [ticket,ticks,ind,none,D.mean_const]
  have d := adjusted_upper hh a e.slot (HighRebate.omitted Z)
  have other := (ordinary_ticket Z raw k j).trans (more ..)
  have bill := lower_bill reg hh hp hq a e o one rq lo hi same bit pos
  unfold adjusted at d ⊢
  rw [nil] at d
  linarith only [lower,d,other,bill]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay.lower_debit
