import Reservations.DonorAdvanceMateGrid
import Reservations.DonorAdvanceMatePay
import Reservations.DonorAdvanceIncidence

/-! # §13. The paired owner's D payment and opposite upper payment fit together -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel
  SharedBits PartnerCharge LowerPanel.Joint
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k} {P : ResidualPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

def invoice (Z : D.Family) (j : J) : SharedBits.Event J A :=
  fun x s => primary Z j x s ∨ reserve Z j x s

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (a : Adj Z j k) (e : Edge p q i b) (o : Ordinary p q i)
    (one : ¬twice D (row q)) (rq : D.Represented (row q)) (lo : lowPair p)
    (tw : twice D (row p)) (same : p.i = P.t) (bit : p.b = !P.e)
    (atB : FirstAt P.swap q i b)

include same bit atB in
theorem opposite : D.mark p.k + D.mark p.i = D.value i (!b) := by
  have up : P.k = i := atB.up
  have d : (!P.d) = b := atB.sign
  have eq : D.mark p.k + D.value p.i p.b + D.value P.t P.e = D.value P.k P.d :=
    cancel_right P.left
  rw [same,bit,add_assoc,add_comm (D.value P.t _),D.partner] at eq
  rw [←up,←d,Bool.not_not,same,eq]

include reg hh hp lo
theorem invoice_reserve :
    primaryCount Z j + ticks D (reserve Z j) ≤
      16384 * D.chargeMean j (fun x s => ind (invoice Z j x s)) := by
  unfold primaryCount chargeMean ticks
  rw [←mul_assoc,←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases r : reserve Z j x s
  · obtain ⟨m,v,u⟩ := r
    have h := u.resolve_left (PartnerCharge.disjoint reg hh v hp lo)
    obtain ⟨p',i,b,hp',_,ev,_⟩ := h
    have np : ¬primary Z j x s := fun y => ev.2.2.1 (.inr (.inr ⟨v.facts.1.1,y⟩))
    have yes : reserve Z j x s := ⟨m,v,u⟩
    simp [invoice,miss,ind,yes,np,ev.2.1.1]
  simp [invoice,ind,r]

include same bit
theorem into_primary (a : Adj Z j k) (act : x (D.mark j) = 0) (u : invoice Z j x s) :
    primaryPanel P x s := by
  have lt := DoubleSheet.low_side reg hh P lo.1
  have ev : unionAt Z p x s := by
    rcases u with h|⟨m,v,z⟩
    · obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
      exact .inl (preliminary_contains reg hh p hp off (low_rep reg hh lo) h)
    exact .inr (debit_info v hp (z.resolve_left (PartnerCharge.disjoint reg hh v hp lo))).2.2.2
  have xa : x (D.value p.i p.b) = x (row p) := by
    rw [row,map_add,PartnerCharge.active ev,zero_add]
  have xp : x (D.value p.k p.c) = x (row p) := by
    rw [p.pair,map_add] at act
    rw [←xa,←cancel_left act.symm,zero_add]
  refine ⟨xp.trans xa.symm,?_,Doubled.on_union P hh lt same bit hp ev xp xa⟩
  change _ = x (D.value p.i p.b) + x (D.value P.t P.e)
  rw [xa,(congrArg x P.left).trans (map_add _ _ _),add_assoc,double_zero,add_zero]

include hq a e o one rq atB
theorem paired_bill :
    primaryCount Z j + ticks D (reserve Z j) +
      ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤ 1728 + 960 := by
  have link := opposite same bit atB
  have lt := DoubleSheet.low_side reg hh P lo.1
  refine (add_le_add (invoice_reserve reg hh hp lo) (le_refl _)).trans
    (le_trans ?_ (mate_joint P reg hh lt same bit))
  apply joint_cover (invoice Z j) _ P P.swap
  · exact fun _ _ => into_primary reg hh hp lo same bit a
  · intro x s ev out
    have act : x (D.mark P.swap.k) = 0 := by rw [atB.up]; exact ev.1.2.1.2.2.2.1
    apply edge_mem reg hh hp hq e o one rq atB ev
    intro hit
    have rev := swap_primary P.swap act hit
    have back : P.swap.swap = P := by cases P; simp [ResidualPair.swap]
    exact out (back ▸ rev)
  rintro x s ev (h|⟨m,v,z⟩)
  · exact ev.1.2.2.1 (.inr (.inr ⟨a.facts.1.1,h⟩))
  obtain ⟨p',w,d,hp',_,hit,eq,_⟩ := z.resolve_left (PartnerCharge.disjoint reg hh v hp lo)
  obtain rfl := Profile.single.inj (hp.symm.trans hp')
  obtain ⟨u,v⟩ := value_inj hh (eq.trans link)
  have c := hit.2.1.2.2.2.2.2
  rw [u,v,ev.1.2.1.2.2.2.2.2] at c
  cases b <;> contradiction

include tw
theorem paired_debit (raw : J → ℕ) : adjusted Z (cost Z raw) j k ≤ 960 := by
  have off : ¬Boost p := fun v => v.2.2 lo.2
  have bad : ¬RSingle.Eligible p := fun g => g.2.1 tw
  have cap : Isolated.revise Z (count Z raw) j = 1728 := by
    rw [count_off (Adaptive.unchanged hp off),RSingle.off hp bad,PortLaw.unchanged hp off,
      change_eq reg hh hp lo,boundAt,ite_eq_left tw]
  have dst : target Z j k := ⟨p,hp,lo,tw,i,b,opposite same bit atB,.inl e.label⟩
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
  have bill := paired_bill reg hh hp hq a e o one rq lo same bit atB
  unfold adjusted at d ⊢
  rw [nil] at d
  linarith only [lower,d,other,bill]

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.MatePay.paired_debit
