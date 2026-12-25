import CloudCoverFairReach
import Reservations.TransferCells
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A live event at any mask is witnessed within the fair pivot law.
This lets the flow-support argument ignore edges of zero live mass. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 9100

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {Z : D.Family} {j k i : J} {b : Bool} {x y : Mask A} {s : J → Bool}

theorem read_same (h : ∀ a, D.Below D.n a → x a = y a) (p : D.Profile j) (s : J → Bool) :
    p.read x s = p.read y s := by
  cases p <;> simp only [Profile.read,singlePanel,doublePanel,System.symbol,
    fun i => h _ (D.mark_below i),fun i b => h _ (D.value_below i b)]

theorem first_same (h : ∀ a, D.Below D.n a → x a = y a)
    (Z : D.Family) (p : D.Profile j) (s : J → Bool) (a : Fin 3) :
    p.first Z x s a = p.first Z y s a := by
  cases p with
  | empty _ | single _ => rfl
  | double q =>
    simp only [Profile.first,Doubled.initialSymbol]
    cases Z q.i <;> simp only [Doubled.symbol,fun i => h _ (D.mark_below i)]

theorem next_same (h : ∀ a, D.Below D.n a → x a = y a)
    (Z : D.Family) (p : D.Profile j) (s : J → Bool) (a : Fin 3) :
    p.next Z x s a = p.next Z y s a := by
  cases p with
  | empty _ | single _ => rfl
  | double q => exact first_same h Z (Z q.i) s a

theorem live_same [Fintype J] (h : ∀ a, D.Below D.n a → x a = y a)
    (Z : D.Family) (j k i : J) (b : Bool) (s : J → Bool) :
    live Z j k i b x s = live Z j k i b y s := by
  have credit (l : J) (c : Bool) : slotCredit Z l c x s = slotCredit Z l c y s := by
    simp only [slotCredit,rawPayment,booked,Profile.rebateCap,Profile.jointC,Profile.event,
      Profile.ledger,Profile.item,Profile.addr,first_same h,next_same h,read_same h,
      fun i => h _ (D.mark_below i)]
  have prot (l : J) : (Z l).protectedAt x s = (Z l).protectedAt y s := by
    simp only [Profile.protectedAt,Profile.item,read_same h]
  have mark (l) := h _ (D.mark_below l)
  have value (l a) := h _ (D.value_below l a)
  have up (l : J) : upfront Z l x s = upfront Z l y s := by
    simp only [upfront,full,TripleEvent,map_add,mark,value]
  have f (l : J) (a : Bool) : funded Z l a x s = funded Z l a y s := by
    simp only [funded,credit,up]
  have a (l : J) : Allocation.main Z l x s = Allocation.main Z l y s := by
    simp only [Allocation.main,up,SingleEvent,outstanding,PositiveC,f,mark,value]
  have st (l : J) : Transfer.settled Z l x s = Transfer.settled Z l y s := by
    simp only [Transfer.settled,primary,strict,locked,reserve,PairEventAt,PositiveC,prot,up,a,mark,value]
  simp only [live,PairEventAt,PositiveC,st,mark,value]

theorem uniform_nn {K : Type} [Fintype K] {f : (K → Bool) → ℝ} (h : ∀ b, 0 ≤ f b) :
    0 ≤ uniform f := div_nonneg (sum_nonneg (fun i _ => h i)) samples_pos.le

theorem uniform_positive {K : Type} [Fintype K] {f : (K → Bool) → ℝ}
    (h : ∀ b, 0 ≤ f b) (w : K → Bool) (p : 0 < f w) : 0 < uniform f :=
  div_pos (sum_pos' (fun i _ => h i) ⟨w,mem_univ _,p⟩) samples_pos

theorem mass_pos [Fintype J] (reg : D.Regular) (act : live Z j k i b x s) :
    0 < Transfer.mass Z j k i b := by
  obtain ⟨w,hw⟩ := pivot_covers reg x D.n le_rfl
  let e := Fintype.equivFin J
  rw [Transfer.mass,mean_full D e]
  refine mul_pos (by norm_num) ?_
  simp only [both,decode_pack]
  refine uniform_positive (fun _ => uniform_nn (fun _ => ind_nonneg _)) w
    (uniform_positive (fun _ => ind_nonneg _) s ?_)
  rw [live_same hw]
  exact zero_lt_one.trans_le (one_le_ind act)

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.mass_pos
