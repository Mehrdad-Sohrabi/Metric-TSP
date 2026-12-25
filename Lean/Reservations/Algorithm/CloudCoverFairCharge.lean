import CloudCoverFairLive
import Reservations.TransferCellLinks
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Reduction of an owner request to a bounded list of equal-top
positive payments. Outside a primary event, strict edges vanish and
the remaining charges are dominated by the state table. -/
noncomputable section
namespace Reservations.Paper.Fair
open Finset Selection Selection.System Parity Selection.System.Transfer
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 9300

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {x y : Mask A} {s t : J → Bool}
    {T : StateTable Z} {u : Allocation Z} {N : ℕ}

def Follows (T : StateTable Z) (u : Allocation Z) : Prop :=
  ∀ j k i b, Transfer.level D k = Transfer.level D j → ∀ x s y t,
    T.share j k i b x s = T.share j k i b y t → u.S.σ j k i b x s = u.S.σ j k i b y t

def Sparse (T : StateTable Z) (N : ℕ) : Prop :=
  ∀ j, ¬Transfer.unmarked D j → ∃ U : Finset (Edge J), U.card ≤ N ∧
    ∀ r x s, 0 < T.payment j r x s → r ∈ U

theorem share_bound (reg : D.Regular) (hh : D.Distinct) (T : StateTable Z)
    (j k i : J) (b : Bool) : Depends D 2056 (T.share j k i b) := by
  have h := (settled_bound reg hh Z j).pair (settled_bound reg hh Z k) Prod.mk
  have g := (Depends.row D (D.slot j false)).pair (Depends.row D (D.slot k false)) Prod.mk
  refine (h.pair g Prod.mk).determines ?_
  intro x s y t he
  simp only [Prod.mk.injEq] at he
  obtain ⟨⟨a,d⟩,c,f⟩ := he
  simp only [StateTable.share,own,System.value,a,d,c,f]
  congr 10 <;> apply Subsingleton.elim

def tiedCharge (u : Allocation Z) (j : J) (r : Edge J) (x : Mask A) (s : J → Bool) :=
  if Transfer.level D r.1 = Transfer.level D j then u.edgeCharge j r x s else 0

theorem tied_bound (reg : D.Regular) (hh : D.Distinct) (f : Follows T u)
    (j : J) (r : Edge J) : Depends D 2154 (tiedCharge u j r) := by
  obtain ⟨k,i,b⟩ := r
  have g := (lock_bound Z j).pair ((upfront_bound Z k).pair
    (reserve_bound reg hh Z k) Prod.mk) Prod.mk
  have t := (strictTest_bound Z j (k,i,b)).pair g Prod.mk
  refine (t.pair (share_bound reg hh T j k i b) Prod.mk).determines ?_
  intro x s y t eq
  simp only [Prod.mk.injEq] at eq
  obtain ⟨⟨a,c,d,e⟩,v⟩ := eq
  by_cases tie : Transfer.level D k = Transfer.level D j
  · have q := f _ _ _ _ tie _ _ _ _ v
    have ha := propext (show strictTest Z j (k,i,b) x s ↔ strictTest Z j (k,i,b) y t from a.to_iff)
    simp only [strictTest] at ha
    simp only [tiedCharge,tie,ite_true,Allocation.edgeCharge,chargeable,
      ← and_assoc,c,d,e,q,ha]
  simp [tiedCharge,tie]

theorem primary_eq (u : Allocation Z) (a : Tickets D)
    (mk : ¬Transfer.unmarked D j) (h : primary Z j x s) : u.due a j x s = 1 := by
  refine (u.due_limits a _ _ _).2.antisymm ?_
  rcases h with ⟨off,p|⟨k,i,b,lt,ev,ok,d⟩⟩
  · exact u.get_main a mk off p
  have ha : chargeable Z j k x s := d.imp (fun z => ⟨lt,z⟩) id
  exact (u.higher ev lt).ge.trans (u.get_edge a ev off ok ha mk)

theorem outside_eq (matchT : T.Matches u) (off : ¬(Z j).protectedAt x s)
    (no : ¬primary Z j x s) (r : Edge J) :
    u.edgeCharge j r x s = tiedCharge u j r x s ∧
    u.edgeCharge j r x s ≤ T.payment j r x s := by
  have ns : ¬strict Z j x s := fun h => no ⟨off,.inr h⟩
  have nf : ¬Transfer.settled Z j x s :=
    fun e => e.elim off (fun z => z.elim (fun a => no ⟨off,.inl (.inl a)⟩) (fun a => no a.2))
  obtain ⟨k,i,b⟩ := r
  by_cases he : Transfer.level D k = Transfer.level D j
  · exact ⟨by simp [tiedCharge,he],T.charge_le u matchT he nf i b⟩
  have zero : u.edgeCharge j (k,i,b) x s = 0 := by
    unfold Allocation.edgeCharge
    split
    next ev =>
      rcases lt_or_gt_of_ne he with lt|gt
      · exact (ns ⟨k,i,b,lt,ev.1,ev.2.1,ev.2.2.imp And.right id⟩).elim
      exact u.later _ _ _ _ ev.1.2.2.1 gt _ _
    exact rfl
  exact ⟨by simp [zero,tiedCharge,he],zero.le.trans (T.payment_nn _ _ _ _)⟩

theorem due_bound (reg : D.Regular) (hh : D.Distinct) (f : Follows T u)
    (matchT : T.Matches u) (small : Sparse T N) (a : Tickets D) (j : J) :
    Depends D (999+N*2154) (u.due a j) := by
  by_cases mk : Transfer.unmarked D j
  · exact ((ticket_bound a j mk).mono (l:=999+N*2154) (by omega)).of_eq
      (fun _ _ => (ite_eq_left mk).symm)
  obtain ⟨U,sz,pos⟩ := small j mk
  obtain ⟨M,top⟩ := top_of_marked reg hh mk
  have h := (protected_bound Z j).pair (primary_bound reg hh top Z) Prod.mk
  have g := Depends.family U sz (f:=tiedCharge u j) (fun r _ => tied_bound reg hh f j r)
  refine (h.pair g Prod.mk).determines ?_
  intro x s y t eq
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj eq
  obtain ⟨cp,cr⟩ := Prod.mk.inj h₁
  by_cases protectedX : (Z j).protectedAt x s
  · have protectedY := cp.mp protectedX
    simp [Allocation.due,mk,protectedX,protectedY]
  have protectedY : ¬(Z j).protectedAt y t := fun h => protectedX (cp.mpr h)
  by_cases prim : primary Z j x s
  · exact (primary_eq u a mk prim).trans (primary_eq u a mk (cr.mp prim)).symm
  have primY : ¬primary Z j y t := fun h => prim (cr.mpr h)
  have hm : ¬Allocation.main Z j x s := fun h => prim ⟨protectedX,.inl h⟩
  have hn : ¬Allocation.main Z j y t := fun h => primY ⟨protectedY,.inl h⟩
  have edgeEq (r : Edge J) : u.edgeCharge j r x s = u.edgeCharge j r y t := by
    have X := outside_eq matchT protectedX prim r
    have Y := outside_eq matchT protectedY primY r
    by_cases hr : r ∈ U
    · exact X.1.trans ((congrFun h₂ (⟨r,hr⟩ : ↥U)).trans Y.1.symm)
    have zero (w : Mask A) (v : J → Bool) : T.payment j r w v ≤ 0 :=
      le_of_not_gt (fun p => hr (pos r w v p))
    exact le_antisymm ((X.2.trans (zero _ _)).trans (u.edge_limits _ _ _ _).1)
      ((Y.2.trans (zero _ _)).trans (u.edge_limits _ _ _ _).1)
  simp only [Allocation.due,mk,protectedX,protectedY,ite_false,hm,hn,Allocation.edgeMax,edgeEq]

end Reservations.Paper.Fair
#print axioms Reservations.Paper.Fair.due_bound
