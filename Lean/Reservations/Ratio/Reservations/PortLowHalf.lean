import Reservations.PortLowCharge
/-! # §13. The unowned paired case with the opposite order of the summands -/
noncomputable section
namespace Reservations.Selection.System.Transfer.PartnerCharge
open Finset Parity LocalBits Classical Isolated UpperPanel FixedShares SharedBits
set_option maxHeartbeats 3800000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i M : J} {d b : Bool} {Z : D.Family} {q : D.SinglePair j}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct) (hz : Z j = .single q)
    (low : D.ht q.i < D.height (D.mark q.k))
    (pair : D.mark q.k + D.mark q.i = D.value M d)

theorem reverse_half (reg : D.Regular) (hh : D.Distinct)
    (lt : D.ht q.i < D.ht M) (eq : row q = D.value q.i (!q.b) + D.value M d)
    {E : Mask A → (J → Bool) → Prop}
    (dom : ∀ x s, E x s → ¬(Profile.single q).protectedAt x s ∧
      activeTriple q q.i M (!q.b) d x s) : counted D j E ≤ 512 := by
  let B : RowPair D (row q) := ⟨M,q.i,d,!q.b,lt,eq.trans (add_comm _ _)⟩
  let turn := fun s : J → Bool => flip q.k (flip M s)
  have mk : M ≠ q.k := fun e => B.below.ne (congrArg D.ht e)
  have km := mk.symm
  have ik : q.i ≠ q.k := fun e => q.earlier.ne (congrArg D.ht e)
  have im : q.i ≠ M := fun e => lt.ne (congrArg D.ht e)
  have back (x s) : activeTriple q q.i M (!q.b) d x (turn s) ↔
      activeTriple q q.i M (!q.b) d x s := by
    simp only [activeTriple,evenSigns,turn,flip,ite_eq_right km,ite_eq_right ik,ite_eq_right im,
      ite_eq_right mk,ite_true,even_flip]
  have bill (x s) (ev : activeTriple q q.i M (!q.b) d x s) : B.bill x s = 1 := by
    obtain ⟨a,b,c,g⟩ := ev
    have h : evenSigns q.k M q.i (!q.c) d (!q.b) s := by
      unfold evenSigns
      rw [add_right_comm]
      exact g
    simp [B,RowPair.bill,tripleCharge,miss,ind,a,b,c,h]
  let f : Draw J A := fun x s => miss (D.mark j) x * ind (E x s)
  have cmp : D.mean (fun x s => f x s + f x (turn s)) ≤
      D.mean (fun x s => miss (D.mark j) x * B.bill x s) := by
    apply D.mean_mono
    intro x s
    by_cases act : x (D.mark j) = 0
    swap
    · simp [miss,f,ind,act]
    by_cases e : E x s
    · obtain ⟨off,ev⟩ := dom x s e
      have side := active_side act off ev
      have no : ¬E x (turn s) := by
        intro h
        obtain ⟨off',ev'⟩ := dom x (turn s) h
        have opp : (turn s) M = d := active_side act off' ev'
        simp [turn,flip,mk,side] at opp
      simp [miss,f,ind,act,e,no,bill x s ev]
    by_cases h : E x (turn s)
    · have active := (back x s).mp (dom x (turn s) h).2
      simp [miss,f,ind,act,e,h,bill x s active]
    simpa [miss,f,ind,act,e,h] using B.bill_nn x s
  have feq : D.mean (fun x s => f x (turn s)) = D.mean f :=
    (D.mean_flip M (fun x s => f x (flip q.k s))).trans (D.mean_flip q.k f)
  rw [D.mean_add,feq] at cmp
  have cost : D.chargeMean j B.bill = 1/16 := B.cost reg hh
  unfold chargeMean at cost
  change 16384 * (2 * D.mean f) ≤ _
  linarith only [cmp,cost]


include reg hh hz low pair in
theorem single_unowned (once : ¬twice D (row q)) (none : ¬∃ y, D.mark y = row q) :
    counted D j (unionAt Z q) ≤ 512 := by
  have lt := low.trans_eq (OnePaired.low_top reg hh low pair).symm
  have e := Third.eq_pair q pair
  let B : RowPair D (row q) := ⟨M,q.i,d,!q.b,lt,e.trans (add_comm _ _)⟩
  apply reverse_half reg hh lt e
  intro x s h
  rw [←hz]
  rcases h with ⟨off,cut|⟨W,ev⟩⟩|t
  · obtain ⟨_,y,h,_⟩ := cut
    exact (none ⟨y,h.symm⟩).elim
  · rw [W.unique_single hh once B] at ev
    obtain ⟨a,b,c,g,_⟩ := ev
    refine ⟨off,a,c,b,?_⟩
    unfold evenSigns
    rw [add_right_comm]
    exact g
  obtain ⟨m,sg⟩ := extra_at hh pair t
  have no : s q.i ≠ !q.b := by rw [t.2.2.2.1];cases q.b <;> decide
  refine ⟨t.1,t.2.1,t.2.2.1,m,?_⟩
  simp only [evenSigns,no,t.2.2.2.2.1,sg,decide_false,decide_true,pop]
  decide

end Reservations.Selection.System.Transfer.PartnerCharge
#print axioms Reservations.Selection.System.Transfer.PartnerCharge.single_unowned
