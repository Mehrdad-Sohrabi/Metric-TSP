import Reservations.DonorAdvancePanel
import Reservations.DonorAdvanceRebate

/-! # §13. Include actual mixed-edge events in the two joint panels -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel
  SharedBits PartnerCharge LowerPanel.Joint
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool}
    {p : D.SinglePair j} {q : D.SinglePair k} {r : Witness.Form}
    {B : ResidualPair D (row p)} {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)

structure FirstAt (B : ResidualPair D (row p)) (q : D.SinglePair k) (i : J) (b : Bool) : Prop where
  up : B.k = i
  sign : B.d = b
  lower : B.t = q.i
  flag : B.e = q.b

theorem inactive (act : x (D.mark j) = 0) (unpaid : ¬(Profile.single p).protectedAt x s) :
    strictCover (x (D.value p.i p.b)) (x (D.mark p.k)) (x (D.mark p.i))
      (decide (s p.k = p.c)) (decide (s p.i = p.b)) ≠ true := by
  intro t
  apply unpaid
  have h := act
  rw [p.pair,map_add] at h
  have top := add_left_cancel (h.trans (double_zero _).symm)
  rw [Profile.protectedAt,cover_as_hundred,single_key]
  unfold symbol
  rw [top]
  exact (strictCover_iff _ _ _ _ _).mp t

variable (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (o : Ordinary p q i) (one : ¬twice D (row q))
    (rq : D.Represented (row q)) (atB : FirstAt B q i b)

include e atB in
theorem cell (ev : D.PairEventAt x s j k i b)
    (left : ¬(Profile.single p).protectedAt x s) (right : ¬(Profile.single q).protectedAt x s)
    (off : s q.k ≠ q.c → ¬ Isolated.activeTriple q p.i i p.b b x s)
    (out : ¬ primaryPanel B x s) : edgePanel B x s := by
  have act := ev.1
  rw [p.pair,map_add] at act
  have top : x (D.value p.k p.c) = x (D.value p.i p.b) :=
    add_left_cancel (act.trans (double_zero _).symm)
  have up : x (D.value B.k B.d) = 0 := by
    rw [atB.up,atB.sign]
    exact ev.2.2.2.2.1
  have own : x (D.value q.i q.b) + x (D.value B.z B.f) = 0 := by
    have h := congrArg x B.owner
    rw [atB.up,atB.lower,atB.flag,map_add] at h
    exact h.symm.trans ev.2.2.2.1
  have n := e.left
  rw [row] at n
  have m := congrArg x (cancel_right n.symm).symm
  change x (D.mark p.k) = _ at m
  rw [map_add,map_add,ev.2.2.2.2.1,add_zero,add_comm] at m
  refine ⟨top,up,?_⟩
  unfold LowerPanel.Joint.charge
  apply ite_eq_left
  change gate (x (D.value p.i p.b)) (x (D.mark p.i)) (x (D.value B.t B.e)) (x (D.mark B.t))
    (x (D.value B.z B.f)) (x (D.mark B.z)) (decide (s p.k = p.c)) (decide (s p.i = p.b))
    (decide (s B.k = B.d)) (decide (s B.t = B.e)) (decide (s B.z = B.f)) = true
  rw [atB.up,atB.sign,atB.lower,atB.flag]
  simp only [gate,Bool.and_eq_true]
  refine ⟨⟨⟨⟨⟨decide_eq_true own,decide_eq_true ev.2.2.2.2.2⟩,?_⟩,?_⟩,?_⟩,?_⟩
  · rw [←m]
    exact bool_neg (inactive ev.1 left)
  · rw [←m,e.same,e.opposite,flip_flag,Bool.not_not]
    exact bool_neg (inactive ev.2.1 right)
  · apply bool_neg
    unfold Ne
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not]
    rintro ⟨⟨⟨zero,d⟩,pos⟩,neg⟩
    have upper : s q.k = !q.c := by rw [←e.same,←e.opposite,pos]
    have down : s q.k ≠ q.c := by rw [upper]; cases q.c <;> decide
    apply off down
    refine ⟨by rw [←e.same,m]; exact zero,d,ev.2.2.2.1,?_⟩
    rw [evenSigns,decide_eq_true upper,decide_eq_false neg,decide_eq_true ev.2.2.2.2.2]
    decide
  apply bool_neg
  intro h
  obtain ⟨zero,h⟩ := Bool.and_eq_true_iff.mp h
  apply out
  refine ⟨top,?_,?_⟩
  · change _ = x (D.value p.i p.b) + x (D.value B.t B.e)
    rw [up,atB.lower,atB.flag,of_decide_eq_true zero]
  unfold LowerPanel.hit
  apply ite_eq_left
  change LowerPanel.pass _ _ (x (D.value B.t B.e)) (x (D.mark B.t)) _ _
    (decide (s p.k = p.c)) (decide (s p.i = p.b)) (decide (s B.k = B.d))
    (decide (s B.t = B.e)) (decide (s B.z = B.f)) = true
  rw [atB.up,atB.sign,atB.lower,atB.flag]
  exact h

theorem joint_cover (Q R : SharedBits.Event J A) (B C : ResidualPair D (row p))
    (inclusion : ∀ x s, x (D.mark j) = 0 → Q x s → primaryPanel B x s)
    (other : ∀ x s, R x s → ¬primaryPanel B x s → edgePanel C x s)
    (exclusive : ∀ x s, R x s → ¬Q x s) :
    16384 * D.chargeMean j (fun x s => ind (Q x s)) + ticks D R ≤
      ticks D (primaryPanel B) + ticks D (edgePanel C) := by
  unfold chargeMean ticks
  rw [←mul_assoc,show (16384:ℝ)*2 = 32768 by norm_num,←mul_add,←mul_add,←D.mean_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  have paid := inclusion x s
  have rest := other x s
  have disjoint := exclusive x s
  by_cases u : R x s
  · have nv := disjoint u
    by_cases v : primaryPanel B x s
    · simp only [ind,ite_eq_left u,ite_eq_left v,ite_eq_right nv,mul_zero,zero_add]
      exact le_add_of_nonneg_right (ind_nonneg _)
    simp [ind,u,v,nv,rest u v]
  by_cases w : x (D.mark j) = 0
  · by_cases v : Q x s
    · simp only [miss,ind,ite_eq_right u,ite_eq_left v,ite_eq_left w,ite_eq_left (paid w v),
        one_mul,add_zero]
      exact le_add_of_nonneg_right (ind_nonneg _)
    simpa only [ind,ite_eq_right u,ite_eq_right v,mul_zero,add_zero] using
      add_nonneg (ind_nonneg (primaryPanel B x s)) (ind_nonneg (edgePanel C x s))
  simpa only [miss,ind,ite_eq_right w,ite_eq_right u,zero_mul,add_zero] using
    add_nonneg (ind_nonneg (primaryPanel B x s)) (ind_nonneg (edgePanel C x s))

include reg hh hp hq e o one rq atB
theorem edge_mem (ev : remainder Z (HighRebate.omitted Z) j k i b x s)
    (out : ¬ primaryPanel B x s) : edgePanel B x s := by
  have yes := RSingle.eligible reg hh e.flip o.flip one rq
  refine cell e atB ev.1.2.1 ?_ ?_ ?_ out
  · rw [←hp]
    exact fun h => ev.1.2.2.1 (.inl h)
  · rw [←hq]
    exact fun h => ev.1.2.2.2 (.inl h)
  intro down tri
  exact ev.2.2 (.inl ⟨q,p,i,b,hq,hp,yes,o.flip,ev.1.swap,tri,.inl down⟩)

theorem joint_bill (a : Adj Z j k) (good : Boost p) (rel : LowerPanel.Related B r) :
    primaryCount Z j + ticks D (remainder Z (HighRebate.omitted Z) j k i b) ≤
      (r.cap : ℝ) + 992 := by
  obtain ⟨_,_,off⟩ := single_of_code (Z:=Z) a.facts.1.1
  have lt := DoubleSheet.low_side reg hh B good.1
  apply le_trans _ (joint_mass B reg hh lt good.2.2 rel)
  exact joint_cover (primary Z j) _ B B
    (fun _ _ => primary_mem B reg hh lt good.2.2 hp off good.2.1.repr)
    (fun _ _ => edge_mem reg hh hp hq e o one rq atB)
    (fun _ _ u v => u.1.2.2.1 (.inr (.inr ⟨a.facts.1.1,v⟩)))

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.Adaptive.joint_bill
