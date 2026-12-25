import Reservations.DonorNextHighFlip

/-! # §13. Joint coverage on the double complete-pair owner -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighSpread.SpreadTwo
open HighDouble HighExact
open LocalBits UpperPanel SharedBits PartnerCharge HighExact
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : ResidualPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p)

def cell (z : PanelState) (v : F) (s : Coins) : ℕ :=
  if z none = z (some 0) ∧ z (some 0) = z (some 2) ∧ s 0 = true ∧ s 1 = true ∧
      priorCover (z none) (z (some 0)) (z (some 1)) (z (some 2)) (z (some 3))
        (s 2) (s 3) (s 4) = true then (if v = 0 then 1 else 2) else 0

def amount (a h k : F) := 4 * ∑ z : PanelState, ∑ s : Coins, cell z (form a h k z) s

set_option maxHeartbeats 19000000 in
theorem worst : ∀ a h k : F, amount a h k ≤ 184 := by decide +kernel

theorem special : amount 1 1 1 = 152 := by decide +kernel

def lifted := 2 * ∑ z : Option (Option (Fin 4)) → F, ∑ s : Coins, cell (z ∘ some) (z none) s

set_option maxHeartbeats 11000000 in
theorem lifted_ok : lifted ≤ 184 := by decide +kernel

include reg hh adj hp hq eq e
theorem detectedOne (hit : covered Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    x (D.value B.k B.d) = x (D.value B.t B.e) ∧ x (D.value B.t B.e) = x (D.value B.z B.f) ∧
    cell (observe B.rows x) (x (D.mark p.i)) (QDouble.orientation B i b s) = (if x (D.mark p.i) = 0 then 1 else 2) := by
  have E := edge reg hh adj p q e
  have opp := E.flip.p_ne hh eq
  have m := E.flip.owner hh eq
  rw [eq] at m
  have event := hit.1
  have cov := hit.2.2
  have z : x (row p) = 0 := by rw [m];exact event.2.1.2.2.2.1
  have same : x (D.value B.k B.d) = x (D.value B.t B.e) := by
    have zz := z
    rw [B.left,map_add] at zz
    exact add_right_cancel (zz.trans (double_zero _).symm)
  have t : x (D.value p.i p.b) = 0 := by
    rw [row,map_add,hit.2.1,zero_add] at z
    exact z
  have pos := CompleteIncidence.positive reg hh adj hq eq opp p event hit.2.1
  have top := event.2.1.1
  rw [p.pair,map_add,t,zero_add] at top
  have cv := QDouble.prior_of_physical hh B m.symm z cov
  have cd := cv
  simp only [prior,priorCover,Bool.and_eq_true,decide_eq_true_eq] at cd
  have same' := add_right_cancel (cd.1.1.1.trans (double_zero _).symm)
  refine ⟨top,event.2.1.2.2.2.2.1,t,same,same',?_⟩
  unfold cell
  apply ite_eq_left
  exact ⟨same,same',decide_eq_true pos.2.2,decide_eq_true event.2.1.2.2.2.2.2,cv⟩

include hi
theorem detected (hit : either Z p k i b x s) :
    x (D.value p.k p.c) = 0 ∧ x (D.value i b) = 0 ∧ x (D.value p.i p.b) = 0 ∧
    x (D.value B.k B.d) = x (D.value B.t B.e) ∧ x (D.value B.t B.e) = x (D.value B.z B.f) ∧
    cell (observe B.rows x) (x (D.mark p.i)) (QDouble.orientation B i b s) = (if x (D.mark p.i) = 0 then 1 else 2) := by
  rcases hit with y|y
  · exact detectedOne reg hh B adj hp hq eq e y
  have a := detectedOne reg hh B adj hp hq eq e y
  have pi := ((edge reg hh adj p q e).flip.p_exclusive hh eq).symm
  have pk := D.ht_ne p.earlier
  have pu := D.ht_ne (UpperPanel.panel_below B reg hh hi)
  have pt := D.ht_ne (B.tk.trans (UpperPanel.panel_below B reg hh hi))
  have pz := D.ht_ne (B.zk.trans (UpperPanel.panel_below B reg hh hi))
  have swap : QDouble.orientation B i b (flip p.i s) = QDouble.orientation B i b s := by
    funext u
    fin_cases u <;> simp [QDouble.orientation,QDouble.ids,flip,pi,pk,pu.symm,pt.symm,pz.symm] <;> rfl
  rw [swap] at a
  exact a
theorem bound [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh (pivots p i b r))
    (z : (R → F) → PanelState) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe B.rows x)
    (hd : ∀ x : Mask A, x (D.value i b) = 0 →
      x (D.value B.k B.d) = x (D.value B.t B.e) → x (D.value B.t B.e) = x (D.value B.z B.f) →
      d (observe r x) = x (D.mark p.i))
    (a : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+8) = a) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ ((a * ∑ w, ∑ s, cell (z w) (d w) s : ℕ) : ℝ) := by
  obtain ⟨mid,upper⟩ := QDouble.order B reg hh adj eq e
  let v : (R → F) → F := fun _ => 0
  let g := fun w s => (cell (z w) (d w) s : ℝ)
  have h := D.oriented_table reg.complete fr (QDouble.ids B i) (QDouble.injective B hh mid upper)
    (QDouble.signs B b) (UpperPanel.extend (fun _ => 0) (QDouble.liftCell v g))
  rw [←QDouble.law v (fun w s => cell (z w) (d w) s) a n]
  erw [←h,ticks,ticks,←mul_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  change ind (either Z p k i b x s) + ind (nonzero Z p k i b x s) ≤
    if x (D.value p.k p.c) = 0 then if x (D.value p.i p.b) = 0 then
      if x (D.value i b) = 0 then g (observe r x) (QDouble.orientation B i b s)
      else 0 else 0 else 0
  by_cases ev : either Z p k i b x s
  · obtain ⟨u,o,c,m,f,test⟩ := detected reg hh B adj hp hq eq e hi ev
    rw [ind_oneP ev,ite_eq_left u,ite_eq_left c,ite_eq_left o]
    unfold g
    rw [he,hd x o m f,test]
    by_cases z : x (D.mark p.i) = 0 <;> norm_num [ind,nonzero,ev,z]
  rw [ind_zeroP ev,ind_zeroP (show ¬nonzero Z p k i b x s from fun h => ev h.1),zero_add]
  have nn : 0 ≤ g (observe r x) (QDouble.orientation B i b s) := Nat.cast_nonneg _
  split_ifs <;> first | exact nn | exact le_rfl

theorem lifted_count (fr : D.Fresh (pivots p i b (adjoin (D.mark p.i) B.rows))) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ 184 := by
  have h : (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (lifted:ℝ) :=
    bound reg hh B adj hp hq eq e hi fr
      (fun w => w ∘ some) (fun w => w none) (fun _ => rfl) (fun _ _ _ _ => rfl) 2 (by norm_num)
  exact h.trans (by exact_mod_cast lifted_ok)


theorem linear_count (w : PanelState) (test : ∀ x : Mask A, x (D.value i b) = 0 →
    x (combination B.rows w) = x (D.mark p.i)) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ 184 := by
  have h : (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤
      (amount (w none + w (some 0) + w (some 2)) (w (some 1)) (w (some 3)) : ℝ) :=
    bound reg hh B adj hp hq eq e hi (independent reg hh B adj eq e hi)
      id (form (w none + w (some 0) + w (some 2)) (w (some 1)) (w (some 3))) (fun _ => rfl)
      (fun x z m f => (projected B w x m f).trans (test x z)) 4 (by norm_num)
  exact h.trans (by exact_mod_cast worst _ _ _)

include B in
theorem general : (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ 184 := by
  rcases span_or_fresh (B.fresh hh) (D.mark_below p.i) with ⟨w,h⟩|fr
  · exact linear_count reg hh B adj hp hq eq e hi w (fun x _ => congrArg x h.symm)
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact lifted_count reg hh B adj hp hq eq e hi (independent_alt reg hh B adj eq e hi fr lt)
  have mid := (QDouble.order B reg hh adj eq e).1
  have base := D.adjoin_fresh (B.fresh hh) (D.top i b) (D.bound _) (below_summands B mid)
  rcases span_or_fresh base (D.mark_below p.i) with ⟨w,rel⟩|indep
  · exact linear_count reg hh B adj hp hq eq e hi (w ∘ some) (by
      intro x z
      change D.mark p.i = ∑ a, w a • adjoin (D.value i b) B.rows a at rel
      rw [Fintype.sum_option] at rel
      change D.mark p.i = w none • D.value i b + combination B.rows (w ∘ some) at rel
      rw [rel,map_add,map_smul,z,smul_zero,zero_add])
  exact lifted_count reg hh B adj hp hq eq e hi (independent_swap reg hh B adj eq e hi indep lt)

theorem exceptional_count (t : RecordForm) (four : t.four) (rel : D.mark p.i = B.form t) :
    (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ 152 := by
  have h : (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (amount 1 1 1 : ℝ) :=
    bound reg hh B adj hp hq eq e hi (independent reg hh B adj eq e hi)
      id (form 1 1 1) (fun _ => rfl)
      (fun x _ a c => (exceptional B t four x a c).trans (congrArg x rel.symm)) 4 (by norm_num)
  exact h.trans (by exact_mod_cast special.le)

theorem price {n : ℕ} (tw : twice D (row p)) (pick : Pick Z p n) :
    912 + (ticks D (either Z p k i b) + ticks D (nonzero Z p k i b)) ≤ (if n = 2016 then (1064:ℕ) else 1096 : ℕ) := by
  by_cases ex : n = 2016
  · obtain ⟨B,t,four,rel⟩ := (pick.high tw hi).exceptional.1 ex
    have h := exceptional_count reg hh B adj hp hq eq e hi t four rel
    norm_num [ex]
    linarith only [h]
  obtain ⟨B⟩ := tw.pair
  have h := general reg hh B adj hp hq eq e hi
  norm_num [ex]
  linarith only [h]


end HighSpread.SpreadTwo
end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighSpread.SpreadTwo.price
