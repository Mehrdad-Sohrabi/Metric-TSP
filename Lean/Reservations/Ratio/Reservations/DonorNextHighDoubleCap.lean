import Reservations.DonorNextHighDoubleTrace

/-! # §13. Conditional bounds for high double Q and the four exceptional masks -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw
open Finset Parity Classical DonorTickets DonorGeometry
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k l i : J} {b : Bool} {raw : J → ℕ}
    {p : D.SinglePair j} {q : D.SinglePair k}
    (reg : D.Regular) (hh : D.Distinct)


namespace HighDouble
open LocalBits UpperPanel SharedBits PartnerCharge HighExact
variable {R : Type} {x : Mask A} {s : J → Bool}
    (B : ResidualPair D (row p))
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (eq : q.i = i) (e : D.mark j = D.mark k + D.value i b)
    (hi : high p)

theorem projected (w : PanelState) (x : Mask A)
    (a : x (D.value B.k B.d) = x (D.value B.t B.e))
    (c : x (D.value B.t B.e) = x (D.value B.z B.f)) :
    form (w none + w (some 0) + w (some 2)) (w (some 1)) (w (some 3)) (observe B.rows x) =
      x (combination B.rows w) := by
  change _ = x (∑ i, w i • B.rows i)
  rw [Fintype.sum_option]
  simp [form,observe,ResidualPair.rows,singleRows,adjoin,pairRows,Fin.sum_univ_succ,
    map_smul,smul_eq_mul,a,c]
  ring

theorem exceptional (t : RecordForm) (four : t.four) (x : Mask A)
    (a : x (D.value B.k B.d) = x (D.value B.t B.e))
    (c : x (D.value B.t B.e) = x (D.value B.z B.f)) :
    form 1 1 1 (observe B.rows x) = x (B.form t) := by
  rcases four with rfl|rfl|rfl|rfl <;>
    simp [form,observe,ResidualPair.rows,singleRows,adjoin,pairRows,ResidualPair.form,
      RecordForm.expr,a,c,double_zero]

include reg hh adj hp hq eq e hi

theorem linear_count (w : PanelState) (test : ∀ x : Mask A, x (D.value i b) = 0 →
    x (combination B.rows w) = x (D.mark p.i)) :
    ticks D (segment Z p k i b) ≤ 72 := by
  have h : ticks D (segment Z p k i b) ≤
      (amount (w none + w (some 0) + w (some 2)) (w (some 1)) (w (some 3)) : ℝ) :=
    bound reg hh B adj hp hq eq e (independent reg hh B adj eq e hi)
      id (form (w none + w (some 0) + w (some 2)) (w (some 1)) (w (some 3))) (fun _ => rfl)
      (fun x z m f => (projected B w x m f).trans (test x z)) 4 (by norm_num)
  exact h.trans (by exact_mod_cast worst _ _ _)

include B in
theorem general : ticks D (segment Z p k i b) ≤ 72 := by
  rcases span_or_fresh (B.fresh hh) (D.mark_below p.i) with ⟨w,h⟩|fr
  · exact linear_count reg hh B adj hp hq eq e hi w (fun x _ => congrArg x h.symm)
  have ne : D.ht p.i ≠ D.ht i := fun h => (edge reg hh adj p q e).flip.p_exclusive hh eq (D.inj h)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact lifted_count reg hh B adj hp hq eq e (independent_alt reg hh B adj eq e hi fr lt)
  have mid := (QDouble.order B reg hh adj eq e).1
  have base := D.adjoin_fresh (B.fresh hh) (D.top i b) (D.bound _) (below_summands B mid)
  rcases span_or_fresh base (D.mark_below p.i) with ⟨w,rel⟩|indep
  · exact linear_count reg hh B adj hp hq eq e hi (w ∘ some) (by
      intro x z
      change D.mark p.i = ∑ a, w a • adjoin (D.value i b) B.rows a at rel
      rw [Fintype.sum_option] at rel
      change D.mark p.i = w none • D.value i b + combination B.rows (w ∘ some) at rel
      rw [rel,map_add,map_smul,z,smul_zero,zero_add])
  exact lifted_count reg hh B adj hp hq eq e (independent_swap reg hh B adj eq e hi indep lt)

theorem exceptional_count (t : RecordForm) (four : t.four) (rel : D.mark p.i = B.form t) :
    ticks D (segment Z p k i b) ≤ 40 := by
  have h : ticks D (segment Z p k i b) ≤ (amount 1 1 1 : ℝ) :=
    bound reg hh B adj hp hq eq e (independent reg hh B adj eq e hi)
      id (form 1 1 1) (fun _ => rfl)
      (fun x _ a c => (exceptional B t four x a c).trans (congrArg x rel.symm)) 4 (by norm_num)
  exact h.trans (by exact_mod_cast special.le)

theorem price {n : ℕ} (tw : twice D (row p)) (pick : Pick Z p n) :
    1024 + ticks D (segment Z p k i b) ≤ (if n = 2016 then (1064:ℕ) else 1096 : ℕ) := by
  by_cases ex : n = 2016
  · obtain ⟨B,t,four,rel⟩ := (pick.high tw hi).exceptional.1 ex
    have h := exceptional_count reg hh B adj hp hq eq e hi t four rel
    norm_num [ex]
    linarith only [h]
  obtain ⟨B⟩ := tw.pair
  have h := general reg hh B adj hp hq eq e hi
  norm_num [ex]
  linarith only [h]

end HighDouble

end Reservations.Selection.System.Transfer.FixedShares.PortLaw
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.HighDouble.price
