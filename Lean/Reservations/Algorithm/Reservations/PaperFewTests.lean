import Reservations.PaperHighSplit

/-!
# A postponed test with no other uncovered test in §13

A second test whose translate is a witness has zero residual cost.
The only remaining test costs at most 3/64 on the upper zero equation.
Both orders of a single representation and the two possible tables
of a double are included.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1650000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def OneLater (T : PaperTests J A) {j : J} (q : D.SinglePair j) : Prop :=
  ∃ t e, D.ht q.i ≤ D.ht t ∧ D.ht t < D.ht q.k ∧ D.value t e ∈ T.opp q.k q.c ∧
    ∀ u ∈ T.opp q.k q.c, u ≠ D.value t e → ∃ v b, D.mark q.k + u = D.value v b

theorem single_forced (hh : D.Distinct) {j : J} (q : D.SinglePair j)
    {O : Finset A} (low : ∀ c ∈ O, ∃ t e, D.ht t < D.ht j ∧ c = D.value t e) :
    D.forcedW O j ⊆ {D.value q.k q.c,D.value q.i q.b} := by
  intro y hy
  obtain ⟨⟨s,hs,rfl⟩,v,b,eq⟩ := D.mem_forcedW.mp hy
  obtain ⟨u,e,lt,rfl⟩ := low s hs
  rw [eq,mem_insert,mem_singleton]
  have rep := sum_cancelP' eq
  rcases lt_trichotomy (D.ht u) (D.ht v) with h|h|h
  · obtain ⟨f,c,-⟩ := D.one_unique hh q.single h q.earlier (rep.trans (add_comm _ _))
      (q.pair.trans (add_comm _ _))
    exact Or.inl (by rw [f,c])
  · obtain rfl := D.inj h
    by_cases he : b = e
    · rw [he,double_zero] at rep
      exact (hh.nz j rep).elim
    rw [bool_neP he,D.partner] at rep
    exact False.elim ((D.ht_ne lt) (hh.inj rep))
  · obtain ⟨_,_,f,c⟩ := D.one_unique hh q.single h q.earlier rep (q.pair.trans (add_comm _ _))
    exact Or.inr (by rw [f,c])


theorem one_later_nonzero {j : J} {T : PaperTests J A} {q : D.SinglePair j}
    (h : D.OneLater T q) : D.hgG T q.k q.i q.c ≠ 0 := by
  obtain ⟨t,e,lo,_,mem,_⟩ := h
  apply Nat.ne_of_gt
  exact Finset.card_pos.mpr ⟨D.value t e,mem_filter.mpr ⟨mem,
    fun bad => one_ne_zero ((D.top t e).2.symm.trans (bad _ lo))⟩⟩

variable [Fintype J]

theorem one_later_price (hh : D.Distinct) (g : D.Regular)
    {T : PaperTests J A} {j m a : J} (q : D.SinglePair j)
    {u v : Bool} (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (forced : D.forcedW (T.opp q.k q.c) q.k ⊆ {D.value m u,D.value a v})
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.designPair m a u v x s) + D.testRem T (D.designPair m a u v) q.k q.c x s)
    (few : D.OneLater T q) : D.HighPrice T q (D.designPair m a u v) (23/256) := by
  obtain ⟨t,e,lo,lt,mem,other⟩ := few
  apply D.design_price hh g T q u v am mk excl
  have cost : 128 * D.testCostP T (D.designPair m a u v) q.k q.c ≤ 3 * samples J := by
    unfold testCostP
    rw [sum_eq_single_of_mem _ mem]
    · exact D.opp_highR _ hh g.complete am rep (mk.trans_le lo) lt
    intro z hz diff
    have four := forced (D.mem_forcedW.mpr ⟨⟨z,hz,rfl⟩,other z hz diff⟩)
    rw [mem_insert,mem_singleton] at four
    have zero (x : Mask A) (s : J → Bool) := D.opp_witness_zeroR (D.paperRule T) x s four
    unfold designPair
    simp only [fun x s => ind_zeroP (zero x s),sum_const_zero,mul_zero,D.E_const]
  linarith only [cost]

theorem one_later_single (hh : D.Distinct) (g : D.Regular)
    {T : PaperTests J A} (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i) (p : D.SinglePair q.k)
    (shape : D.SingleShapesP T p q.c) (few : D.OneLater T q) :
    ∃ W, D.HighPrice T q W (23/256) := by
  have rep := p.pair.trans (add_comm _ _)
  have top := D.repr_top p.c p.b p.earlier rep
  have mk := (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  exact ⟨_,D.one_later_price hh g q p.earlier mk rep (D.single_forced hh p shape.2.2)
    (D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier rep shape.1 shape.2.1 _
      (fun _ _ h => h)) few⟩

theorem one_later_double (hh : D.Distinct) (g : D.Regular) [Fintype Ω]
    (T : Ω → PaperTests J A) (w : Ω → ℝ) (P : ∀ ω, D.DescentA (T ω))
    {j : J} (q : D.SinglePair j) (p : D.Doubled q.k)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (table : D.DoubleTableP p w T q.c)
    (ω : Ω) (few : D.OneLater (T ω) q) : ∃ W, D.HighPrice (T ω) q W (23/256) := by
  have top := D.repr_top p.d p.b p.lt p.left
  have mk := (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := table
  rcases hcase with hrep|⟨two,-⟩
  · rcases hrep ω with ⟨hf,hw⟩|⟨hf,hw⟩
    · exact ⟨_,D.one_later_price hh g q p.lt mk p.left (by rw [hO ω]; exact hf)
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right (hexcl ω) hw) few⟩
    · have other : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not]
        exact p.left
      exact ⟨_,D.one_later_price hh g q p.lt' mk p.right (by rw [hO ω]; exact hf)
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other (hexcl ω) hw) few⟩
  have card : O.card ≤ 2 := by rw [← hO ω]; exact (T ω).opp_two _ _
  have h := D.forced_below hh p hslots two card
  apply False.elim
  apply D.one_later_nonzero few
  rw [hgG,hO ω]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  exact h₂ (fun l hl => h a h₁ l (by omega))

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem one_later (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (hr : D.Represented (D.mark q.k))
    (few : ∀ ω, D.OneLater (M.tests ω) q) (b : Bool) :
    35/256 ≤ M.gain j b := by
  have cert (ω) : ∃ W, D.HighPrice (M.tests ω) q W (23/256) := by
    by_cases hd : D.Double q.k
    · obtain ⟨p,tab⟩ := S.doubles q.k q.c hd
      exact D.one_later_double hh g M.tests M.w M.descent q p hl tab ω (few ω)
    obtain ⟨p,hp⟩ := S.singles q.k q.c hd hr
    exact D.one_later_single hh g (M.descent ω) q hl p (hp ω) (few ω)
  linarith only [M.high_avg hh g S q cert b]

end SelectiveScan
end Reservations.Selection.System
