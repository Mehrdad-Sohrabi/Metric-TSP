import Reservations.PaperHighNet

/-!
# High-order paired marks, excluding complementary witnesses

The ordinary representation gains one more unit in 256 by the XOR
identity. The enlarged witness set already has this much slack and
is only needed when there are two uncovered tests.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1700000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Complementary {j : J} (q : D.SinglePair j) : Prop :=
  ∃ m a u v, D.ht a < D.ht m ∧ D.mark q.k = D.value m u + D.value a v ∧
    (D.mark m + D.mark a = D.mark q.i ∨ D.mark m + D.mark a = D.mark q.k + D.mark q.i)

def HighSelect {j : J} (q : D.SinglePair j) (T : PaperTests J A) (r : ℝ) : Prop :=
  r ≤ 21/256 ∨ (r ≤ 24/256 ∧ D.OneLater T q)

variable [Fintype J]

theorem NetPrice.weaken {D : System I J A} {T : PaperTests J A} {j : J}
    {q : D.SinglePair j} {V : Mask A → (J → Bool) → Prop} {r s : ℝ}
    (h : D.NetPrice T q V r) (le : s ≤ r) : D.NetPrice T q V s := by
  refine ⟨h.flip,h.excl,?_⟩
  linarith only [h.net,mul_le_mul_of_nonneg_right le (samples_pos (J:=J)).le]

theorem net_standard (hh : D.Distinct) (g : D.Regular)
    {T : PaperTests J A} {j m a : J} (q : D.SinglePair j)
    {u v : Bool} {r : ℝ} (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (forced : D.forcedW (T.opp q.k q.c) q.k ⊆ {D.value m u,D.value a v})
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.designPair m a u v x s) + D.testRem T (D.designPair m a u v) q.k q.c x s)
    (noncomp : ¬ D.Complementary q) (sel : D.HighSelect q T r)
    (bound : 7*samples J/32 + 2*D.testCostP T (D.designPair m a u v) q.k q.c ≤
      (5/8 - 4*(5/64))*samples J) : D.NetPrice T q (D.designPair m a u v) r := by
  have nk := fun h => noncomp ⟨m,a,u,v,am,rep,Or.inl h⟩
  have ns := fun h => noncomp ⟨m,a,u,v,am,rep,Or.inr h⟩
  rcases sel with low|⟨high,few⟩
  · have p := D.design_price hh g T q u v am mk excl bound
    exact (D.improved_price hh g am mk p nk ns).weaken (by linarith)
  have p := D.one_later_price hh g q am mk rep forced excl few
  exact (D.improved_price hh g am mk p nk ns).weaken (by linarith)

theorem net_single (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (p : D.SinglePair q.k) (hS : D.SingleShapesP T p q.c)
    {r : ℝ} (noncomp : ¬ D.Complementary q) (sel : D.HighSelect q T r) :
    ∃ W, D.NetPrice T q W r := by
  have rep := p.pair.trans (add_comm _ _)
  have top := D.repr_top p.c p.b p.earlier rep
  have mk : D.ht p.k < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  have forced := D.single_forced hh p hS.2.2
  have excl := D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier
    rep hS.1 hS.2.1 (D.designPair p.k p.i p.c p.b) (fun _ _ h => h)
  obtain ⟨hw,hex,low|high⟩ := D.side_ofP hh g.complete P p q.c hS
  · refine ⟨_,D.net_standard hh g q p.earlier mk rep forced excl noncomp sel ?_⟩
    unfold designPair
    linarith only [low]
  rcases sel with le|⟨le,few⟩
  · let W := fun x s => D.SpecW x s p.k p.i p.c p.b
    have price : D.HighPrice T q W (22/256) := by
      refine ⟨?_,?_,?_,?_⟩
      · exact fun _ _ => D.specW_flip (D.ht_ne mk).symm (D.ht_ne (p.earlier.trans mk)).symm
      · exact D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier
          rep hw hex W (fun _ _ => D.specW_of)
      · exact D.spec_opposite hh g.complete p.c p.b (D.ht_ne p.earlier)
          (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below)) q.i
      · have eq := D.specW_cost hh g.complete p.c p.b (D.ht_ne p.earlier)
          (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below))
        unfold W
        linarith only [eq,high]
    exact ⟨W,price.net_price (by linarith)⟩
  have nk := fun h => noncomp ⟨_,_,_,_,p.earlier,rep,Or.inl h⟩
  have ns := fun h => noncomp ⟨_,_,_,_,p.earlier,rep,Or.inr h⟩
  have price := D.one_later_price hh g q p.earlier mk rep forced excl few
  exact ⟨_,(D.improved_price hh g p.earlier mk price nk ns).weaken (by linarith)⟩

theorem net_double (hh : D.Distinct) (g : D.Regular) [Fintype Ω]
    (T : Ω → PaperTests J A) (w : Ω → ℝ) (P : ∀ ω, D.DescentA (T ω))
    {j : J} (q : D.SinglePair j) (p : D.Doubled q.k)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (table : D.DoubleTableP p w T q.c)
    (postponed : ∃ ω, D.hgG (T ω) q.k q.i q.c ≠ 0) (ω : Ω)
    {r : ℝ} (noncomp : ¬ D.Complementary q) (sel : D.HighSelect q (T ω) r) :
    ∃ W, D.NetPrice (T ω) q W r := by
  have top := D.repr_top p.d p.b p.lt p.left
  have mk : D.ht p.i < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := table
  rcases hcase with hrep|⟨two,-⟩
  · rcases hrep ω with ⟨hf,hw⟩|⟨hf,hw⟩
    · refine ⟨_,D.net_standard hh g q p.lt mk p.left (by rw [hO ω]; exact hf)
        ?_ noncomp sel ?_⟩
      · exact D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right (hexcl ω) hw
      have h := D.double_test_price hh g.complete (T ω) (P ω).toDescentM (P ω).hopp
        q.k q.c p.lt p.lt' p.left p.right
        (by rw [hO ω]; exact D.rep_casesP hh p.lt p.lt' p.ne p.left p.right hslots hf)
      linarith only [h]
    · have other : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not]
        exact p.left
      refine ⟨_,D.net_standard hh g q p.lt' mk p.right (by rw [hO ω]; exact hf)
        ?_ noncomp sel ?_⟩
      · exact D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other (hexcl ω) hw
      have h := D.double_test_price hh g.complete (T ω) (P ω).toDescentM (P ω).hopp
        q.k q.c p.lt' p.lt p.right other
        (by rw [hO ω]; exact D.rep_casesP hh p.lt' p.lt p.ne.symm p.right other hslots hf)
      linarith only [h]
  obtain ⟨v,hv⟩ := postponed
  have card : O.card ≤ 2 := by rw [← hO v]; exact (T v).opp_two _ _
  have h := D.forced_below hh p hslots two card
  apply False.elim
  apply hv
  rw [hgG,hO v]
  apply card_eq_zero.mpr
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  obtain ⟨h₁,h₂⟩ := mem_filter.mp ha
  exact h₂ (fun l hl => h a h₁ l (by omega))

end Reservations.Selection.System
