import Reservations.PaperCharges
import Reservations.PaperSeparatedLate

/-!
# Mixed-price design dispatch for represented high marks in §13

An enlarged design handles a special test. A double with a postponed
test always follows one of its two representations.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2100000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem mixed_single (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (p : D.SinglePair q.k) (hS : D.SingleShapesP T p q.c)
    {r : ℝ} (away : D.AwayLate q T) (rate : D.MixedRate q r) :
    ∃ W, D.NetPrice T q W r := by
  have rep := p.pair.trans (add_comm _ _)
  have top := D.repr_top p.c p.b p.earlier rep
  have mk : D.ht p.k < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨hw,hex,slots⟩ := hS
  have adj := P.hadj q.k p.k p.i p.c p.b p.earlier rep p.single q.c
  have cas : ∀ c ∈ T.opp q.k q.c,
      (∃ t e, D.ht p.k < D.ht t ∧ D.ht t < D.ht q.k ∧ c = D.value t e) ∨
      (D.mark q.k + c = D.value p.k p.c ∨ D.mark q.k + c = D.value p.i p.b) ∨
      c = D.value p.k (!p.c) ∨
      (∃ t e, D.ht t < D.ht p.k ∧ c = D.value t e) := by
    intro c hc
    obtain ⟨t,e,htj,rfl⟩ := slots c hc
    rcases lt_trichotomy (D.ht p.k) (D.ht t) with hlt|heq|hgt
    · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
    · obtain rfl := D.inj heq
      by_cases he : e = p.c
      · subst he
        exact Or.inr (Or.inl (Or.inr (sum_cancelP rep)))
      · rw [bool_neP he]
        exact Or.inr (Or.inr (Or.inl rfl))
    exact Or.inr (Or.inr (Or.inr ⟨t,e,hgt,rfl⟩))
  by_cases special : ∃ t e, D.value t e = D.mark p.k + D.mark p.i ∧ D.value t e ∈ T.opp q.k q.c
  · obtain ⟨t,e,eq,mem⟩ := special
    have high := D.side_specialP hh g.complete T P.toDescentM P.hopp q.k q.c p.earlier
      rep p.single adj eq mem (fun c hc _ => cas c hc)
    let W := fun x s => D.SpecW x s p.k p.i p.c p.b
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
    exact ⟨W,price.net_price (by rcases rate with a|⟨a,_⟩ <;> linarith only [a])⟩
  refine ⟨_,D.mixed_net hh g T q p.earlier mk rep
    (D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier rep hw hex _ (fun _ _ h => h))
    slots ?_ (D.single_indiv_cond hh g.complete T (D.claim3EstOpen_descP hh g.complete P)
      P.toDescentM P.hopp q.k q.c p.earlier rep p.single adj (D.mark_below q.i) cas) away rate⟩
  apply D.single_indiv hh g.complete T P.hR P.toDescentM P.hopp q.k q.c p.earlier rep p.single adj
  intro c hc
  rcases cas c hc with h|h|h|⟨t,e,htm,rfl⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  refine Or.inr (Or.inr (Or.inr ⟨t,e,htm,rfl,fun hZ => special ⟨t,e,?_,hc⟩⟩))
  rw [← D.partner p.i p.b,← hZ]
  calc D.value t e
      = D.value t e + (D.mark p.k + D.mark p.k) + (D.value p.i p.b + D.value p.i p.b) := by
        rw [double_zero,double_zero,add_zero,add_zero]
    _ = D.mark p.k + (D.value p.i p.b + (D.mark p.k + D.value p.i p.b + D.value t e)) := by abel

theorem mixed_double (hh : D.Distinct) (g : D.Regular) [Fintype Ω]
    (T : Ω → PaperTests J A) (w : Ω → ℝ) (P : ∀ ω, D.DescentA (T ω))
    {j : J} (q : D.SinglePair j) (p : D.Doubled q.k)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (table : D.DoubleTableP p w T q.c)
    (postponed : ∃ ω, D.hgG (T ω) q.k q.i q.c ≠ 0) (ω : Ω)
    {r : ℝ} (away : D.AwayLate q (T ω)) (rate : D.MixedRate q r) :
    ∃ W, D.NetPrice (T ω) q W r := by
  have top := D.repr_top p.d p.b p.lt p.left
  have mk : D.ht p.i < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := table
  rcases hcase with hrep|⟨two,-⟩
  · rcases hrep ω with ⟨hf,hw⟩|⟨hf,hw⟩
    · have cas := D.rep_casesP hh p.lt p.lt' p.ne p.left p.right hslots hf
      rw [← hO ω] at cas hslots
      exact ⟨_,D.mixed_net hh g (T ω) q p.lt mk p.left
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right (hexcl ω) hw) hslots
        (D.double_indiv hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right cas)
        (D.double_indiv_cond hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right cas (D.mark_below q.i)) away rate⟩
    · have other : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not]
        exact p.left
      have cas := D.rep_casesP hh p.lt' p.lt p.ne.symm p.right other hslots hf
      rw [← hO ω] at cas hslots
      exact ⟨_,D.mixed_net hh g (T ω) q p.lt' mk p.right
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other (hexcl ω) hw) hslots
        (D.double_indiv hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other cas)
        (D.double_indiv_cond hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other cas (D.mark_below q.i)) away rate⟩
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
