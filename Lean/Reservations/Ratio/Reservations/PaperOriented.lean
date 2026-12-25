import Reservations.PaperPartnerTest

/-!
# All orientations of partner translates except the forbidden lower one

Only a partner translate at the lower owner calls on the orientation.
This section has no need for a stronger test-list condition.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 2100000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def Oriented {j : J} (q : D.SinglePair j) (T : PaperTests J A) : Prop :=
  ∀ {m a : J} {u v : Bool}, D.ht a < D.ht m → D.mark q.k = D.value m u + D.value a v →
  ∀ e, D.value q.i e ∈ T.opp q.k q.c →
    (D.mark q.k + D.mark q.i = D.value m (!u) ∨ D.mark q.k + D.mark q.i = D.value a (!v)) →
    (!e) = q.b

variable [Fintype J]

theorem oriented_net (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) {j m a : J} (q : D.SinglePair j)
    {u v : Bool} (am : D.ht a < D.ht m) (mk : D.ht m < D.ht q.i)
    (rep : D.mark q.k = D.value m u + D.value a v)
    (excl : ∀ x s, ind (D.ExclAt (D.paperRule T) x s q.k q.c) ≤
      ind (D.designPair m a u v x s) + D.testRem T (D.designPair m a u v) q.k q.c x s)
    (slots : ∀ c ∈ T.opp q.k q.c, ∃ t e, D.ht t < D.ht q.k ∧ c = D.value t e)
    (ordinary : ∀ c ∈ T.opp q.k q.c, 128 * D.E 0 (fun x => miss (D.mark q.k) x * ∑ s,
      ind (D.rawFail T q.k c x s ∧ ¬D.designPair m a u v x s)) ≤ 3 * samples J)
    (cond : ∀ c ∈ T.opp q.k q.c, 64 * D.E 0 (fun x => (1 - miss (D.mark q.i) x) *
      (miss (D.mark q.k) x * ∑ s,
        ind (D.rawFail T q.k c x s ∧ ¬D.designPair m a u v x s))) ≤ samples J)
    (away : D.Oriented q T) {r : ℝ} (rate : D.MixedRate q r) :
    ∃ V, D.AntiPrice T q V r := by
  have top := D.repr_top u v am rep
  have hm : D.Below (D.ht q.i) (D.mark q.k) := fun l h => top.1 l (by omega)
  refine D.anti_net T q _ ?_ excl ?_ ?_
  · intro x s
    simp only [designPair,flip,(D.ht_ne mk).symm,(D.ht_ne (am.trans mk)).symm,↓reduceIte]
  · intro c hc
    by_cases early : D.Below (D.ht q.i) c
    · exact D.price_mix T q _ hm (D.early_mix T q _ early (ordinary c hc) (cond c hc))
    obtain ⟨t,e,lt,rfl⟩ := slots c hc
    have kt : D.ht q.i ≤ D.ht t := by
      by_contra! b
      exact early (fun l h => (D.top t e).1 l (by omega))
    have mt := mk.trans_le kt
    have low : D.Below (D.ht t) (D.mark q.k) := fun l h => hm l (kt.trans h)
    by_cases ne1 : D.mark q.k + D.mark t = D.value m (!u)
    · exact D.price_block hh g T q mk (am.trans mk) (D.ht_ne am) kt lt low ne1
        (by intro h; subst t; exact away am rep e hc (Or.inl ne1))
    by_cases ne2 : D.mark q.k + D.mark t = D.value a (!v)
    · have eq : D.designPair m a u v = D.designPair a m v u := by
        funext x s
        exact propext or_comm
      rw [eq]
      exact D.price_block hh g T q (am.trans mk) mk (D.ht_ne am).symm kt lt low ne2
        (by intro h; subst t; exact away am rep e hc (Or.inr ne2))
    apply D.price_mix T q _ hm
    apply D.late_mix T q _ early
    by_cases h1 : D.Top (D.ht m) (D.mark q.k + D.mark t)
    · exact D.late_own hh g T mt lt low h1 ne1 _ (fun _ _ h h' => Or.inl ⟨h,h'⟩)
    by_cases h2 : D.Top (D.ht a) (D.mark q.k + D.mark t)
    · exact D.late_own hh g T (am.trans mt) lt low h2 ne2 _ (fun _ _ h h' => Or.inr ⟨h,h'⟩)
    exact D.high_opp_two _ hh g.complete top mt lt e u v (D.ht_ne am)
      (D.ht_ne (am.trans mt)).symm (fun l h e => h2 (e.symm ▸ h))
      (D.ht_ne mt).symm (fun l h e => h1 (e.symm ▸ h))
  have im := D.ht_ne (mk.trans q.earlier)
  have ia := D.ht_ne (am.trans (mk.trans q.earlier))
  have first := D.witness_designR hh g.complete u v (D.ht_ne am) im ia
  have hp := samples_pos (J:=J)
  rcases rate with le|⟨le,nc⟩
  · have h := D.witness_design_homR hh g.complete u v (D.ht_ne am) im ia (D.mark_below q.i)
    unfold designPair
    linarith only [first,h,mul_le_mul_of_nonneg_right le hp.le]
  have h := D.design_improved hh g u v (D.ht_ne am) im ia (D.ht_ne q.earlier)
    (fun e => nc ⟨m,a,u,v,am,rep,Or.inl e⟩) (fun e => nc ⟨m,a,u,v,am,rep,Or.inr e⟩)
  unfold designPair at h ⊢
  linarith only [first,h,mul_le_mul_of_nonneg_right le hp.le]

theorem oriented_single (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (p : D.SinglePair q.k) (hS : D.SingleShapesP T p q.c)
    {r : ℝ} (away : D.Oriented q T) (rate : D.MixedRate q r) :
    ∃ W, D.AntiPrice T q W r := by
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
    exact ⟨W,(price.net_price (by rcases rate with a|⟨a,_⟩ <;> linarith only [a])).anti⟩
  refine D.oriented_net hh g T q p.earlier mk rep
    (D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier rep hw hex _ (fun _ _ h => h))
    slots ?_ (D.single_indiv_cond hh g.complete T (D.claim3EstOpen_descP hh g.complete P)
      P.toDescentM P.hopp q.k q.c p.earlier rep p.single adj (D.mark_below q.i) cas) away rate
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

theorem oriented_double (hh : D.Distinct) (g : D.Regular) [Fintype Ω]
    (T : Ω → PaperTests J A) (w : Ω → ℝ) (P : ∀ ω, D.DescentA (T ω))
    {j : J} (q : D.SinglePair j) (p : D.Doubled q.k)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (table : D.DoubleTableP p w T q.c)
    (postponed : ∃ ω, D.hgG (T ω) q.k q.i q.c ≠ 0) (ω : Ω)
    {r : ℝ} (away : D.Oriented q (T ω)) (rate : D.MixedRate q r) :
    ∃ W, D.AntiPrice (T ω) q W r := by
  have top := D.repr_top p.d p.b p.lt p.left
  have mk : D.ht p.i < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨O,hO,hslots,hexcl,hcase⟩ := table
  rcases hcase with hrep|⟨two,-⟩
  · rcases hrep ω with ⟨hf,hw⟩|⟨hf,hw⟩
    · have cas := D.rep_casesP hh p.lt p.lt' p.ne p.left p.right hslots hf
      rw [← hO ω] at cas hslots
      exact D.oriented_net hh g (T ω) q p.lt mk p.left
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right (hexcl ω) hw) hslots
        (D.double_indiv hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right cas)
        (D.double_indiv_cond hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt p.lt' p.left p.right cas (D.mark_below q.i)) away rate
    · have other : D.mark q.k = D.value p.i (!!p.d) + D.value p.k p.b := by
        rw [Bool.not_not]
        exact p.left
      have cas := D.rep_casesP hh p.lt' p.lt p.ne.symm p.right other hslots hf
      rw [← hO ω] at cas hslots
      exact D.oriented_net hh g (T ω) q p.lt' mk p.right
        (D.excl_double_repP hh (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other (hexcl ω) hw) hslots
        (D.double_indiv hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other cas)
        (D.double_indiv_cond hh g.complete (T ω) (P ω).toDescentM (P ω).hopp q.k q.c
          p.lt' p.lt p.right other cas (D.mark_below q.i)) away rate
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
