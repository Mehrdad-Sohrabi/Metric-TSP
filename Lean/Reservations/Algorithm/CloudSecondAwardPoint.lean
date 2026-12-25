import CloudSecondAwardLower
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Pointwise and averaged costs of ordinary and special opposite tests. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9800
set_option linter.unusedSectionVars false


open scoped Classical
namespace Select
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}

namespace Award
variable {d : Option A} {E G : Event J A} (H : FairLaw C μ) (g : D.Regular)
    (hb : ∀ i, D.Below D.n (D.raw i))


variable {j m q t : J} {u v e : Bool} {a c : A}

def fee (C : Source D) (j : J) (a : A) (V : Event J A) : Event J A :=
  fun z => dry D j z ∧ opp C j a z ∧ ¬ V z

def basic (D : System I J A) (m q : J) (u v : Bool) : Event J A :=
  fun z => D.designPair m q u v z.x z.s

def special (D : System I J A) (m q : J) (u v : Bool) : Event J A :=
  fun z => D.SpecW z.x z.s m q u v

structure Tariff (C : Source D) (μ : Mean J A) (j m q : J) (u v : Bool) (a : A) : Prop where
  base : ∀ d, Narrow D d → cost μ d (fee C j a (basic D m q u v)) ≤ 1/32
  main : a ≠ D.mark m + D.mark q → cost μ none (fee C j a (basic D m q u v)) ≤ 3/128
  spec : (∃ t e, D.value t e = D.mark m + D.mark q) →
    cost μ none (fee C j a (special D m q u v)) ≤ 1/64

theorem no_fee (j : J) (V : Event J A) (a : A)
    (h : ∀ z, C.inSpan z (D.mark j + a) → V z) :
    ∀ z, ¬fee C j a V z := fun z w => w.2.2 (h z w.2.1.1)

theorem lower_forced (ht : D.Top (D.ht m) (D.mark j)) (ha : D.Below (D.ht m) a)
    (he : D.mark j + D.value m (!u) + a = c) (z : Outcome J A)
    (h : fee C j a (basic D m q u v) z) : enters C j m (!u) c z := by
  have top := D.top_add_belowP ht ha
  obtain ⟨hal,hmem⟩ := (D.entryR _ _ _ m top).mp h.2.1.1
  have hne : z.s m ≠ u := fun eq => h.2.2 (Or.inl ⟨hal.1,eq⟩)
  rw [bool_neP hne,add_right_comm,he] at hmem
  exact ⟨h.1,⟨hal.1,bool_neP hne⟩,D.LR_mono _ _ _ (D.bound m).le hmem⟩

include H
theorem waived (h : D.mark j + a = D.value m u ∨ D.mark j + a = D.value q v) :
    Tariff C μ j m q u v a := by
  have hv : ∀ z, C.inSpan z (D.mark j + a) → basic D m q u v z := by
    intro z hz
    rcases h with h|h
    · rw [h] at hz
      obtain ⟨hx,hs⟩ := (D.slotR_iff _ _ _ _ _).mp hz
      exact Or.inl ⟨hx.1,hs⟩
    rw [h] at hz
    obtain ⟨hx,hs⟩ := (D.slotR_iff _ _ _ _ _).mp hz
    exact Or.inr ⟨hx.1,hs⟩
  constructor
  · intro d _
    rw [cost_zero H _ (no_fee _ _ _ hv)]
    norm_num
  · intro _
    rw [cost_zero H _ (no_fee _ _ _ hv)]
    norm_num
  intro _
  have hw : ∀ z, C.inSpan z (D.mark j + a) → special D m q u v z := fun z hz =>
    D.specW_of (hv z hz)
  rw [cost_zero H _ (no_fee _ _ _ hw)]
  norm_num

include g hb
theorem lower_tariff (ht : D.Top (D.ht m) (D.mark j)) (ha : D.Below (D.ht m) a)
    (he : D.mark j + D.value m (!u) + a = c) (hc : Short D 8 c) (hn : c ≠ 0)
    (hqm : D.ht q < D.ht m) (hrep : D.mark j = D.value m u + D.value q v) :
    Tariff C μ j m q u v a := by
  have G : Gate D j m c := ⟨he ▸ D.below_add (D.translate m ht (!u)) ha,hc,hn,
    D.lower_top ht (D.mark_lower j),Or.inr ht⟩
  have hv := lower_forced (C:=C) (q:=q) (v:=v) ht ha he
  constructor
  · intro d hd
    exact (mono H d hv).trans (gate H g hb hd.good G _)
  · intro hdiff
    have n : c ≠ D.value q (!v) := by
      intro h
      apply hdiff
      have h' := he.trans h
      rw [hrep,add_right_comm (D.value m u),D.partner] at h'
      calc a = D.mark m + D.value q v + D.value q (!v) := by
              rw [← h',←add_assoc,double_zero,zero_add]
         _ = _ := by rw [add_assoc,D.partner]
    exact (mono H none (G:=fun z => enters C j m (!u) c z ∧ ¬wants D q v z)
      (fun z h => ⟨hv z h,fun e => h.2.2 (Or.inr e)⟩)).trans
      (gate_against H g hb G _ _ (D.ht_ne hqm).symm n)
  intro _
  have hw : ∀ z, fee C j a (special D m q u v) z →
      enters C j m (!u) c z ∧ ¬dry D q z := by
    intro z hz
    have he' := hv z ⟨hz.1,hz.2.1,fun h => hz.2.2 (D.specW_of h)⟩
    exact ⟨he',D.specW_m he'.2.1.1 hz.2.2⟩
  obtain ⟨k,hk⟩ := g.complete _ hn
  cases ho : D.owner k with
  | none =>
    rw [cost_zero H _ (fun z h => G.no hk ho C z (hw z h).1.2.2)]
    norm_num
  | some l =>
    obtain rfl := (D.owner_eq _ _).mp ho
    exact (mono H none hw).trans (gate_half H g hb G _ hk q)

theorem high_tariff (ht : D.Top (D.ht m) (D.mark j))
    (hqm : D.ht q < D.ht m) (hmt : D.ht m < D.ht t) (htj : D.ht t < D.ht j)
    (u v e : Bool) : Tariff C μ j m q u v (D.value t e) := by
  have G := high_gate C.hh ht hmt htj
  have mt : m ≠ t := (D.ht_ne hmt).symm
  have qt : q ≠ t := (D.ht_ne (hqm.trans hmt)).symm
  have mq := D.ht_ne hqm
  have force (V : Event J A) (z : Outcome J A) (h : fee C j (D.value t e) V z) :
      enters C j t (!e) (D.mark j + D.mark t) z :=
    ⟨h.1,high_wants ht hmt e z h.2.1⟩
  constructor
  · intro d hd
    exact (mono H d (force _)).trans (gate H g hb hd.good G _)
  · intro _
    obtain ⟨k,hk⟩ := g.complete _ G.ne
    cases ho : D.owner k with
    | none =>
      rw [cost_zero H _ (fun z h => G.no hk ho C z (force _ z h).2.2)]
      norm_num
    | some l =>
      obtain rfl := (D.owner_eq _ _).mp ho
      by_cases hml : m = l
      · subst l
        exact (mono H none (G:=fun z => enters C j t (!e) (D.mark j + D.mark t) z ∧ ¬wants D q v z)
          (fun z h => ⟨force _ z h,fun y => h.2.2 (Or.inr y)⟩)).trans
          (gate_avoid H g hb G _ hk _ qt mq.symm)
      exact (mono H none (G:=fun z => enters C j t (!e) (D.mark j + D.mark t) z ∧ ¬wants D m u z)
        (fun z h => ⟨force _ z h,fun y => h.2.2 (Or.inl y)⟩)).trans
        (gate_avoid H g hb G _ hk _ mt hml)
  intro _
  exact (mono H none (G:=fun z => enters C j t (!e) (D.mark j + D.mark t) z ∧
      ¬D.SpecW z.x z.s m q u v) (fun z h => ⟨force _ z h,h.2.2⟩)).trans
    (gate_special H g hb G _ _ _ mq mt qt)

end Award

end Select
end Reservations.Paper.Fair.Search

#print axioms Reservations.Paper.Fair.Search.Select.Award.high_tariff
