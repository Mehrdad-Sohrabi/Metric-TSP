import Reservations.ConnectorOrder
import Reservations.ConnectorCost

/-!
# Uniform connector gains including the inactive choices

The benchmark for a planned connector includes one displaced edge
only when activated. A single formula for its saving therefore works
for every committed choice vector, with off choices charged no omission.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments.Connectors
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {c x d : Vec n} {P : Plan n m} {E : Attachments P k}
variable (C : Connectors E) {i : Fin k}

/-- u is the adjusted price unit, z the original rate, w the
displacement premium and loss the allowed deficit and anchor premiums. -/
structure Terms (k : ℕ) where
  u : Fin k → ℝ
  z : Fin k → ℝ
  w : Fin k → ℝ
  loss : Fin k → ℝ

def Terms.gain (t : Terms k) (i : Fin k) := t.u i*(t.w i-t.loss i)

def reference (d : Vec n) (t : Terms k) (i : Fin k) :=
  d (C.pair i) + t.u i*(1-t.z i) + if i ∈ C.active then t.u i*(1+t.w i) else 0

structure Limits (x d : Vec n) (t : Terms k) (i : Fin k) : Prop where
  low : (Column.f:ℝ) ≤ t.z i
  high : t.z i ≤ (Column.f:ℝ)+0.0044
  pos : 0 ≤ t.u i
  price : t.u i ≤ d (C.pair i)
  band : t.w i ≤ Bands.ratio
  nonneg : 0 ≤ t.loss i
  on : i ∈ C.active → E.S i ⊆ cutEdges (E.U i) ∧ deficit E x i (t.z i) ≤ 0.145 ∧
    ∃ f r, 0 ≤ r ∧ d (C.fixed i) ≤ t.u i*(1+f) ∧ d (E.edge i) ≤ t.u i*(1+r) ∧
      deficit E x i (t.z i)+f+r ≤ t.loss i
  off : i ∉ C.active → d (C.fixed i) ≤ t.u i*(1+Bands.ratio) ∧
    d (C.pair i) ≤ t.u i*(1+Bands.ratio) ∧ E.forbidden x i ≤ 0.063

theorem save (hx : x ∈ subtourLP n) {t : Terms k} (h : C.Limits x d t i) :
    C.expense x d i + t.gain i ≤ C.reference d t i := by
  unfold reference Terms.gain
  by_cases hi : i ∈ C.active
  · obtain ⟨hs,hd,f,r,hr,hf,he,hl⟩ := h.on hi
    have hh := C.cost_active hx hi hs hf he h.pos hr h.low hd
    rw [ite_eq_left hi]
    linarith only [hh,mul_le_mul_of_nonneg_left hl h.pos]
  obtain ⟨hf,hr,hb⟩ := h.off hi
  have hh := C.cost_off hx hi h.high h.pos hf hr hb
  rw [ite_eq_right hi]
  have cap := (sub_le_self _ h.nonneg).trans (h.band.trans (le_max_right (0.073:ℝ) _))
  linarith only [hh,h.price,mul_le_mul_of_nonneg_left cap h.pos]

def benchmark (x d : Vec n) (t : Terms k) :=
    cost d C.remainder -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) +
        ∑ i, C.reference d t i

theorem Family.gain_tour (F : Family n m k) (h : F.Causal)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) (t : Terms k)
    (g : ∀ a i, (F.orders a).Limits x d t i) :
    ∃ a, TourAt c ((F.orders a).benchmark x d t + lpCost c x / 2 - ∑ i, t.gain i) := by
  obtain ⟨a,v,w,hw,ht⟩ := F.tour h hn hc hx d hd
  refine ⟨a,v,w,hw,ht.trans ?_⟩
  have hh := sum_le_sum (s:=univ) fun i _ => (F.orders a).save hx (g a i)
  rw [sum_add_distrib] at hh
  unfold benchmark
  linarith only [hh]

end Reservations.Incidence.Plan.Attachments.Connectors
