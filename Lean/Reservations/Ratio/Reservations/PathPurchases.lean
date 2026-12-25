import Reservations.PathLabelBook
import Reservations.PathPrescription

/-!
# Constructing the labels on each selected edge of a search tree
The search is performed on the full set of label quotations. An edge
at the stop is completed by an interval label, with no extra surcharge.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price SimpleGraph
open Paths.Search Paths.Polygon.Problem
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H T : Labels q.final.card}
  {stop : ℝ} (chords : Labels q.final.card) (t : Vec n) (ht : ∀ b, 0 ≤ t b)

def trackedCost (c t : Vec n) (s : ℝ) (Q : Book q.F q.U) (H : Labels q.final.card)
    (stop : ℝ) (e : Label q.final.card) (b : Label n) :=
  c b + if e ∈ H ∨ Q.rate H stop e < stop then s*t b else 0

structure Purchases (Q : Book q.F q.U) (H T : Labels q.final.card) (stop : ℝ)
    (l : Label q.final.card → Label n) (t : Vec n) : Prop where
  label : ∀ e ∈ T, l e ∈ labels q.U e
  first : ∀ e ∈ H, ∀ b ∈ labels q.U e, Q.premium (l e) ≤ Q.premium b
  fixed : ∀ e ∈ T \ H, stop ≤ Q.rate H stop e → c (l e) < R.price*μ
  prescribed : ∀ e ∈ H, q.trackedCost c t R.price Q H stop e (l e) ≤
    R.price*(1+Q.available x e + Q.correction x e (l e))
  searched : ∀ e ∈ T \ H, q.trackedCost c t R.price Q H stop e (l e) ≤
    R.price*(1+Q.rate H stop e+(if e ∈ Q.chord ∧ Q.rate H stop e < stop then η*ρ else 0))

theorem purchase (hx : x ∈ subtourLP n) (hh : H ⊆ T) (hT : T ⊆ q.F)
    (hz : ∀ e ∈ H, threshold ≤ Incidence.mass x q.U e) (hs : ρ ≤ stop) :
    ∃ l, q.Purchases (q.quotations chords t ht) H T stop l t := by
  let Q := q.quotations chords t ht
  have hprice (b : Label n) : c b + R.price*t b = R.price*(1+Q.premium b) := by
    rw [← q.label_price chords t ht b,add_assoc]; rfl
  have hp : 0 < R.price := d.positive _
  have pick : ∀ e ∈ T, ∃ b ∈ labels q.U e,
      (e ∈ H → (∀ b' ∈ labels q.U e, Q.premium b ≤ Q.premium b') ∧
        q.trackedCost c t R.price Q H stop e b ≤ R.price*(1+Q.available x e+Q.correction x e b)) ∧
      (e ∉ H → (stop ≤ Q.rate H stop e → c b < R.price*μ) ∧
        q.trackedCost c t R.price Q H stop e b ≤ R.price*(1+Q.rate H stop e+
          (if e ∈ Q.chord ∧ Q.rate H stop e < stop then η*ρ else 0))) := by
    intro e he
    by_cases h : e ∈ H
    · obtain ⟨b,hb,hmin,hc⟩ := Q.prescribed hx (hT he) (hz e h)
      refine ⟨b,hb,fun _ => ⟨hmin,?_⟩,fun hn => (hn h).elim⟩
      rw [trackedCost,ite_eq_left (Or.inl h),hprice,add_assoc 1 (Q.available x e)]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hp.le
    rcases lt_or_ge (Q.rate H stop e) stop with h'|h'
    · obtain ⟨b,hb,hc⟩ := Q.purchased (hT he) h h'
      refine ⟨b,hb,fun hin => (h hin).elim,fun _ => ⟨fun hn => (h'.not_ge hn).elim,?_⟩⟩
      rw [trackedCost,ite_eq_left (Or.inr h'),hprice,add_assoc 1 (Q.rate H stop e)]
      simp only [and_iff_left h']
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hc) hp.le
    obtain ⟨b,hb,hc⟩ := q.label_upper (hT he)
    refine ⟨b,hb,fun hin => (h hin).elim,fun _ => ⟨fun _ => hc,?_⟩⟩
    rw [trackedCost,ite_eq_right (not_or.mpr ⟨h,h'.not_gt⟩),add_zero,
      ite_eq_right (fun ho => h'.not_gt ho.2),add_zero]
    refine hc.le.trans (mul_le_mul_of_nonneg_left ?_ hp.le)
    rw [mu_eq]
    exact add_le_add le_rfl (hs.trans h')
  obtain ⟨a,ha⟩ := R.upper.nonempty
  let : Nonempty (Label n) := ⟨s(a,a)⟩
  choose! l h using pick
  refine ⟨l,fun e he => (h e he).1,fun e he => ((h e (hh he)).2.1 he).1,
    ?_,fun e he => ((h e (hh he)).2.1 he).2,?_⟩
  · exact fun e he => ((h e (mem_sdiff.mp he).1).2.2 (mem_sdiff.mp he).2).1
  · exact fun e he => ((h e (mem_sdiff.mp he).1).2.2 (mem_sdiff.mp he).2).2

end Reservations.Bands.Region.Schedule
