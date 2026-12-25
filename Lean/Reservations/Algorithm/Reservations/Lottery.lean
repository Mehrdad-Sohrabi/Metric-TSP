import Reservations.Trial

/-!
# Local expected scores from an alternate crossing

The law includes a null outcome. A favorable alternate is substituted
at a single position. We use cost units throughout, so a capped premium
and the rounded sum are already multiplied by the regional price.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {P U : Shore n}

abbrev Draw (P U : Shore n) := Option ↥(inner P U)

def alternate : Draw P U → Edges n
  | .none => 0
  | .some e => {e.val}

theorem alternate_single (w : Draw P U) (E : Finset (Label n)) :
    count (alternate w) E ≤ 1 := by
  cases w with
  | none => simp [alternate,count]
  | some e =>
    by_cases h : e.val ∈ E <;> simp [alternate,count,Multiset.filter_singleton,h]

structure Lottery (G : Edges n) (W : Finset (Label n)) (P U : Shore n) (c x : Vec n)
    extends Bid G W P U c x where
  draw : Law (Draw P U)
  rounded : ℝ
  lower : 0 ≤ rounded
  upper : rounded ≤ t.premium

namespace Lottery
open Panel
variable (d : Lottery G W P U c x)

def bonus (a : ℝ) : Draw P U → ℝ
  | .none => 0
  | .some e => max 0 (a - (c e.val - d.s))

def unitValue := (d.s + d.t.cap) * weight x P U

def initial (w : Draw P U) :=
  if d.t.L.card = 1 then d.unitValue + d.bonus (d.s * weight x P U + d.t.cap) w
  else max 0 (2*d.s*weight x P U - 4*d.s*d.ρ*d.k + 2*d.rounded)

def reduced (w : Draw P U) :=
  if d.t.L.card = 1 then d.unitValue
  else d.bonus (d.s*weight x P U - 4*d.s*d.ρ*d.k) w

def score (N : ℕ) (w : Draw P U) :=
  if N = 0 then d.initial w else if N = 1 then d.reduced w else 0

def A := d.draw.avg d.initial
def B := d.draw.avg d.reduced

theorem outcome {N : ℕ} {V : Position → Prop} (ok : Run.enough N V) (w : Draw P U) :
    ∃ new ≤ alternate w, Offer G W P U c x V (d.score N w) new := by
  have idle := Offer.zero (W := W) (U := U) (c := c) (x := x) (V := V)
    d.t.positive.choose d.t.base
  have hm : d.t.L.card ≠ 1 → 1 < d.t.L.card := by
    have := card_pos.mpr d.t.positive
    omega
  by_cases h0 : N = 0
  · obtain ⟨p,q,hpq,hp,hq⟩ := ok.1 h0
    simp only [score,h0,ite_true,initial]
    by_cases hu : d.t.L.card = 1
    · rw [ite_eq_left hu]
      have base := d.t.unit_base hu d.valid hp
      cases w with
      | none => exact ⟨0,le_rfl,by simpa [bonus,unitValue] using base⟩
      | some e =>
        rw [bonus]
        rcases le_total (d.s*weight x P U + d.t.cap - (c e.val - d.s)) 0 with h|h
        · rw [max_eq_left h,add_zero]
          exact ⟨0,by simp,base⟩
        · rw [max_eq_right h]
          exact ⟨{e.val},le_rfl,d.t.unit_substitution hu d.valid hpq hp hq e.property⟩
    · rw [ite_eq_right hu]
      refine ⟨0,by simp,?_⟩
      rcases le_total (2*d.s*weight x P U - 4*d.s*d.ρ*d.k + 2*d.rounded) 0 with h|h
      · rwa [max_eq_left h]
      · rw [max_eq_right h]
        exact (d.t.multi_double (hm hu) d.valid hpq hp hq).mono (by linarith only [d.upper])
  by_cases h1 : N = 1
  · obtain ⟨p,hp⟩ := ok.2 h1.le
    simp only [score,h1,ite_true,reduced]
    by_cases hu : d.t.L.card = 1
    · rw [ite_eq_left hu]
      exact ⟨0,by simp,d.t.unit_base hu d.valid hp⟩
    · rw [ite_eq_right hu]
      cases w with
      | none => exact ⟨0,le_rfl,idle⟩
      | some e =>
        rw [bonus]
        rcases le_total (d.s*weight x P U - 4*d.s*d.ρ*d.k - (c e.val - d.s)) 0 with h|h
        · rw [max_eq_left h]; exact ⟨0,by simp,idle⟩
        · rw [max_eq_right h]
          exact ⟨{e.val},le_rfl,d.t.multi_substitution (hm hu) d.valid hp e.property⟩
  · exact ⟨0,by simp,by simpa [score,h0,h1] using idle⟩

end Lottery
end Reservations.Exterior.Exchange
