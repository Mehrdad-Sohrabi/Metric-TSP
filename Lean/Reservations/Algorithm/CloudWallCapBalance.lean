import CloudWallCapArithmetic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact normalized balance from plan labels and surplus parts -/
namespace Reservations.Paper.Due
open TSPGap RecursiveTSP Assembly Bands.Schedules Finset
open scoped Classical
set_option maxHeartbeats 1900000
set_option maxRecDepth 8400

def surcharge (p a : ℚ) :=
  max 0 (a / p - 1 - Column.u) / (1 + Column.u)

def adjusted (p a : ℚ) :=
  max a ((1 + Column.u) * p)

def extra (q : Four) :=
  max 0 (min (adjusted q.1 q.2.1) (adjusted q.1 q.2.2.1) - adjusted q.1 q.2.2.2)

def debit (q : Four) (z e : ℚ) :=
  Column.ds * q.1 * (1 + 2 * z + e / 2) + extra q -
    (1 + Column.u) * q.1 * z * (Column.ds / (1 + Column.u) - surcharge q.1 q.2.1)

def bill (p a x : ℚ) (tree : Bool) : ℚ :=
  ((1 - Column.u / Column.rho) * (Column.mu * p) -
    (adjusted p a - Column.u * (p / (1 - 1 / Column.mu)))) *
    ((if tree then 1 else 0) - x)

def balance (q : Four) (z e b : ℚ) :=
  b + Column.ds * q.1 * (e / 2) + debit q z e

def amounts (q : Four) (t : Amount) : Amount :=
  (q.1,surcharge q.1 q.2.1,balance q t.1 t.2.1 t.2.2)

noncomputable section

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {T : Labels n} {W : Realized L T}
    {i : Fin L.m} {p a y : ℚ} {q : Four} {t : Amount} {f : Label n} {tree : Bool}

theorem adjusted_eq (price : (p:ℝ) = L.price i) (cost : (a:ℝ) = c f)
    (band : d.s (L.site i).level ≤ c f ∧ c f < d.s ((L.site i).level+1)) :
    (adjusted p a : ℝ) = d.adjusted (c f) := by
  unfold adjusted
  push_cast
  rw [price,cost,d.adjusted_eq,d.base_eq band.1 band.2]
  rfl

theorem bill_eq (price : (p:ℝ) = L.price i) (cost : (a:ℝ) = c f) (value : (y:ℝ) = x f)
    (used : tree = true ↔ f ∈ T) (mem : f ∈ L.allBills i) :
    (bill p a y tree:ℝ) =
      (d.compress (d.s ((L.site i).level+1)) - d.compress (c f)) * difference x T f := by
  have band := d.band_eq.mp (L.stage_spec (mem_filter.mp mem).2).1.1
  unfold bill difference
  push_cast
  rw [adjusted_eq price cost band,price,value,d.compress_at,d.upper,d.compress_edge band.1 band.2]
  simp only [used,Bands.scale,Bands.Schedules.price,apply_ite ((↑) : ℚ → ℝ),Rat.cast_zero,Rat.cast_one]


structure Quoted (W : Realized L T) (i : Fin L.m) (q : Four) : Prop where
  price : (q.1:ℝ) = L.price i
  a : (q.2.1:ℝ) = c (W.plan.a i)
  b : (q.2.2.1:ℝ) = c (W.plan.b i)
  alt : (q.2.2.2:ℝ) = c (W.plan.alt i)

namespace Quoted
variable (r : Quoted W i q)
include r

theorem pairPrice_eq : (surcharge q.1 q.2.1:ℝ) = W.pairPrice i := by
  unfold surcharge Realized.pairPrice Bands.surcharge
  push_cast
  rw [r.price,r.a]

theorem extra_eq : (extra q:ℝ) = W.extra i := by
  obtain ⟨a,b,h⟩ := W.prices i
  unfold extra Realized.extra
  push_cast
  rw [adjusted_eq r.price r.a a,adjusted_eq r.price r.b b,adjusted_eq r.price r.alt h]

theorem debit_eq {z e : ℚ} (hz : (z:ℝ) = (L.trial i).z) (he : (e:ℝ) = L.excess i) :
    (debit q z e:ℝ) = W.debit i := by
  unfold debit Realized.debit Bands.ratio
  push_cast
  rw [r.price,hz,he,r.extra_eq,r.pairPrice_eq]

theorem balance_eq {z e b : ℚ} (hz : (z:ℝ) = (L.trial i).z) (he : (e:ℝ) = L.excess i)
    (hb : (b:ℝ) = L.surplusMass T i) :
    (balance q z e b:ℝ) = W.balance i := by
  unfold balance Realized.balance
  push_cast
  rw [r.price,he,hb,r.debit_eq hz he]
end Quoted
end
end Reservations.Paper.Due
#print axioms Reservations.Paper.Due.Quoted.balance_eq
#print axioms Reservations.Paper.Due.bill_eq
