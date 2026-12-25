import Reservations.DonorTickets
import Mathlib.Tactic

/-!
# §13: from single-owner and single-edge checks to the path bill

A local realization needs no path maxima. Its vertex check refers to
one record and the extra P credit at an individual incidence. Its edge
check compares one mass to two seven-bit histograms. The table proof
controls the use of any two different incidences, and prevents the P
credit at an internal vertex from being used twice.
-/
noncomputable section
namespace Reservations.DonorTickets
set_option maxHeartbeats 1600000

def Row.separated (r : Row) :=
  r.ports.all fun p => r.ports.all fun q =>
    p.group == q.group || p.port.role != .P || q.port.role != .P

structure Charts where
  ports : Bool → List Port
  records : Bool → List RawRow
  checked : ∀ I, Certified I (ports I) (records I)
  sep : ∀ I, ((expand (ports I) (records I)).all Row.separated) = true

def Charts.has (T : Charts) (I : Bool) (r : Row) :=
  r ∈ expand (T.ports I) (T.records I)

theorem Charts.row_valid {T : Charts} {I : Bool} {r : Row} (hr : T.has I r) :
    r.valid = true := List.all_eq_true.mp (T.checked I).rows r hr

theorem Charts.no_repeat {T : Charts} {I : Bool} {r : Row} (hr : T.has I r)
    {p q : Position} (hp : p ∈ r.ports) (hq : q ∈ r.ports)
    (ne : p.group ≠ q.group) : p.port.role ≠ .P ∨ q.port.role ≠ .P := by
  have hh := List.all_eq_true.mp (T.sep I) r hr
  have a := List.all_eq_true.mp (List.all_eq_true.mp hh p hp) q hq
  by_contra! bad
  simp [ne,bad.1,bad.2] at a
  contradiction

theorem covers_bound {p q : Pair} {n w t : ℕ} (h : covers p q n = true)
    (hw : 1 ≤ w ∧ w ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) :
    (w:ℝ)*t*n/2 ≤ (p.atWeight w:ℝ) + q.atWeight t := by
  simp only [covers,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have a' : (n:ℝ) ≤ 2 * (p.one + (q.one:ℝ)) := by exact_mod_cast a
  have b' : (n:ℝ) ≤ (p.one:ℝ) + q.two := by exact_mod_cast b
  have c' : (n:ℝ) ≤ (p.two:ℝ) + q.one := by exact_mod_cast c
  have d' : 2 * (n:ℝ) ≤ (p.two:ℝ) + q.two := by exact_mod_cast d
  rcases (show w = 1 ∨ w = 2 by omega) with rfl|rfl <;>
    rcases (show t = 1 ∨ t = 2 by omega) with rfl|rfl <;>
    norm_num [Pair.atWeight] <;> linarith

theorem fits_bound {cost p q : Pair} {w : ℕ} (h : fits cost p q = true)
    (hw : 1 ≤ w ∧ w ≤ 2) :
    (cost.atWeight w:ℝ) + p.atWeight w + q.atWeight w ≤ 2112 * (w:ℝ) := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases (show w = 1 ∨ w = 2 by omega) with rfl|rfl
  · norm_num [Pair.atWeight]
    exact_mod_cast h.1
  · norm_num [Pair.atWeight]
    exact_mod_cast h.2

theorem edge_bound {p q : Port} {I : Bool} {w t : ℕ} {m : ℝ}
    (hw : 1 ≤ w ∧ w ≤ 2) (ht : 1 ≤ t ∧ t ≤ 2) (hm : m ≤ (p.weight q : ℝ))
    {u v : Pair} (h : covers u v (Port.net I p q) = true) :
    (w:ℝ)*t*m/2 ≤ ((u.atWeight w:ℝ) + w * (Port.credit I p q:ℝ)) +
      ((v.atWeight t:ℝ) + t * (Port.credit I q p:ℝ)) := by
  have hx : p.weight q ≤ Port.net I p q + Port.credit I p q + Port.credit I q p := by
    unfold Port.net
    omega
  have hm' : m ≤ (Port.net I p q:ℝ) + Port.credit I p q + Port.credit I q p :=
    hm.trans (by exact_mod_cast hx)
  have h₁ : (w:ℝ)*t ≤ 2*w := by nlinarith [show (t:ℝ) ≤ 2 by exact_mod_cast ht.2]
  have h₂ : (w:ℝ)*t ≤ 2*t := by nlinarith [show (w:ℝ) ≤ 2 by exact_mod_cast hw.2]
  linarith only [covers_bound h hw ht,mul_le_mul_of_nonneg_left hm' (show (0:ℝ) ≤ w*(t:ℝ) by positivity),
    mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) (Port.credit I p q)),
    mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α:=ℝ) (Port.credit I q p))]

variable {J : Type} (T : Charts) (rel : J → J → Prop) (mass : J → J → ℝ)
    (room : J → ℕ → ℝ)

/-- Local data only. `turn` excludes the use of the same group at an
internal owner. Actual geometric realization is a separate step. -/
structure Reading where
  col : J → Bool
  row : J → Row
  port : J → J → Position
  entry : ∀ {i j}, rel i j → T.has (col i) (row i)
  port_mem : ∀ {i j}, rel i j → port i j ∈ (row i).ports
  same : ∀ {i j}, rel i j → col i = col j
  turn : ∀ {i j k}, rel i j → rel i k → j ≠ k → (port i j).group ≠ (port i k).group
  compatible : ∀ {i j}, rel i j → (port i j).port.compatible (port j i).port = true
  count : ∀ {i j}, rel i j → mass i j ≤ ((port i j).port.weight (port j i).port : ℝ)
  capacity : ∀ {i j}, rel i j → ∀ w : ℕ, 1 ≤ w ∧ w ≤ 2 →
    2112 * (w:ℝ) + w * (Port.credit (col i) (port i j).port (port j i).port:ℝ) ≤
      room i w + (row i).cost.atWeight w

end Reservations.DonorTickets
