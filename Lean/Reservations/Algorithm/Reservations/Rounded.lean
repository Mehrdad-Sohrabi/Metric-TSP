import Reservations.SampleBound

/-!
# Capped and rounded original premiums

The floor coefficient is an integer at most one million. It needs only
the label cost and the regional prices, before the sample is drawn.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1200000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {P U : Shore n} {s ρ : ℝ} {k : ℕ} {lam : ℝ}

def tick (s ρ : ℝ) := s * ρ / 1000000

def units (s ρ y : ℝ) := ⌊min (s*ρ) (y-s) / tick s ρ⌋₊

theorem rounding {y : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ ρ) (hy : s ≤ y) :
    units s ρ y ≤ 1000000 ∧
    (units s ρ y : ℝ) * tick s ρ ≤ min (s*ρ) (y-s) ∧
    min (s*ρ) (y-s) ≤ (units s ρ y : ℝ) * tick s ρ + tick s ρ := by
  let q := tick s ρ
  let z := min (s*ρ) (y-s)
  have hz : 0 ≤ z := le_min (mul_nonneg hs hr) (sub_nonneg.mpr hy)
  have hle : z ≤ 1000000*q := by
    unfold q tick z
    linarith only [min_le_left (s*ρ) (y-s)]
  have hq : 0 ≤ q := by unfold q tick; positivity
  change ⌊z / q⌋₊ ≤ 1000000 ∧ (⌊z/q⌋₊ : ℝ)*q ≤ z ∧ z ≤ (⌊z/q⌋₊ : ℝ)*q + q
  rcases hq.eq_or_lt with h0|h0
  · have he : z = 0 := by linarith
    simp [he,hq]
  · have h1 := (le_div_iff₀ h0).mp (Nat.floor_le (div_nonneg hz hq))
    have h2 := (div_lt_iff₀ h0).mp (Nat.lt_floor_add_one (z/q))
    have h3 : (⌊z/q⌋₊ : ℝ) ≤ 1000000 := le_of_mul_le_mul_right (h1.trans hle) h0
    exact ⟨by exact_mod_cast h3,h1,by linarith only [h2]⟩

namespace Panel
variable (t : Panel G W P U c s ρ k)

def rounded := ∑ f ∈ t.L, (units s ρ (c f) : ℝ) * tick s ρ

theorem rounded_count :
    t.rounded = ((∑ f ∈ t.L, units s ρ (c f) : ℕ) : ℝ) * tick s ρ := by
  simp only [rounded,Nat.cast_sum,sum_mul]

theorem rounded_le (hs : 0 ≤ s) (hr : 0 ≤ ρ) : t.rounded ≤ t.premium :=
  sum_le_sum fun _ hf => (rounding hs hr (t.floor _ hf)).2.1.trans (min_le_right _ _)

theorem rounded_nonneg (hs : 0 ≤ s) (hr : 0 ≤ ρ) : 0 ≤ t.rounded := by
  rw [rounded_count]
  unfold tick
  positivity

theorem original_labels :
    G.filter (fun e => e ∈ inner P U) = t.L.val := by
  have h1 : (G - t.L.val).filter (fun e => e ∈ inner P U) = 0 := by
    exact Multiset.eq_zero_of_forall_notMem fun e h =>
      t.free e (Multiset.mem_filter.mp h).1 (Multiset.mem_filter.mp h).2
  have h2 : t.L.val.filter (fun e => e ∈ inner P U) = t.L.val :=
    Multiset.filter_eq_self.mpr fun e he => t.rem e (mem_val.mp he)
  have eq := congrArg (fun A : Edges n => A.filter (fun e => e ∈ inner P U))
    (Multiset.sub_add_cancel t.sub)
  simp only [Multiset.filter_add,h1,h2,zero_add] at eq
  exact eq.symm

theorem size_eq : count G (inner P U) = t.L.card :=
  congrArg Multiset.card t.original_labels

def toLottery (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (E : Finset (Label n))
    (hs : 0 ≤ s) (hr : 0 ≤ ρ) (hw : 0 ≤ weight x P U) :
    Lottery G W P U c x :=
  ⟨⟨s,ρ,k,t,hs,hr,hw⟩,alternateLaw E hx hl P U,t.rounded,
    t.rounded_nonneg hs hr,t.rounded_le hs hr⟩
end Panel
end Reservations.Exterior.Exchange
