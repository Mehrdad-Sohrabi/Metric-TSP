import RecursiveTSP.Acceptance

/-!
# Two-row minors in the exterior-pair argument

The input here is the projected coin representation of the conditional
boundary law. We derive the pair inequality by summing the squared two-row
minors, keeping the lighter side of the forced eigenvector.
-/
noncomputable section
namespace RecursiveTSP.Exterior
open Finset TSPGap
variable {A B : Type*} {S : Finset A} {T : Finset B}

def energy (S : Finset A) (u : A → ℝ) : ℝ := ∑ i ∈ S, (u i)^2

theorem energy_nonneg (S : Finset A) (u : A → ℝ) :
    0 ≤ energy S u := sum_nonneg fun i _ => sq_nonneg (u i)

/-- Mixed squared minors of two orthogonal unit vectors written in blocks. -/
theorem two_row_minors {u U : A → ℝ} {v V : B → ℝ}
    (h : energy S u + energy T v = 1) (h' : energy S U + energy T V = 1)
    (hoff : (∑ i ∈ S, u i * U i) + (∑ j ∈ T, v j * V j) = 0) :
    (∑ i ∈ S, ∑ j ∈ T, (u i * V j - v j * U i)^2) =
    energy S u + (1 - 2 * energy S u)*energy S U +
      2*(∑ i ∈ S, u i * U i)^2 := by
  have he : (∑ i ∈ S, ∑ j ∈ T, (u i * V j - v j * U i)^2) =
      energy S u * energy T V + energy S U * energy T v -
        (∑ i ∈ S, u i * U i)*(∑ j ∈ T, v j * V j)*2 := by
    unfold energy
    simp only [sum_mul, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [he, show energy T V = 1 - energy S U by linarith only [h'],
    show energy T v = 1 - energy S u by linarith only [h],
    show (∑ j ∈ T, v j * V j) = -(∑ i ∈ S, u i * U i) by linarith only [hoff]]
  ring

/-- Two retained sides of a rectangle after conditioning. The fields
are the two projected means, a bound on their sum, and the exact
two-row formula for a sole additional success. -/
structure Projection (S : Finset A) (T : Finset B) (d mass : ℝ) where
  k : ℕ
  p : Fin k → ℝ
  u : A → ℝ
  v : B → ℝ
  U : Fin k → A → ℝ
  V : Fin k → B → ℝ
  g : ℝ
  conn : ℝ
  miss : ℝ
  excess : 0 ≤ g ∧ g ≤ 0.02
  connected : 0.99 ≤ conn
  absence : d ≤ miss
  eig : ∀ l, 0 ≤ p l ∧ p l ≤ 1
  unit : energy S u + energy T v = 1
  units : ∀ l, energy S (U l) + energy T (V l) = 1
  orthog : ∀ l, (∑ i ∈ S, u i * U l i) + (∑ j ∈ T, v j * V l j) = 0
  left : d+g ≤ energy S u+(∑ l, p l * energy S (U l))
  right : d+g ≤ energy T v+(∑ l, p l * energy T (V l))
  lower : d+g ≤ ∑ l, p l
  upper : (∑ l, p l) ≤ 1+g
  minors : mass = conn*miss * (∑ l, p l * zeroHits (univ.erase l) p *
      (∑ i ∈ S, ∑ j ∈ T, (u i * V l j - v j * U l i)^2))

namespace Projection
variable {d mass : ℝ} (M : Projection S T d mass)

def flip : Projection T S d mass where
  k := M.k
  p := M.p
  u := M.v
  v := M.u
  U := M.V
  V := M.U
  g := M.g
  conn := M.conn
  miss := M.miss
  excess := M.excess
  connected := M.connected
  absence := M.absence
  eig := M.eig
  unit := by rw [add_comm]; exact M.unit
  units l := by rw [add_comm]; exact M.units l
  orthog l := by rw [add_comm]; exact M.orthog l
  left := M.right
  right := M.left
  lower := M.lower
  upper := M.upper
  minors := by
    refine M.minors.trans (congrArg (M.conn*M.miss * ·) ?_)
    refine sum_congr rfl fun l _ => congrArg (M.p l * zeroHits (univ.erase l) M.p * ·) ?_
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by ring

private def lightSpectrum (hd : 0 ≤ d) (hl : energy S M.u ≤ 1/2) :
    Spectrum d mass where
  k := M.k
  p := M.p
  a l := M.p l * energy S (M.U l)
  g := M.g
  w := energy S M.u
  conn := M.conn
  miss := M.miss
  excess := M.excess
  light := ⟨energy_nonneg _ _,hl⟩
  connected := M.connected
  absence := M.absence
  color l := by
    have hp := (M.eig l).1
    exact ⟨mul_nonneg hp (energy_nonneg _ _), mul_le_of_le_one_right hp
      (by linarith only [M.units l,energy_nonneg T (M.V l)])⟩
  eig l := (M.eig l).2
  side := M.left
  lower := M.lower
  upper := M.upper
  pair := by
    refine le_trans ?_ M.minors.ge
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by linarith [M.connected]) (hd.trans M.absence))
    unfold sole
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun l _ => ?_
    rw [two_row_minors M.unit (M.units l) (M.orthog l)]
    have hn := zeroHits_nonneg (p := M.p) (s := univ.erase l) (fun i _ => (M.eig i).2)
    linarith only [mul_nonneg (mul_nonneg (M.eig l).1 hn)
      (sq_nonneg (∑ i ∈ S, M.u i * M.U l i))]

/-- Either block may be chosen as the lighter side. -/
def toSpectrum (hd : 0 ≤ d) : Spectrum d mass :=
  if hl : energy S M.u ≤ 1/2 then M.lightSpectrum hd hl
  else M.flip.lightSpectrum hd (show energy T M.v ≤ 1/2 by linarith only [hl,M.unit])

end Projection

variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}

/-- Realize a plan from the projection representation on each active cut. -/
def PairTest.ofProjections (P : PairTest n)
    (h : ∀ (S : Finset ↥P.left) (T : Finset ↥P.right),
      let d := 1-outside (fun i => x i.val) (fun j => x j.val) S T-0.02075
      0 < target d → Nonempty (Projection S T d (∑ i ∈ S, ∑ j ∈ T, P.cell μ i j))) :
    PairPlan μ x where
  toPairTest := P
  spectrum := by
    intro S T d ht
    obtain ⟨M⟩ := h S T ht
    exact ⟨M.toSpectrum (by change 0 ≤ d; unfold target at ht; linarith)⟩

end RecursiveTSP.Exterior
