import Reservations.TestWiring
import Reservations.HtestOrdered

/-!
# The remaining test in `CertAt` form

`Stage.TestCert` asks, per sublist and endpoint choice, for parameters `a, b, R, c` and, per
child, a table piece `(l, b₀, b₁, r₀, r₁, H₀, H₁)` interpolating `b_i`, `r_i` and bounding the
actual payment `H_i ≥ 0`, together with the certificate `Compose.CertAt` at
`p₀ = max(2, 1 + M − q₁)` at both endpoints, for every ordered `0 ≤ q₃ ≤ q₂ ≤ q₁ = 1 − d` and
every shifted binomial rest law `k + Bin(m, y)` with `1 + M − p ≤ q₁`, `M = q₁ + q₂ + q₃ + k + m y`.

* `Stage.testBin_of_cert`: `TestCert → TestBin` (`Compose.htest_of_cert_ordered`, `p ≥ 2` from
  `p_bounds`);
* `Schedules.TestCertAll`, `Schedules.testBinAll_of_cert`;
* `Assembly.exteriorOpen_of_cert`: `ExteriorOpen` from a max-entropy limit with the four-exit
  layer and the certificate.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- **The remaining test in `CertAt` form.** -/
def TestCert (s : Stage) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) : Prop :=
  ∀ S ⊆ L.children (castShore P),
    rangeCut (exitMean x ν P) < ∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i →
    ∀ r : Shore (n+1) → ℝ, (∀ i ∈ S, r i = 0 ∨ r i = breakAt s (excess x P) x (castShore P) i) →
    ∃ (a b : Shore (n+1) → ℝ) (R c : ℝ),
      (∀ i ∈ S, 0 ≤ r i ∧ r i ≤ R) ∧ 0 ≤ R ∧ R ≤ 0.275 ∧ 0 ≤ c ∧ R ≤ 6*c ∧ R^2 ≤ 2*c ∧
      4*c ≤ 1 ∧
      (∀ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i ≤ b i) ∧
      (∀ i ∈ S, 0 ≤ a i ∧ means (Conditioned.draws P hx ν hp) (castShore P) i ≤ a i ∧ a i ≤ 1) ∧
      ∀ i ∈ S, ∃ (l b0 b1 r0 r1 H0 H1 : ℝ), 0 ≤ l ∧ l ≤ 1 ∧ 0 ≤ r0 ∧ 0 ≤ r1 ∧ 0 ≤ b0 ∧
        0 ≤ b1 ∧ b i = (1 - l) * b0 + l * b1 ∧ r i = (1 - l) * r0 + l * r1 ∧
        0 ≤ Single.payment (firstPrice s (excess x P) x (castShore P) i)
          (kinkPrice s (excess x P) x (castShore P) i)
          (breakAt s (excess x P) x (castShore P) i) (r i) ∧
        Single.payment (firstPrice s (excess x P) x (castShore P) i)
          (kinkPrice s (excess x P) x (castShore P) i)
          (breakAt s (excess x P) x (castShore P) i) (r i) ≤ (1 - l) * H0 + l * H1 ∧
        ∀ (d q2 q3 : ℝ) (k m : ℕ) (y : ℝ), 0 ≤ d → d ≤ 1 → 0 ≤ q3 → q3 ≤ q2 →
          q2 ≤ 1 - d → 0 ≤ y → y ≤ 1 →
          1 + (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) - exitMean x ν P ≤
            1 - d →
          (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) =
            (1 - d) + q2 + q3 + (k + m * y) →
          Compose.CertAt (Compose.p0 (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i)
              (1 - d)) H0 d q2 q3 k m y b0 r0 R c
              (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) ∧
            Compose.CertAt (Compose.p0
              (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (1 - d)) H1 d q2 q3
              k m y b1 r1 R c
              (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i)

/-- **`TestBin` from the certificate.** -/
theorem testBin_of_cert {s : Stage} {P : Shore n} (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (he : excess x P < 2) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (h : TestCert L hx ν s P hp) : TestBin L hx ν s P hp := by
  intro S hS hM r hr
  obtain ⟨a, b, R, c, hrR, hR0, hRu, hc0, h1, h2, h4, hmb, ha, hcert⟩ := h S hS hM r hr
  refine ⟨a, b, R, c, hrR, hR0, hRu, hc0, h1, h2, h4, hmb, ha,
    fun i hi d q2 q3 k m y hd0 hd1 h30 h32 h21 hy0 hy1 hq1 hMeq z hz hz1 => ?_⟩
  obtain ⟨l, b0, b1, r0, r1, H0, H1, hl0, hl1, hr0, hr1, hb0, hb1, hb, hrl, hH0, hH, hc⟩ :=
    hcert i hi
  obtain ⟨c0, c1⟩ := hc d q2 q3 k m y hd0 hd1 h30 h32 h21 hy0 hy1 hq1 hMeq
  have hmax : max q2 q3 = q2 := max_eq_left h32
  have hmin : min q2 q3 = q3 := min_eq_right h32
  have c0' : Compose.CertAt (Compose.p0
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (1 - d)) H0 d
      (max q2 q3) (min q2 q3) k m y b0 r0 R c
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) := by
    rw [hmax, hmin]; exact c0
  have c1' : Compose.CertAt (Compose.p0
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (1 - d)) H1 d
      (max q2 q3) (min q2 q3) k m y b1 r1 R c
      (∑ i ∈ S, means (Conditioned.draws P hx ν hp) (castShore P) i) (a i) := by
    rw [hmax, hmin]; exact c1
  have key := Compose.htest_of_cert_ordered ⟨hd0, hd1⟩ ⟨h30.trans h32, by linarith⟩
    ⟨h30, by linarith⟩ ⟨hy0, hy1⟩ hl0 hl1 hr0 hr1 hb0 hb1 hb hH hH0
    (p_bounds hx ν hν hP he).1 hq1 hMeq c0' c1' z hz hz1
  rw [← hrl] at key
  exact key

end Reservations.Exterior.Controls.Region.Stage

namespace Reservations.Bands.Schedules
open Finset TSPGap RecursiveTSP
open Exterior.Exchange Exterior.Trees Exterior.Controls.Region
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
    (H : Schedules d hx)

/-- The certificate at every eligible region of positive award. -/
def TestCertAll (ν : TreeDist n (internal x)) : Prop :=
  ∀ R : Region d, eligibleRegion R → 0 < H.plainAward R →
    ∀ hp : 0 < ν.probEvent (InducesTreeOn (rootFree R.P)),
      Stage.TestCert H.regionList hx ν (Stage.nonmixed (Grid.excess x R.P)) (rootFree R.P) hp

theorem testBinAll_of_cert (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν)
    (h : H.TestCertAll ν) : H.TestBinAll ν := by
  intro R hR hpos hp
  obtain ⟨_, hne, _, hlt⟩ := scheduled_P R hR
  exact Stage.testBin_of_cert H.regionList hx ν hν hne hlt hp (h R hR hpos hp)

end Reservations.Bands.Schedules

namespace Reservations.Assembly
open Finset TSPGap RecursiveTSP Bands.Schedules
open Exterior.Controls.Region
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}

/-- **The exterior ledger from the four-exit layer and the certificate** at a max-entropy
limit. -/
theorem exteriorOpen_of_cert (hn : 2 ≤ n) (hc : IsMetric c) (unit : lpCost c x = 1)
    {L : D.Schedules hx}
    (h : ∃ ν : TreeDist n (Exterior.Trees.internal x), IsMaxEntropyLimit ν ∧
      L.FourLayerAll ν ∧ L.TestCertAll ν) :
    ExteriorOpen L := by
  obtain ⟨ν, hν, h4, ht⟩ := h
  exact exteriorOpen_of_testBin hn hc unit ⟨ν, hν, h4, L.testBinAll_of_cert ν hν ht⟩

end Reservations.Assembly
