import Reservations.EndpointPrice
import Reservations.HtestFlat
import Reservations.BetaBridge

/-!
# The scalar certificate for the nonmixed estimate

`Endpoints` is an analytic statement about the 21 rows of
`CertKernel.specs`. Its quantified inputs are the scalar laws in
`LawData` and eight nonnegative weights summing to one. The two
extra zero-mass endpoints follow from the occupancy argument.

A successful run of a numerical program alone does not supply this
hypothesis. Its proof still requires complete verification of the
box bounds and discretization error, or a direct analytic argument.
-/

noncomputable section
namespace Reservations.Exterior.PanelChart
open Finset Compose
open Controls.Region.Stage (betaP)
set_option maxHeartbeats 1600000
set_option maxRecDepth 4000

namespace LawData

def reduced (q : LawData) := p0 q.M (1-q.d)

def beta (q : LawData) := betaP q.reduced

theorem beta_bounds (q : LawData) : 0 ≤ q.beta ∧ q.beta ≤ 0.69 := by
  have hp : q.reduced ≤ 4 := max_le (by norm_num) q.bound
  unfold beta betaP
  have h : max 0 (q.reduced - 3) ≤ 1 := max_le (by norm_num) (by linarith)
  constructor <;> linarith only [h, le_max_left 0 (q.reduced - 3)]

/-- At a given table knot, keep the exact second-order term whenever the
removal probability is constant throughout the interpolation interval. -/
def condition (q : LawData) (v : Knot) : Prop :=
  let H := price q.beta v.b v.r v.w v.bonus
  if v.ramp then
    CertAt q.reduced H q.d q.q₂ q.q₃ q.k q.m q.y v.b v.r 0.20 (1/30) q.M v.a
  else
    CertAtExact q.reduced H q.d q.q₂ q.q₃ q.k q.m q.y v.b v.r 0.20 (1/30) q.M v.a

theorem zero_ramp (q : LawData) : q.condition zeroRamp := by
  intro z _ _
  exact testW_b_zero_bin (by norm_num [zeroRamp, price]) q.hd q.q₂_bounds q.q₃_bounds q.hy q.heq z

theorem zero_flat (q : LawData) : q.condition zeroFlat := by
  change CertAtExact (p0 q.M (1-q.d)) (price q.beta 0 0 0 0)
    q.d q.q₂ q.q₃ q.k q.m q.y 0 0 0.20 (1/30) q.M 1
  intro z _ _
  rw [← BInterp.testW_zero]
  exact testW_b_zero_bin (by norm_num [price]) q.hd q.q₂_bounds q.q₃_bounds q.hy q.heq z

end LawData

/-- The 21 positive endpoints of the nonmixed table. All graph data have
been eliminated from this hypothesis. The domain is still continuous. -/
def Endpoints : Prop :=
  ∀ t ∈ CertKernel.specs, ∀ q : LawData, q.condition (decode t)

theorem at_knot (h : Endpoints) (q : LawData) (v : Knot) (hv : v ∈ table) :
    q.condition v := by
  rw [table_eq] at hv
  simp only [List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | rfl | ⟨t,ht,rfl⟩
  · exact q.zero_flat
  · exact q.zero_ramp
  · exact h t ht q

/-- At any mass and either removal choice, the charged matrix inequality
follows from its two endpoint inequalities for the same ordered law. -/
theorem at_mass (h : Endpoints) (q : LawData) {p b r : ℝ}
    (hp : 2 ≤ p) (hq : 1 + q.M - p ≤ 1 - q.d) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hr : r = 0 ∨ r = T b) (z : Fin 8 → ℝ) (hz : ∀ j, 0 ≤ z j) (hz1 : ∑ j, z j = 1) :
    0 ≤ BinomialLaw.test p (target q.beta b r) q.d q.q₂ q.q₃
      (BinomialLaw.binLaw q.k q.m q.y) b r 0.20 (1/30) q.M (cap b r) z := by
  obtain ⟨w,g,seg,pay⟩ := table_cover hb hb' hr
  obtain ⟨flag,l,b₀,b₁,r₀,r₁,w₀,w₁,v₀,v₁,hl,hl',hb₀,hb₁,hr₀,hr₁,hbMix,hrMix,fixed,priceMix⟩ :=
    seg
  have hr1 : r ≤ 1 := by
    rcases hr with hr|hr
    · rw [hr]; norm_num
    · rw [hr]; exact (T_bounds hb).2.trans (by norm_num)
  have hH := (pay q.beta).le.trans (priceMix q.beta q.beta_bounds.1)
  have hH0 := target_nonneg q.beta_bounds.2 hb hb' hr1
  have c₀ := at_knot h q _ v₀
  have c₁ := at_knot h q _ v₁
  cases flag with
  | false =>
      obtain ⟨rfl,rfl⟩ := fixed rfl
      exact htest_of_cert_flat q.hd q.q₂_bounds q.q₃_bounds q.hy hl hl' hbMix hH hH0
        hp hq q.heq c₀ c₁ z hz hz1
  | true =>
      have fact := htest_of_cert q.hd q.q₂_bounds q.q₃_bounds q.hy hl hl' hr₀ hr₁ hb₀ hb₁
        hbMix hH hH0 hp hq q.heq c₀ c₁ z hz hz1
      rw [← hrMix] at fact
      exact fact

end Reservations.Exterior.PanelChart
