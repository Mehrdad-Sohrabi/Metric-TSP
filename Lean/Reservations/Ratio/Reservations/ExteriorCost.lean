import Reservations.Allowance

/-!
# The exterior cost comparison with the common allowance

One may choose the strongest applicable comparison separately at each
region. The benchmark is the conditional average of child payments with
the missing-label allowance added. The allowance is paid once against
the LP mass above the region's price interval. No approximation error
is needed for the existential, exact-law result.
-/
noncomputable section
namespace Reservations.Exterior.Trees.RegionList
open Finset TSPGap RecursiveTSP.Pricing Exchange
open Reservations.Exterior.Trees.Count
open scoped Classical
set_option maxHeartbeats 1700000
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)} {lam δ : ℝ}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (hl : 0 ≤ lam)

def augmented (δ : ℝ) (μ : TreeDist n (internal x)) (P : Shore n)
    (hp : 0 < μ.probEvent (InducesTreeOn P)) (s k t : Shore (n+1) → ℝ) :=
  let Q := P.image Fin.castSucc
  let m := means (Conditioned.draws P hx μ hp) Q
  let y := fun U => (onRegion μ P hp).avg (fun S => L.credit hx hl δ S Q U (s U) (k U) (t U))
  μ.probEvent (InducesTreeOn P) / exitMean x μ P *
    ∑ U ∈ L.children Q, m U * (y U + L.allowance lam δ Q U)

/-- A comparison with the child payment table. Values include the
regional price. An untested region can always contribute zero. -/
def Row (δ : ℝ) (μ : TreeDist n (internal x)) (Q : Shore (n+1)) (z : ℝ) : Prop :=
  z ≤ 0 ∨
    ∃ P : Shore n, Q = P.image Fin.castSucc ∧ P.Nonempty ∧ excess x P < 2 ∧
    ∃ (hp : 0 < μ.probEvent (InducesTreeOn P)) (s k t : Shore (n+1) → ℝ),
      (∀ U ∈ L.children Q, 0 ≤ t U ∧ t U ≤ 1) ∧
      L.endpointTests Q (Conditioned.draws P hx μ hp) (exitMean x μ P) s k t ∧
      z ≤ L.augmented hx hl δ μ P hp s k t

theorem row_max (μ : TreeDist n (internal x)) {δ : ℝ} (Q : Shore (n+1))
    (Z : Finset ℝ) (h : ∀ z ∈ Z, L.Row hx hl δ μ Q z) :
    L.Row hx hl δ μ Q ((insert 0 Z).max' (insert_nonempty _ _)) := by
  rcases mem_insert.mp ((insert (0:ℝ) Z).max'_mem (insert_nonempty _ _)) with hz|hz
  · exact .inl hz.le
  · exact h _ hz

theorem row_pay (hD : Q ∈ D) (hs : 0 ≤ L.price Q)
    (hd : 0 ≤ δ) (hr : L.ρ ≤ 0.073) (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    {z : ℝ} (row : L.Row hx hl δ μ Q z) :
    L.Claimable hx hl μ δ Q (z - L.charge lam δ Q) := by
  rcases row with hz|⟨P,rfl,hP,he,hp,s,k,t,ht,bound,hz⟩
  · have hm : 0 ≤ L.heavyMass Q := sum_nonneg fun e _ => hx.1 e
    exact .inl (sub_nonpos.mpr (hz.trans (by unfold charge; positivity)))
  have h := L.allowance_region hx hD hl hd hr hs μ hμ hP he hp
  refine .inr ⟨P,rfl,hP,he,hp,s,k,t,ht,bound,?_⟩
  dsimp only [augmented] at hz
  simp only [mul_add,sum_add_distrib] at hz
  dsimp only [measuredCredit] at *
  linarith only [hz,h]

theorem ext_cost (hn : 2 ≤ n) (hc : IsMetric c)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : L.ρ ≤ 0.073)
    (hs : ∀ Q ∈ D, 0 ≤ L.price Q)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Shore (n+1) → ℝ) (rows : ∀ Q ∈ D, L.Row hx hl δ μ Q (z Q)) :
    TourAt c (3/2 * lpCost c x - ∑ Q ∈ D, z Q + δ*lam*L.totalHeavy/42) := by
  have h := L.benchmark_tour hx hl hn hc hd hd' μ hμ (fun Q => z Q-L.charge lam δ Q)
    (fun Q hQ => L.row_pay hx hl hQ (hs Q hQ) hd hr μ hμ (rows Q hQ))
  have eq : (∑ Q ∈ D, L.charge lam δ Q) = δ*lam*L.totalHeavy/42 := by
    rw [totalHeavy,← mul_assoc,mul_sum,sum_div]
    exact sum_congr rfl fun Q _ => by unfold charge; ring
  rw [sum_sub_distrib,eq,sub_sub_eq_add_sub] at h
  exact h.mono (by linarith)

theorem ext_target (hn : 2 ≤ n) (hc : IsMetric c)
    (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hr : L.ρ ≤ 0.073)
    (hs : ∀ Q ∈ D, 0 ≤ L.price Q)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (z : Shore (n+1) → ℝ) (rows : ∀ Q ∈ D, L.Row hx hl δ μ Q (z Q))
    (enough : (Column.margin:ℝ)*lpCost c x + δ*lam*L.totalHeavy/42 ≤ ∑ Q ∈ D, z Q) :
    DraftTour c x := by
  apply strict_of_uniform hc hx
  apply (L.ext_cost hx hl hn hc hd hd' hr hs μ hμ z rows).mono
  unfold uniform
  linarith

end Reservations.Exterior.Trees.RegionList
