import Reservations.EndpointLaws
import Reservations.TestWiring

/-!
# Identifying the physical tariff with the nonmixed table

The scalar interpolation theorem is applied at the reduced exit mean.
The actual excess gives a penalty at least as large as the reduced one.
-/

noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap Exchange Trees Trees.RegionList Score
open scoped Classical
set_option maxHeartbeats 2200000
set_option maxRecDepth 4000

/-- The three tariff fields used by the matrix test are exactly the table fields. -/
theorem nonmixed_fields (b β : ℝ) :
    (plainPlan b Λ ρ β).γ = PanelChart.bonus b ∧
    (plainPlan b Λ ρ β).t = PanelChart.T b ∧
    (plainPlan b Λ ρ β).w = PanelChart.W b := by
  obtain ⟨_,hγ,ht,hw⟩ := Score.plain_fields b Λ ρ β
  rw [hγ,ht,hw]
  unfold plainPlan rampRow Score.ramp PanelChart.bonus PanelChart.T PanelChart.W
  rw [show (0.2 : ℝ) = 0.20 by norm_num, show (0.3 : ℝ) = 0.30 by norm_num, show (0.4 : ℝ) = 0.40 by norm_num,
    show (0.5 : ℝ) = 0.50 by norm_num]
  split_ifs <;> first | (exact ⟨rfl,rfl,rfl⟩) | (exfalso; linarith)

theorem plainPrice_target {b r : ℝ} (β : ℝ) (hb : 0 ≤ b)
    (hr : r = 0 ∨ r = PanelChart.T b) :
    plainPrice β b r = PanelChart.target β b r := by
  have hβ := (Score.plain_fields b Λ ρ β).1
  obtain ⟨hγ,ht,hw⟩ := nonmixed_fields b β
  rw [← PanelChart.rawPayment_eq hb hr]
  unfold plainPrice Single.payment Tariff.S Tariff.K upperSlope firstSlope Score.psi
  rw [hβ,hγ,ht,hw]
  rfl

theorem nonmixed_break {n : ℕ} {x : Vec (n+1)} (E : ℝ) (Q V : Shore (n+1)) :
    breakAt (nonmixed E) E x Q V = PanelChart.T (mass x Q V) := by
  have hmix : (nonmixed E).mix = false := by
    unfold nonmixed; split_ifs <;> rfl
  unfold breakAt menu
  rw [hmix]
  exact (nonmixed_fields _ _).2.1

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
  (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

/-- Every nonmixed region passes the dense-test matrix comparison given
the scalar inequalities at the listed positive endpoints. -/
theorem testBin_of_endpoints (h : PanelChart.Endpoints)
    (hν : IsMaxEntropyLimit ν) {P : Shore n} (hD : castShore P ∈ D) (hP : P.Nonempty)
    (he : excess x P < 2) (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    TestBin L hx ν (nonmixed (excess x P)) P hp := by
  intro S hS hM r hr
  let b := mass x (castShore P)
  let a (i : Shore (n+1)) := PanelChart.cap (b i) (r i)
  let m₀ := means (Conditioned.draws P hx ν hp) (castShore P)
  let M := ∑ i ∈ S, m₀ i
  have hb (i) (hi : i ∈ S) : 0 ≤ b i ∧ b i ≤ 1 :=
    ⟨pairSum_nonneg hx.1 _ _, L.mass_le hD (hS hi)⟩
  have hr' (i) (hi : i ∈ S) : r i = 0 ∨ r i = PanelChart.T (b i) := by
    have e := hr i hi
    rw [nonmixed_break] at e
    exact e
  have hm (i) (hi : i ∈ S) : m₀ i ≤ b i := (L.mean_interval hx hD (hS hi) ν hν hP hp).2
  have hR (i) (hi : i ∈ S) : 0 ≤ r i ∧ r i ≤ 0.20 := by
    rcases hr' i hi with h0 | ht
    · rw [h0]; norm_num
    · rw [ht]; exact PanelChart.T_bounds (hb i hi).1
  refine ⟨a,b,0.20,1/30,hR,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,hm,?_,?_⟩
  · intro i hi
    obtain ⟨hle,h1⟩ := PanelChart.cap_bounds (r i) (hb i hi).2
    exact ⟨(hb i hi).1.trans hle,(hm i hi).trans hle,h1⟩
  intro i hi d q₂ q₃ k m y hd0 hd1 h3 h32 h21 hy0 hy1 hq heq z hz hz1
  obtain ⟨hp0,hp1⟩ := p_bounds hx ν hν hP he
  have hdense : 0.8 < M := lt_of_le_of_lt (range_limit hp0 hp1).1 hM
  have hbound : 1 + M - (1-d) ≤ 4 := by
    change 1 + M - exitMean x ν P ≤ 1 - d at hq
    linarith only [hq,hp1]
  let q : PanelChart.LawData :=
    ⟨d,q₂,q₃,k,m,y,M,⟨hd0,hd1⟩,h3,h32,h21,⟨hy0,hy1⟩,heq,hdense,hbound⟩
  have hp₀ : q.reduced ≤ exitMean x ν P := Compose.p0_le hp0 hq
  have hr1 : r i ≤ 1 := (hR i hi).2.trans (by norm_num)
  have key := PanelChart.at_mass h q hp0 hq (hb i hi).1 (hb i hi).2 (hr' i hi) z hz hz1
  rw [← plainPrice_target q.beta (hb i hi).1 (hr' i hi)] at key
  exact key.trans (test_beta hx ν hν hP he hp₀ (castShore P) i hr1 (hb i hi).1 q.M_nonneg z)

end Reservations.Exterior.Controls.Region.Stage
