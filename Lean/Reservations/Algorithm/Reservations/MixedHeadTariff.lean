import Reservations.MixedHeadEndpoints

/-!
# The physical mixed tariff gives the prices of §5.4
The cap, bonus and removal breakpoint are checked at the actual child
mass. The bound p ≤ 2.4 follows from eligibility of the combined row.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap Exchange Trees Trees.RegionList Score
open scoped Classical
set_option maxHeartbeats 4500000
set_option maxRecDepth 4600

theorem mixed_tariff (b : ℝ) :
    (mixedPlan b Λ ρ).β = 0.516 ∧
    (mixedPlan b Λ ρ).γ = MixedChart.bonus b ∧
    (mixedPlan b Λ ρ).t = MixedChart.T b ∧
    (mixedPlan b Λ ρ).w = MixedChart.W b := by
  unfold mixedPlan rampRow Score.ramp MixedChart.bonus MixedChart.T MixedChart.W
  rw [show (0.2 : ℝ) = 0.20 by norm_num]
  split_ifs <;> exact ⟨rfl,rfl,rfl,rfl⟩

theorem combined_break {n : ℕ} {x : Vec (n+1)} (E : ℝ) (Q V : Shore (n+1)) :
    breakAt .combined E x Q V = MixedChart.T (mass x Q V) :=
  (mixed_tariff _).2.2.1

theorem mixed_price {n : ℕ} {x : Vec (n+1)} (E : ℝ) (Q V : Shore (n+1)) (r : ℝ)
    (hb : 0 ≤ mass x Q V) (hr : r = 0 ∨ r = MixedChart.T (mass x Q V)) :
    Single.payment (firstPrice .combined E x Q V) (kinkPrice .combined E x Q V)
        (breakAt .combined E x Q V) r =
      MixedChart.target 0.516 (mass x Q V) r := by
  obtain ⟨hβ,hγ,ht,hw⟩ := mixed_tariff (mass x Q V)
  rw [← MixedChart.rawPayment_eq hb hr]
  change Single.payment ((mixedPlan (mass x Q V) Λ ρ).S _) ((mixedPlan (mass x Q V) Λ ρ).K _)
    (mixedPlan (mass x Q V) Λ ρ).t r = _
  unfold Single.payment Tariff.S Tariff.K upperSlope firstSlope Score.psi
  rw [hβ,hγ,ht,hw]
  rfl

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
  (L : RegionList c x D) (hx : x ∈ subtourLP (n+1)) (ν : TreeDist n (internal x))

theorem mixed_testBin_of_endpoints (h : MixedChart.Endpoints)
    (hν : IsMaxEntropyLimit ν) {P : Shore n} (hD : castShore P ∈ D) (hP : P.Nonempty)
    (he : excess x P ≤ 0.4) (hp : 0 < ν.probEvent (InducesTreeOn P)) :
    TestBin L hx ν .combined P hp := by
  intro S hS hM r hr
  let b := mass x (castShore P)
  let a (i : Shore (n+1)) := MixedChart.cap (b i) (r i)
  let m₀ := means (Conditioned.draws P hx ν hp) (castShore P)
  let M := ∑ i ∈ S, m₀ i
  have hb (i) (hi : i ∈ S) : 0 ≤ b i ∧ b i ≤ 1 :=
    ⟨pairSum_nonneg hx.1 _ _, L.mass_le hD (hS hi)⟩
  have hr' (i) (hi : i ∈ S) : r i = 0 ∨ r i = MixedChart.T (b i) := by
    have e := hr i hi
    rw [combined_break] at e
    exact e
  have hm (i) (hi : i ∈ S) : m₀ i ≤ b i := (L.mean_interval hx hD (hS hi) ν hν hP hp).2
  have hR (i) (hi : i ∈ S) : 0 ≤ r i ∧ r i ≤ 0.275 := by
    rcases hr' i hi with h0 | ht
    · rw [h0]; norm_num
    · rw [ht]; exact MixedChart.T_bounds (hb i hi).1
  refine ⟨a,b,0.275,1/20,hR,by norm_num,by norm_num,by norm_num,by norm_num,by norm_num,
    by norm_num,hm,?_,?_⟩
  · intro i hi
    obtain ⟨hle,h1⟩ := MixedChart.cap_bounds (r i) (hb i hi).2
    exact ⟨(hb i hi).1.trans hle,(hm i hi).trans hle,h1⟩
  intro i hi d q₂ q₃ k m y hd0 hd1 h3 h32 h21 hy0 hy1 hq heq z hz hz1
  have he2 : excess x P < 2 := by linarith
  obtain ⟨hp0,hp1⟩ := p_bounds hx ν hν hP he2
  have hu : exitMean x ν P ≤ 2.4 := by
    linarith only [(attachment_interval hx ν hν P hP he2).2,he]
  have hdense : 0.8 < M := lt_of_le_of_lt (range_limit hp0 hp1).1 hM
  have hbound : 1 + M - (1-d) ≤ 4 := by
    change 1 + M - exitMean x ν P ≤ 1 - d at hq
    linarith only [hq,hp1]
  let q : PanelChart.LawData :=
    ⟨d,q₂,q₃,k,m,y,M,⟨hd0,hd1⟩,h3,h32,h21,⟨hy0,hy1⟩,heq,hdense,hbound⟩
  have key := MixedChart.at_mass h q hp0 hu hq (hb i hi).1 (hb i hi).2 (hr' i hi) z hz hz1
  rw [mixed_price (excess x P) (castShore P) i (r i) (hb i hi).1 (hr' i hi)]
  exact key

end Reservations.Exterior.Controls.Region.Stage
#print axioms Reservations.Exterior.Controls.Region.Stage.mixed_testBin_of_endpoints
