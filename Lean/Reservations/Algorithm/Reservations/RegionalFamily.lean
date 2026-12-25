import Reservations.RegionalRows
import Reservations.Compete

/-!
# Quotients for actual disjoint children
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Score Trees TSPGap Finset Exchange
open scoped Classical
set_option maxHeartbeats 2100000
set_option maxRecDepth 4096

variable {n : ℕ} {x c : Vec (n+1)} (P : Shore n)

def labels (U : Shore n) := outer (P.image Fin.castSucc) (U.image Fin.castSucc)

def share (x : Vec (n+1)) (U : Shore n) := pairSum x (U.image Fin.castSucc) (P.image Fin.castSucc)ᶜ

def lossJ (s : Stage) (z x : ℝ) :=
  (if s.mix then chargeJ .mixed z else 0)*max 0 (x-pivot)

def lossL (s : Stage) (z E : ℝ) := charge s.mix z*max 0 (E-0.31)

theorem cost_sum {s : Stage} {E : ℝ} (S : Finset (Shore n))
    (z u v : Shore n → ℝ) (hv : ∑ U ∈ S, v U ≤ E) :
    ∑ U ∈ S, costs s.mix (z U) (u U) (v U) E ≤
      s0*E+(∑ U ∈ S, fee s.mix (z U) (u U)) +
      (∑ U ∈ S, lossL s (z U) E) +
      ∑ U ∈ S, lossJ s (z U) (v U+u U/2) := by
  simp only [costs,lossL,lossJ,sum_add_distrib,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ s0 by norm_num [s0,φ])]

theorem family_price (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x)) (hν : IsMaxEntropyLimit ν) (hP : P.Nonempty)
    (he : excess x P < 2) (S : Finset (Shore n))
    (hd : ∀ U ∈ S, ∃ d : Candidate c x, d.P = P ∧ d.U = U)
    (dis : ∀ U ∈ S, ∀ V ∈ S, U ≠ V → Disjoint U V)
    {s : Stage} (a : s.allowed (excess x P)) (Y : Shore n → ℝ)
    (hu : ∀ U ∈ S, excess x U ≤ (Column.y:ℝ))
    (hy : ∀ U ∈ S, 0 ≤ Y U)
    (h : ∀ U ∈ S, 0 < share P x U →
      Payoff s.mix (s.penalty (excess x P)) (share P x U)
        (touchingGain ν P U+excess x U/2) (Y U)) :
    let p := exitMean x ν P
    let E := excess x P
    let θ := ν.probEvent (InducesTreeOn P)
    let ξ := 2+E-p
    let z := share P x
    let hp := tree_probability_pos hx ν P hP he
    let μ := fun U => (Conditioned.draws P hx ν hp).avg (fun t => (Count.total (labels P U) t:ℝ))
    (1-E/2)*((∑ U ∈ S, s.priceAt (z U))-ξ-s0*E-
        (∑ U ∈ S, fee s.mix (z U) (excess x U))-
        (∑ U ∈ S, lossJ s (z U) (touchingGain ν P U+excess x U/2))-
        (∑ U ∈ S, lossL s (z U) E)+
        (∑ U ∈ S, μ U*s.incrementAt (z U)))/p ≤
      3/4*s.multiplier E*regional p θ S μ Y := by
  intro p E θ ξ z hp μ
  have sub (U) (hU : U ∈ S) : U ⊆ P := by
    obtain ⟨d,h1,h2⟩ := hd U hU
    rw [← h1,← h2]
    exact d.sub
  have labs (U) (hU : U ∈ S) : labels P U ⊆ cutEdges (P.image Fin.castSucc) :=
    outer_in_cut (image_subset_image (sub U hU))
  have sep (U) (hU : U ∈ S) (V) (hV : V ∈ S) (ne : U ≠ V) :
      Disjoint (labels P U) (labels P V) :=
    outer_apart (image_subset_image (sub U hU))
      (by
        apply disjoint_left.mpr
        intro k l r
        obtain ⟨a,ha,rfl⟩ := mem_image.mp l
        obtain ⟨b,hb,h⟩ := mem_image.mp r
        have heq := Fin.castSucc_injective n h
        exact disjoint_left.mp (dis U hU V hV ne) ha (heq ▸ hb))
  have u (U) (hU : U ∈ S) : 0 ≤ excess x U ∧ excess x U ≤ (Column.y:ℝ) := by
    refine ⟨?_,hu U hU⟩
    obtain ⟨d,_,h2⟩ := hd U hU
    have ne : U.Nonempty := h2 ▸ d.left
    exact sub_nonneg.mpr (hx.2.2 _ (ne.image _) (fun h => last_not_mem U (h.symm ▸ mem_univ _)))
  have v (U) (hU : U ∈ S) :
      0 ≤ touchingGain ν P U ∧ 2*touchingGain ν P U ≤ excess x P := by
    obtain ⟨d,h1,h2⟩ := hd U hU
    have r : (P \ U).Nonempty := by rw [← h1,← h2]; exact d.right
    obtain ⟨l,d',_⟩ := repair_mean hx ν hν _ _ (sub U hU) r he
    exact ⟨l,by linarith only [d']⟩
  have zEq (U) (hU : U ∈ S) : lpCost (indicator (labels P U)) x = z U := by
    obtain ⟨d,h1,h2⟩ := hd U hU
    unfold z share
    rw [← h1,← h2]
    exact d.lp_indicator
  have bb (U) (hU : U ∈ S) : lpCost (indicator (labels P U)) x ≤ 1 := by
    rw [zEq U hU]
    obtain ⟨d,h1,h2⟩ := hd U hU
    unfold z share
    rw [← h1,← h2]
    exact d.exterior
  have hh := regional_price P hx ν hν hP hp he S (labels P) labs sep a
    (excess x) (touchingGain ν P) Y u v hy bb
    (fun U hU => by dsimp only; rw [zEq U hU]; exact h U hU)
  dsimp only at hh
  have ty := cost_sum (s:=s) S z (excess x) (touchingGain ν P)
    (touching_gain_sum hx ν hν P hP he S dis)
  have h0 : 0 ≤ E := sub_nonneg.mpr (hx.2.2 _ (hP.image _)
    (fun k => last_not_mem P (k.symm ▸ mem_univ _)))
  have p0 : 0 ≤ p := le_trans (by linarith only [h0] : 0 ≤ 2+E/2)
    (attachment_interval hx ν hν P hP he).1
  refine le_trans ?_ hh
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by linarith only [he])) p0
  change _ ≤ (∑ U ∈ S, s.priceAt (lpCost (indicator (labels P U)) x))-ξ-
    (∑ U ∈ S, costs s.mix (lpCost (indicator (labels P U)) x) (excess x U) (touchingGain ν P U) E)+
    (∑ U ∈ S, μ U*s.incrementAt (lpCost (indicator (labels P U)) x))
  have heq : (∑ U ∈ S, μ U*s.incrementAt (lpCost (indicator (labels P U)) x)) =
      ∑ U ∈ S, μ U*s.incrementAt (z U) :=
    sum_congr rfl (fun U hU => by rw [zEq U hU])
  rw [heq]
  rw [sum_congr rfl (fun U hU => congrArg s.priceAt (zEq U hU)),
    sum_congr rfl (fun U hU => congrArg (fun y => costs s.mix y (excess x U) (touchingGain ν P U) E)
      (zEq U hU))]
  linarith only [ty]

end Reservations.Exterior.Controls.Region.Stage
