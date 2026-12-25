import Reservations.Sharing
import Reservations.ExteriorTour
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A singleton endpoint that needs no panel certificate

This alternate estimate optimizes the integer denominator separately
at every child. Its coefficients use just the LP exterior masses and
the total exterior mass of the other candidates. The estimate applies
to every region with excess below two.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1300000

namespace Single
private theorem denominator (b u : ℝ) :
    ∃ k : ℕ, k ∈ Icc 1 9 ∧ ∀ j ∈ Icc 1 9, share b u j ≤ share b u k :=
  exists_max_image (Icc 1 9) (share b u) ⟨1,by simp⟩

def denom (b u : ℝ) := (denominator b u).choose

def fraction (b u : ℝ) := share b u (denom b u)

theorem denom_pos (b u : ℝ) : 1 ≤ denom b u :=
  (mem_Icc.mp (denominator b u).choose_spec.1).1

theorem fraction_ge {b u : ℝ} {k : ℕ} (h : k ∈ Icc 1 9) :
    share b u k ≤ fraction b u := (denominator b u).choose_spec.2 k h

theorem fraction_floor {b u : ℝ} (hb : b ≤ 1) (hu : u ≤ 4) : 0.03 ≤ fraction b u := by
  have he : 1/3 ≤ Real.exp (-b) := by
    rw [Real.exp_neg,← one_div,div_le_div_iff₀ (by norm_num) (Real.exp_pos _)]
    linarith only [Real.exp_le_exp.mpr hb, Real.exp_one_lt_three]
  refine le_trans ?_ (fraction_ge (k := 8) (by decide))
  have h := mul_le_mul_of_nonneg_left hu
    (show 0 ≤ (Real.exp (-b)+1)/2 by positivity)
  norm_num [share]
  linarith only [he,h]

end Single

namespace Trees.RegionList
open Reservations.Exterior.Trees.Count
open Conditioned
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P : Shore n} {Q U : Shore (n+1)}
    (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))

def mass (x : Vec (n+1)) (Q U : Shore (n+1)) := pairSum x U Qᶜ

def rest (Q U : Shore (n+1)) :=
  min 4 (∑ V ∈ (L.children Q).erase U, mass x Q V)

def coeff (Q U : Shore (n+1)) :=
  Single.fraction (mass x Q U) (L.rest Q U)

theorem mass_le (hq : Q ∈ D) (hu : U ∈ L.children Q) :
    mass x Q U ≤ 1 := by
  obtain ⟨d,rfl,rfl,_,_⟩ := L.checked Q hq U hu
  exact d.exterior

theorem mass_eq (hq : Q ∈ D) (hu : U ∈ L.children Q) :
    lpCost (indicator (outer Q U)) x = mass x Q U := by
  obtain ⟨d,rfl,rfl,_,_⟩ := L.checked Q hq U hu
  exact d.lp_indicator

theorem coeff_pos (hq : Q ∈ D) (hu : U ∈ L.children Q) : 0.03 ≤ L.coeff Q U :=
  Single.fraction_floor (L.mass_le hq hu) (min_le_left _ _)

theorem mean_interval (hD : P.image Fin.castSucc ∈ D)
    (hu : U ∈ L.children (P.image Fin.castSucc))
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let m := means (draws P hx μ hp) Q U
    max 0 (mass x Q U - excess x P/2) ≤ m ∧ m ≤ mass x Q U := by
  let Q := P.image Fin.castSucc
  let Z := outer Q U
  let q := draws P hx μ hp
  have hz := outer_in_cut (L.child_sub hD hu)
  have le := decrease P hx μ hμ hP hp hz
  have eq := change_of_mean P hx μ hp Z
  have hid : lpCost (indicator Z) x = mass x Q U := L.mass_eq hD hu
  rw [hid] at eq
  refine ⟨max_le ?_ ?_,le.trans_eq hid⟩
  · exact sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
  · obtain ⟨_,hd,_,ht⟩ := conditional_shift hx μ hμ P hP hp
    have sub : lifted Z ⊆ (internalEdges P)ᶜ := by
      intro e he
      exact mem_compl.mpr fun hi => away_cut P hz e he (mem_internalEdges.mp hi).2
    have sumle := (sum_le_sum_of_subset_of_nonneg sub
      (f := fun e => edgeMean μ e - conditionalEdge μ P e)
      (fun e he _ => sub_nonneg.mpr (hd e (mem_compl.mp he)))).trans_eq ht
    exact le_trans (sub_le_sub_left sumle _) eq.symm.le

include hx in
theorem p_bounds (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) : 2 ≤ exitMean x μ P ∧ exitMean x μ P ≤ 4 := by
  have hc := hx.2.2 (P.image Fin.castSucc) (hP.image _)
    (fun h => last_not_mem P (h.symm ▸ mem_univ _))
  have hm := attachment_interval hx μ hμ P hP he
  unfold excess at hm he
  constructor <;> linarith


theorem mean_sum (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hp : 0 < μ.probEvent (InducesTreeOn P))
    {S : Finset (Shore (n+1))} (sub : S ⊆ L.children (P.image Fin.castSucc)) :
    let Q := P.image Fin.castSucc
    let q := draws P hx μ hp
    (∑ U ∈ S, means q Q U) ≤ exitMean x μ P := by
  let Q := P.image Fin.castSucc
  let q := draws P hx μ hp
  change (∑ U ∈ S, q.avg (fun z => (exits Q z U : ℝ))) ≤ _
  rw [← q.avg_sum S (fun U z => (exits Q z U : ℝ)),← cut_total P hx μ hp]
  refine q.avg_mono fun z => ?_
  rw [← Nat.cast_sum]
  exact Nat.cast_le.mpr (sum_outer_count (sampled z.1.1 z.1.2 z.2) S id Q
    (fun U hu => L.child_sub hD (sub hu))
    (fun U hu V hv => L.siblings Q hD U (sub hu) V (sub hv)))

theorem share_endpoints (hD : P.image Fin.castSucc ∈ D)
    (μ : TreeDist n (internal x)) (hμ : IsMaxEntropyLimit μ)
    (hP : P.Nonempty) (he : excess x P < 2) (hp : 0 < μ.probEvent (InducesTreeOn P)) :
    let Q := P.image Fin.castSucc
    let p := exitMean x μ P
    L.endpointTests Q (draws P hx μ hp) p (fun U => p * L.coeff Q U)
      (fun _ => 0) (fun _ => 0) := by
  let Q := P.image Fin.castSucc
  let p := exitMean x μ P
  let q := draws P hx μ hp
  let m := means q Q
  let b := mass x Q
  let u := L.rest Q
  let k := fun U => Single.denom (b U) (u U)
  have hp4 : 2 ≤ p ∧ p ≤ 4 := p_bounds hx μ hμ hP he
  dsimp only
  intro S sub r hr
  have zero (i) (hi : i ∈ S) : r i = 0 := (hr i hi).elim id id
  have rest_bound (i) (_ : i ∈ S) : ∑ j ∈ S.erase i, m j ≤ u i := by
    have sub' : S.erase i ⊆ L.children Q := (erase_subset i S).trans sub
    refine le_min ((L.mean_sum hx hD μ hp sub').trans hp4.2) ?_
    have hb (j) (hj : j ∈ L.children Q) : m j ≤ b j :=
      (L.mean_interval hx hD hj μ hμ hP hp).2
    apply le_trans (sum_le_sum fun j hj => hb j (sub' hj))
    refine sum_le_sum_of_subset_of_nonneg (erase_subset_erase i sub) fun j hj _ => ?_
    have pos : 0 ≤ m j := sum_nonneg fun z _ => mul_nonneg (q.nonneg _) (Nat.cast_nonneg _)
    exact pos.trans (hb j (mem_of_mem_erase hj))
  have core := Single.graph_share P hx μ hμ hP hp S (outer Q)
    (fun i hi => outer_in_cut (L.child_sub hD (sub hi)))
    (fun i hi j hj ne => outer_apart (L.child_sub hD (sub hi))
      (L.siblings Q hD i (sub hi) j (sub hj) ne))
    b u k (fun _ _ => Single.denom_pos _ _)
    (fun i hi => (L.mean_interval hx hD (sub hi) μ hμ hP hp).2)
    (fun _ hi => L.mass_le hD (sub hi)) rest_bound (fun _ _ => min_le_left _ _)
  have heq (z : Triple n) : Single.hit S (exits Q z) r = Single.hit S (exits Q z) (fun _ => 0) := by
    unfold Single.hit
    exact congrArg (1 - ·) (prod_congr rfl (fun i hi => zero i (mem_filter.mp hi).1))
  have h := mul_le_mul_of_nonneg_left core (show 0 ≤ p by linarith)
  refine le_trans ?_ (le_trans h ?_)
  · rw [mul_sum]
    exact sum_le_sum fun i hi => by
      change m i * Single.payment (p*L.coeff Q i) 0 0 (r i) ≤ p * (m i * L.coeff Q i)
      rw [zero _ hi,Single.payment]; linarith
  · exact le_of_eq (congrArg (p * ·) (congrArg q.avg (funext heq).symm))

end Trees.RegionList
end Reservations.Exterior
