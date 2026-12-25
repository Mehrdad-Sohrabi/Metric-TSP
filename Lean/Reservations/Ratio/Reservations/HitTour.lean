import Reservations.InternalScore
import Reservations.Thinning
import Reservations.MultiMean

/-!
# Exterior tours in the singleton-sublist form

The integration heights for a region now depend only on its internal
tree. One can fix this tree first and then apply the thinning bound to
each sublist of eligible children. Both terms include the exact cutoff
on the exterior count.
-/
noncomputable section
namespace Reservations.Exterior
open Finset TSPGap RecursiveTSP.Pricing Exchange
open scoped Classical
set_option maxHeartbeats 1600000

namespace Exchange.Potential
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {D R : Finset (Shore n)}
    {P : Shore n}

def removal (v : Potential n) (R : Finset (Shore n)) (P : Shore n) (t : ℝ) (U : Shore n) :=
  Trial.tail R (v.rate P U) (if t ≤ v.B P U then 2 else 1)

def integrated (v : Potential n) (R : Finset (Shore n))
    (P : Shore n) (K : Finset (Shore n)) (N : Shore n → ℕ) :=
  ∑ t ∈ v.heights P, v.width P t *
    Single.hit (K.filter fun U => t ≤ v.A P U) N (v.removal R P t)

theorem regional_hit (v : Potential n) (R : Finset (Shore n))
    (P : Shore n) (K : Finset (Shore n)) (N : Shore n → ℕ)
    (C : Shore n → Finset (Shore n)) (yes : Prop) [Decidable yes]
    (hsel : C P = K.filter fun U => yes ∧ N U = 1) :
    v.regional C R 0 P = if yes then v.integrated R P K N else 0 := by
  by_cases ok : yes
  · rw [ite_eq_left ok]
    simp only [regional,integrated,layer,Single.hit,hsel,ok,true_and]
    refine sum_congr rfl fun t ht => congrArg (v.width P t * ·) (congrArg (1 - ·) ?_)
    let M := (K.filter fun U => t ≤ v.A P U).filter fun U => N U = 1
    let S := K.filter fun U => N U = 1
    have sub : M ⊆ S := fun U h => mem_filter.mpr
      ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
    have eq : (∏ U ∈ M, v.factor R 0 P U t) = ∏ U ∈ S, v.factor R 0 P U t := by
      refine prod_subset sub fun U h hn => ?_
      have ha : ¬ t ≤ v.A P U := fun ha =>
        hn (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp h).1,ha⟩,(mem_filter.mp h).2⟩)
      simp [factor,threshold,ha,Trial.tail]
    rw [← eq]
    refine prod_congr rfl fun U hu => ?_
    have ha := (mem_filter.mp (mem_filter.mp hu).1).2
    simp [factor,count,threshold,removal,ha]
  · simp [regional,layer,hsel,ok]

end Exchange.Potential
namespace Trees.RegionList
variable {n : ℕ} {c x : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore (n+1)} {lam : ℝ}
    (L : RegionList c x D) (T : Sample n) (i j : RootLabel n)
    (hx : x ∈ subtourLP (n+1)) (hl : 0 ≤ lam)

def fullA (P U : Shore (n+1)) :=
  internalA hx hl c (L.price P) L.ρ P U (core T)

def fullB (P U : Shore (n+1)) :=
  internalB hx hl c (L.price P) L.ρ P U (core T)

def full9 (P U : Shore (n+1)) :=
  internal9 x (L.price P) L.ρ P U (core T)

def v7 := hierarchyPotential x lam (mergeLabels D) L.children (L.fullA T hx hl) (L.fullB T hx hl)
def v9 := hierarchyPotential x 0 (mergeLabels D) L.children (L.full9 T) (L.full9 T)

theorem full_match :
    (L.v7 T hx hl).Matches (sampled T i j) (firstAttachment T i) D
      (L.proposals T i j) c x := by
  let d := L.make T i j hx hl
  refine ⟨d.siblings,?_,?_,?_⟩
  · intro Q hq U hu
    apply Potential.canonical_measured
    · change 0 ≤ internalA hx hl c (L.price Q) L.ρ Q U (core T)
      rw [← (L.entry_scores T i j hx hl hq hu).1]
      exact (d.entry Q hq U hu).A_nonneg
    · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mp hu).1))
  · intro Q hq U hu
    apply Potential.canonical_measured
    · change 0 ≤ internalB hx hl c (L.price Q) L.ρ Q U (core T)
      rw [← (L.entry_scores T i j hx hl hq hu).2.1]
      exact (d.entry Q hq U hu).B_nonneg
    · exact mem_union.mpr (.inr (mem_image_of_mem _ (mem_filter.mp hu).1))
  · intro P hp U hu
    obtain ⟨a,b,_⟩ := L.entry_scores T i j hx hl hp hu
    refine ⟨d.entry P hp U hu,a.symm.le,b.symm.le,?_⟩
    intro Q hq _ _ Y hy
    rw [d.law]
    exact intensity_risk d.sites hx hl d.merge hp hu (d.own P hp U hu) hq hy (d.interval P)

include hx hl in
theorem full_nine (P) (hp : P ∈ D) :
    Earnable9 (sampled T i j) (firstAttachment T i) P (L.proposals T i j P) c x
      ((L.v9 T).regional (L.proposals T i j) ∅ 0 P) := by
  let v := L.v9 T
  let C := L.proposals T i j
  rcases (C P).eq_empty_or_nonempty with he|hne
  · left
    change v.regional C ∅ 0 P ≤ 0
    simp [Potential.regional,Potential.layer,he]
  obtain ⟨U,hu,hmax⟩ := exists_max_image (C P) (L.full9 T P) hne
  let d := (L.make T i j hx hl).entry P hp U hu
  have eq : d.nine = L.full9 T P U := (L.entry_scores T i j hx hl hp hu).2.2
  refine .inr ⟨U,hu,d.toBid,?_⟩
  change v.regional C ∅ 0 P ≤ d.nine
  rw [eq]
  refine v.current_bound P 0 (by simp) _ ?_ ?_
  · apply Potential.canonical_measured
    · rw [← eq,Bid.nine]
      exact mul_nonneg (by norm_num) (le_max_left _ _)
    · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mp hu).1))
  · intro Y hy
    simp [Potential.value,Exchange.count]; exact hmax Y hy

def integrand (δ : ℝ) (P : Shore (n+1)) (N : Shore (n+1) → ℕ) :=
  (1-δ) * ((L.v9 T).integrated ∅ P (L.children P) N / 9) +
    δ * ((L.v7 T hx hl).integrated D P (L.children P) N / 7)

def localSaving (δ : ℝ) (P : Shore (n+1)) :=
  if InducesTreeOn P (firstAttachment T i) ∧
      Exchange.count (sampled T i j) (cutEdges P) ≤ 21 then
    L.integrand T hx hl δ P (fun U => Exchange.count (sampled T i j) (outer P U))
  else 0

theorem exact_integral (δ : ℝ) (P : Shore (n+1)) :
    L.localSaving T i j hx hl δ P =
      (1-δ)*((L.v9 T).regional (L.proposals T i j) ∅ 0 P / 9) +
      δ*((L.v7 T hx hl).regional (L.proposals T i j) D 0 P / 7) := by
  let N := fun U => Exchange.count (sampled T i j) (outer P U)
  let yes := InducesTreeOn P (firstAttachment T i) ∧
    Exchange.count (sampled T i j) (cutEdges P) ≤ 21
  have sel : L.proposals T i j P = (L.children P).filter fun U => yes ∧ N U = 1 := by
    simp only [proposals,yes,N,and_assoc]
  rw [(L.v9 T).regional_hit ∅ P (L.children P) N (L.proposals T i j) yes sel,(L.v7 T hx hl).regional_hit D P (L.children P) N (L.proposals T i j) yes sel]
  change (if yes then L.integrand T hx hl δ P N else 0) = _
  by_cases h : yes <;> simp [h,integrand]

theorem hit_tour (hn : 2 ≤ n) (hc : IsMetric c)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) :
    TourAt c (sampleCost c T i j + lpCost c x/2 -
      ∑ P ∈ D, L.localSaving T i j hx hl δ P) := by
  let v := L.v7 T hx hl
  let C := L.proposals T i j
  let z := (L.v9 T).regional C ∅ 0
  have h := v.combined (L.sites T i j) (L.full_match T i j hx hl) z
    (L.full_nine T i j hx hl) hd hd' (by omega) hc hx
    (sampled_connected T i j) (sampled_loopless T i j)
  simp_rw [L.exact_integral T i j hx hl δ]
  rw [sum_add_distrib,← mul_sum,← mul_sum,← sum_div,← sum_div,← sampled_cost]
  exact h

theorem hit_mean (hn : 2 ≤ n) (hc : IsMetric c)
    {δ : ℝ} (hd : 0 ≤ δ) (hd' : δ ≤ 1) (μ : TreeDist n (internal x)) :
    TourAt c (3/2*lpCost c x -
      ∑ P ∈ D, splitMean hx (asLaw μ) (fun T i j => L.localSaving T i j hx hl δ P)) :=
  simultaneous_mean hx μ D (fun P T i j => L.localSaving T i j hx hl δ P)
    (fun T i j => L.hit_tour T i j hx hl hn hc hd hd')

end Trees.RegionList
end Reservations.Exterior
