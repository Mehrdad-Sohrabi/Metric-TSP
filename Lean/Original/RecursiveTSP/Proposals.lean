import RecursiveTSP.Repairs
import RecursiveTSP.RegionTree

/-!
# From actual tested regions to simultaneous exterior plans
The only graph data here are a parent, its eligible children, the price
floor and availability of cheap links after removing a child. The
conditional counts are those of the sampled tree.
-/

noncomputable section
namespace RecursiveTSP.RegionScore
open TSPGap Finset

variable {n : ℕ} {c x y : Sym2 (Fin n) → ℝ} {μ : TreeDist n y}
  {H : LaminarTree n} {T : Labels n}

structure ProposalRegion (c x y : Sym2 (Fin n) → ℝ) (μ : TreeDist n y) (H : LaminarTree n) where
  P : Shore n
  s : ℝ
  m : ℕ
  U : Fin m → Shore n
  test : Tested μ P
  hs : 0 ≤ s
  child : ∀ i, H.Child (U i) P
  eligible : ∀ i, Child y P (U i)
  apart : Pairwise fun i j => Disjoint (U i) (U j)
  agree : ∀ i, pairSum y (U i) Pᶜ = pairSum x (U i) Pᶜ
  low : ∀ i, ∀ e ∈ cutEdges (U i), e ∉ cutEdges P → s ≤ c e
  available : ∀ i S, ¬(NoSplit (U i) S ∧ NoSplit (P \ U i) S) →
    ∃ e ∈ cutEdges S, Repairs.internal P e ∧ e ∉ cutEdges (U i) ∧ c e ≤ 1.0046 * s

namespace ProposalRegion
variable (a : ProposalRegion c x y μ H)

def q := eventInt μ.prob (InducesTreeOn a.P) (realized y a.P a.U)

private theorem outer_eq {P U : Shore n} (hs : U ⊆ P) :
    cutEdges U ∩ cutEdges P = outer P U := by
  ext e
  rw [mem_inter]
  constructor
  · rintro ⟨hu,hp⟩
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_cutEdges_iff''.mp hu
    have h : v ∉ P := fun h => (Repairs.cross P u v).mp hp (iff_of_true (hs hu') h)
    exact mem_filter.mpr ⟨mem_univ _,u,hu',v,mem_compl.mpr h,rfl⟩
  · intro h
    refine ⟨?_,outer_cut hs h⟩
    obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp h
    exact mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr (fun h => mem_compl.mp hv (hs h)),rfl⟩

private theorem inner_eq (d : Site c x T H) : d.links = T ∩ inner d.P d.U := by
  ext e
  rw [Site.links,mem_filter,mem_inter]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨hu,hp⟩
    obtain ⟨u,hu',v,hv,rfl⟩ := mem_cutEdges_iff''.mp hu
    have h : v ∈ d.P :=
      (not_not.mp (mt (Repairs.cross d.P u v).mpr hp)).mp (d.child.lt.1 hu')
    exact mem_filter.mpr ⟨mem_univ _,u,hu',v,mem_sdiff.mpr ⟨h,mem_compl.mp hv⟩,rfl⟩
  · intro h
    obtain ⟨_,u,hu,v,hv,rfl⟩ := mem_filter.mp h
    exact ⟨mem_cutEdges_iff''.mpr ⟨_,hu,_,mem_compl.mpr (mem_sdiff.mp hv).2,rfl⟩,
      fun hp => (Repairs.cross _ _ _).mp hp (iff_of_true (d.child.lt.1 hu) (mem_sdiff.mp hv).1)⟩

private theorem tree_connects {P : Shore n} (h : InducesTreeOn P T) (S : Shore n)
    (hs : ¬NoSplit P S) : ∃ e ∈ T, Repairs.internal P e ∧ e ∈ cutEdges S := by
  have hd : ∃ u ∈ P, ∃ v ∈ P, u ∈ S ∧ v ∉ S := by
    by_contra hn
    apply hs
    intro u hu v hv
    exact ⟨fun h => Classical.byContradiction (fun hh => hn ⟨u,hu,v,hv,h,hh⟩),
      fun h => Classical.byContradiction (fun hh => hn ⟨v,hv,u,hu,h,hh⟩)⟩
  obtain ⟨u,hu,v,hv,ha,hb⟩ := hd
  obtain ⟨path⟩ := h.2.2 u hu v hv
  obtain ⟨d,-,h1,h2⟩ := path.exists_boundary_dart {z | z ∈ S} ha hb
  have he : s(d.fst,d.snd) ∈ insidePart P T := d.adj.1
  exact ⟨_,(mem_insidePart.mp he).1,(mem_insidePart.mp he).2,
    mem_cutEdges_iff''.mpr ⟨_,h1,_,mem_compl.mpr h2,rfl⟩⟩

private theorem weight (i : Fin a.m) :
    (∑ e ∈ cutEdges (a.U i) ∩ cutEdges a.P, x e) = pairSum y (a.U i) a.Pᶜ := by
  rw [outer_eq (a.eligible i).sub,a.agree]
  exact sum_betweenEdges x (disjoint_left.mpr fun _ hu hp =>
    mem_compl.mp hp ((a.eligible i).sub hu))

open Classical in
def value (T : Labels n) :=
  if InducesTreeOn a.P T then realized y a.P a.U T else 0

theorem value_nonneg (T : Labels n) : 0 ≤ a.value T := by
  unfold value
  split
  · exact credit_nonneg (fun i => a.test.candidate (a.eligible i)) T
  · exact le_rfl

theorem value_expect : μ.expect a.value = a.q := by
  unfold TreeDist.expect q eventInt value
  exact sum_congr rfl fun T _ => by split_ifs <;> simp

/-- A positive realized score yields an actual graph proposal. -/
theorem choose_site (ht : 0 < a.value T) :
    ∃ d : Site c x T H, d.P = a.P ∧
      a.s * a.value T ≤ d.s * ((1 - ∑ e ∈ cutEdges d.U ∩ cutEdges d.P, x e) / 8 -
        0.0046 * ((d.links.card : ℝ) - 1) / 2) := by
  have h : InducesTreeOn a.P T := by
    by_contra hn
    simp [value,hn] at ht
  have hv : a.value T = realized y a.P a.U T := ite_eq_left h
  rw [hv] at ht
  obtain ⟨i,hi,hm⟩ := select_realized a.test a.eligible a.apart T ht
  let d : Site c x T H := {
    P := a.P
    U := a.U i
    s := a.s
    child := a.child i
    floor := a.hs
    low := a.low i
    ext := by rw [a.weight]; exact (a.eligible i).exterior
    sole := by rw [outer_eq (a.eligible i).sub, filter_mem_eq_inter]; exact hi
    tree := tree_connects h
    available := a.available i
  }
  refine ⟨d,rfl,?_⟩
  rw [inner_eq d, hv]
  change _ ≤ a.s * ((1 - ∑ e ∈ cutEdges (a.U i) ∩ cutEdges a.P, x e) / 8 -
      0.0046 * ((count (inner a.P (a.U i)) T : ℝ) - 1) / 2)
  rw [a.weight]
  apply mul_le_mul_of_nonneg_left _ a.hs
  exact (le_max_iff.mp hm).resolve_right ht.not_ge

variable {ι : Type} [Fintype ι] (A : ι → ProposalRegion c x y μ H)

theorem plan_for_tree (hu : Function.Injective (fun i => (A i).P)) (T : Labels n) :
    ∃ p : ExteriorPlan c x T, (∑ i, (A i).s * (A i).value T) ≤ p.score := by
  classical
  let F := univ.filter fun i => 0 < (A i).value T
  let e := (Fintype.equivFin (↥F)).symm
  choose d hd hs using fun j => (A (e j).val).choose_site
    (T := T) (mem_filter.mp (e j).property).2
  have hinj : Function.Injective (fun j => (d j).P) := by
    intro i j h
    apply e.injective
    apply Subtype.ext
    apply hu
    exact (hd i).symm.trans (h.trans (hd j))
  obtain ⟨p,hp⟩ := Site.build d hinj
  refine ⟨p,?_⟩
  let f := fun i => (A i).s * (A i).value T
  have hsum : ∑ i, f i = ∑ j, f (e j).val := by
    rw [e.sum_comp (fun j => f j.val), ← sum_subtype F (p := fun i => i ∈ F) (fun i => Iff.rfl)]
    exact (sum_filter_of_ne (fun i _ h => lt_of_le_of_ne ((A i).value_nonneg T)
      (fun he => h (by simp [f, ← he])))).symm
  rw [hp]
  exact hsum.le.trans (sum_le_sum fun j _ => hs j)

/-- The same plans produce the weighted sum of the tested-region
expected gains. No independence between regions is required. -/
theorem plans (hu : Function.Injective (fun i => (A i).P)) :
    ∃ p : ∀ T, μ.prob T ≠ 0 → ExteriorPlan c x T,
      (∑ i, (A i).s * (A i).q) ≤ ExteriorPlan.meanScore μ p := by
  choose p hp using plan_for_tree A hu
  refine ⟨fun T _ => p T,?_⟩
  have total : (∑ i, (A i).s * (A i).q) =
      μ.expect (fun T => ∑ i, (A i).s * (A i).value T) := by
    simp_rw [← value_expect]
    unfold TreeDist.expect
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun T _ => sum_congr rfl fun i _ => mul_left_comm _ _ _
  rw [total]
  refine sum_le_sum fun T _ => ?_
  by_cases ht : μ.prob T = 0
  · simp [ht]
  · simp only [dite_eq_left ht]
    exact mul_le_mul_of_nonneg_left (hp T) (μ.prob_nonneg T)

end ProposalRegion
end RecursiveTSP.RegionScore

