import Reservations.PathRecovery
import Reservations.PathTree

/-!
# The path score with a designated soft end
At a doubly selected soft edge only the designated endpoint loses a
target. Its repair bill increases by at most μ times the lost mass,
plus the extra bonus only if the cheapest target itself was lost.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1500000

theorem save_basic {s a w cost charge rep m extra : ℝ}
    (hw : 0 ≤ w ∧ w ≤ 1) (hcharge : 0 ≤ charge)
    (hcost : s*(1+a) ≤ cost+charge)
    (hr : 0 ≤ rep) (hr' : rep ≤ cost) (hμ : rep ≤ s*μ)
    (he : 0 ≤ extra) (hm : m ≤ 1-w+extra) :
    s*((1+a)*w-μ*extra) ≤ (cost - rep*m) + charge := by
  have h1 := mul_le_mul_of_nonneg_left hcost hw.1
  have h2 := mul_le_mul_of_nonneg_left (hr'.trans (le_add_of_nonneg_right hcharge))
    (sub_nonneg.mpr hw.2)
  have h3 := mul_le_mul_of_nonneg_right hμ he
  have h4 := mul_le_mul_of_nonneg_left hm hr
  linarith only [h1,h2,h3,h4]

theorem save_bonus {s a w b cost charge rep m extra : ℝ}
    (hw : w ≤ 1) (hcost : s*(1+a) ≤ cost+charge)
    (hr : 0 ≤ rep) (hμ : rep ≤ s*μ) (hc : rep ≤ s*(1+a-b))
    (he : 0 ≤ extra) (hm : m ≤ 1-w+extra) :
    s*(test w a b-μ*extra) ≤ (cost - rep*m) + charge := by
  have h₁ := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hw)
  have h₂ := mul_le_mul_of_nonneg_right hμ he
  have h₃ := mul_le_mul_of_nonneg_left hm hr
  unfold test bonus
  linarith only [hcost,h₁,h₂,h₃]

variable {n : ℕ} {P : Problem} {L : Layout P} {B : Line L n} {g : Geometry P}
  {s : ℝ} {c x : Vec n} {A : Finset ℕ} {i : P.Vertex}

def both (A : Finset ℕ) (e : P.Soft) := e.val.1 ∈ A ∧ e.val.2 ∈ A

def fee (P : Problem) (e : P.Soft) := P.penalty e.val.1 e.val.2

def activeFee (g : Geometry P) (A : Finset ℕ) (i : P.Vertex) :=
  ∑ e : P.Soft, if both A e ∧ g.owner e = i then P.fee e else 0

def forbidden (B : Line L n) (x : Vec n) (i : ℕ) (D : Finset ℕ) :=
  ∑ e ∈ cutEdges (B.cell i) \ B.linksTo i D, x e

/-- Price hypotheses are on the original targets only, prior to
choosing witnesses. All charges use the original metric currency. -/
structure Prices (B : Line L n) (g : Geometry P) (s : ℝ) (c x : Vec n) where
  positive : 0 < s
  tracking : P.Vertex → ℝ
  nonneg : ∀ i, 0 ≤ tracking i
  tracked : ∀ i, s*(1+g.post i) ≤ c (B.reserve i.val) + tracking i
  excluded : ∀ i, forbidden B x i.val (L.targets i.val) ≤ 1-g.w i
  successor : ∀ i : P.Vertex, ∃ e ∈ betweenEdges (B.cell i.val) (B.cell (L.next i.val)), c e ≤ s*μ
  owner_eq : g.owner = L.owner
  pair_mass : ∀ e, g.mass e = pairSum x (B.cell (g.owner e).val) (B.cell (L.other e))
  paid : ∀ e, μ*g.mass e ≤ P.fee e
  cheapest : ∀ i, 0 < g.gain i →
    ∃ j ∈ L.targets i.val, (∃ e ∈ betweenEdges (B.cell i.val) (B.cell j),
      c e ≤ s*(1+g.post i-g.gain i)) ∧
      ∀ d, g.owner d = i → L.other d = j → μ*g.mass d + g.E i ≤ P.fee d

namespace Prices
variable (H : Prices B g s c x)

theorem both_iff (e : P.Soft) :
    both A e ↔ (L.owner e).val ∈ A ∧ L.other e ∈ A := by
  have hh := (L.owned e).1
  have he : ordered e.val.1 e.val.2 = e.val := by
    have hl := (L.incident e).2.2.1.le
    rw [ordered,min_eq_left hl, max_eq_right hl]
  rcases Layout.order_eq (he.trans hh) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [both,h₁,h₂]
  · rw [both,h₁,h₂,and_comm]

theorem penalty_nn (P : Problem) (e : P.Soft) : 0 ≤ P.fee e := by
  obtain ⟨ha,hb⟩ := mem_product.mp (mem_filter.mp e.property).1
  exact P.penalty_nn _ ha _ hb

theorem fee_nn (g : Geometry P) (A) (i) : 0 ≤ activeFee g A i :=
  sum_nonneg fun e _ => by split; exact penalty_nn _ _; exact le_rfl

theorem fee_paid (e : P.Soft) (h : both A e) (hi : g.owner e = i) :
    P.fee e ≤ activeFee g A i := by
  have h' := single_le_sum (f := fun d : P.Soft =>
    if both A d ∧ g.owner d = i then P.fee d else 0)
    (fun d _ => by split; exact penalty_nn _ _; exact le_rfl) (mem_univ e)
  rw [ite_eq_left (And.intro h hi)] at h'
  exact h'

include H in
theorem lost (hi : i.val ∈ A) {j : ℕ} (hj : j ∈ L.targets i.val) (hn : j ∉ L.usable A i.val) :
    ∃ d, both A d ∧ g.owner d = i ∧ L.other d = j := by
  have hh : j ∈ A ∧ L.isOwner i.val j := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hj,h⟩)
  obtain ⟨hj,d,hd,he⟩ := hh
  exact ⟨d,(both_iff (L := L) d).mpr ⟨hd.symm ▸ hi,he.symm ▸ hj⟩,
    by rw [H.owner_eq]; exact Subtype.ext hd,he⟩

include H in
theorem risk (hx : x ∈ subtourLP n) (hi : i.val ∈ A) :
    ∃ z, 0 ≤ z ∧ μ*z ≤ activeFee g A i ∧
      forbidden B x i.val (L.usable A i.val) ≤ 1-g.w i+z ∧
      ∀ d, both A d → g.owner d = i → g.mass d = z := by
  by_cases hd : ∃ d, both A d ∧ g.owner d = i
  · obtain ⟨d,hd,hi'⟩ := hd
    have hnn : 0 ≤ g.mass d := by rw [H.pair_mass]; exact pairSum_nonneg hx.1 _ _
    have he : i.val ≠ L.other d := by
      have h := (L.owned d).2.1
      rw [← H.owner_eq,hi'] at h
      have ho := L.points _ i.property _ h
      omega
    refine ⟨g.mass d,hnn,(H.paid d).trans (fee_paid d hd hi'),?_,
      fun e _ he => congrArg g.mass (g.distinct (he.trans hi'.symm))⟩
    let F := cutEdges (B.cell i.val) \ B.linksTo i.val (L.targets i.val)
    let E := betweenEdges (B.cell i.val) (B.cell (L.other d))
    have hsub : cutEdges (B.cell i.val) \ B.linksTo i.val (L.usable A i.val) ⊆ F ∪ E := by
      intro e he'
      obtain ⟨hh,hn⟩ := mem_sdiff.mp he'
      by_cases hmem : e ∈ B.linksTo i.val (L.targets i.val)
      · obtain ⟨j,hj,he⟩ := B.at_target.mp hmem
        have h' : j ∉ L.usable A i.val := fun h => hn (B.at_target.mpr ⟨j,h,he⟩)
        obtain ⟨d',_,h₁,h₂⟩ := H.lost hi hj h'
        have h₃ := g.distinct (h₁.trans hi'.symm)
        subst d'
        exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,by rw [h₂]; exact he⟩))
      · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨hh,hmem⟩))
    refine (Bands.Schedules.mass_sub hx hsub).trans ((Bands.Schedules.union_mass hx _ _).trans
      (add_le_add (H.excluded i) ?_))
    rw [H.pair_mass,hi']
    exact (sum_betweenEdges x (B.disjoint _ _ he)).le
  · have hh : L.usable A i.val = L.targets i.val := by
      apply Subset.antisymm (filter_subset _ _)
      intro j hj
      by_contra hn
      obtain ⟨d,ha,hb,_⟩ := H.lost hi hj hn
      exact hd ⟨d,ha,hb⟩
    refine ⟨0,le_rfl,by rw [mul_zero]; exact fee_nn _ _ _,?_,fun d ha hb => (hd ⟨d,ha,hb⟩).elim⟩
    rw [hh,add_zero]
    exact H.excluded i

include H in
theorem local_score (hc : IsMetric c) (hx : x ∈ subtourLP n) (h : P.stable A) (hi : i.val ∈ A) :
    s * (P.weight i.val - activeFee g A i) ≤
      (B.strings h).saving c x i.val + H.tracking i := by
  obtain ⟨z,hz,hfee,hm,hz'⟩ := H.risk hx hi
  let S := B.strings h
  let r := c (S.repair c i.val)
  have hh (j) (hj : j ∈ L.usable A i.val) {e}
      (he : e ∈ betweenEdges (B.cell i.val) (B.cell j)) : r ≤ c e :=
    S.repair_min c (i := i.val) hi (B.at_target.mpr ⟨j,hj,(mem_filter.mp he).2⟩)
  obtain ⟨e,he,hc'⟩ := H.successor i
  have hu := (hh _ (L.next_member h hi) he).trans hc'
  have hr : 0 ≤ r := hc.nonneg _
  have hrep : r ≤ c (B.reserve i.val) := S.repair_min c hi (S.available _ hi)
  have hw := (g.w_range i).2.trans fh_lt.le
  have basic := save_basic ⟨(g.w_range i).1,hw⟩ (H.nonneg i) (H.tracked i) hr hrep hu hz hm
  rw [g.weight]
  by_cases hn : 0 < g.gain i
  · obtain ⟨j,hj,⟨e,he,hc'⟩,hs⟩ := H.cheapest i hn
    by_cases ha : j ∈ L.usable A i.val
    · refine le_trans (mul_le_mul_of_nonneg_left (sub_le_sub_left hfee _) H.positive.le) ?_
      exact save_bonus hw (H.tracked i) hr hu ((hh _ ha he).trans hc') hz hm
    · obtain ⟨d,h₁,h₂,h₃⟩ := H.lost hi hj ha
      have hh' := (hs d h₂ h₃).trans (fee_paid d h₁ h₂)
      rw [hz' d h₁ h₂] at hh'
      refine le_trans (mul_le_mul_of_nonneg_left ?_ H.positive.le) basic
      unfold test
      unfold Geometry.E at hh'
      linarith only [hh']
  · have hg := le_antisymm (le_of_not_gt hn) (g.gain_range i).1
    rw [test,bonus,hg,mul_zero,add_zero]
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_left hfee _) H.positive.le).trans basic

end Prices
end Reservations.Paths.Polygon.Problem
