import Reservations.PathSingletonWitness
import Reservations.SiteIncrements
import Reservations.SitePools

/-! # The weak-case bound using the manuscript's credit ĉ

A secondary interval contact outside the principal component is
necessarily to a final child if the credit is less than 1. Its
entire mass is therefore included in rᵢˢᵉᶜ.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1200000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

/-- The credit defined by the chosen witnesses in §6.1. -/
abbrev sideCredit (s : Step n) := q.allWitnesses.credit s

theorem sideCredit_bounds (hx : x ∈ subtourLP n) (_hs : s ∈ q.steps) :
    0 ≤ q.sideCredit s ∧ q.sideCredit s ≤ 1 :=
  q.allWitnesses.credit_range hx s

theorem sideCredit_primary (_hx : x ∈ subtourLP n) (_hs : s ∈ q.steps)
    (hp : s.increase R = 0) : q.sideCredit s = 0 := by
  rw [sideCredit,SiteWitnesses.credit,ite_eq_left hp]

theorem weak_mass (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hw : q.sideCredit s < 1) :
    (∑ U ∈ s.rest \ s.C, R.load s U) ≤ q.sideCredit s := by
  by_cases hp : s.increase R = 0
  · rw [q.sideCredit_primary hx hs hp]
    refine le_of_eq (sum_eq_zero fun U hu => ?_)
    obtain ⟨hr,hc⟩ := mem_sdiff.mp hu
    have h (V) (hv : V ∈ s.ends) : R.link V U = 0 :=
      R.link_zero fun he => hc ((q.selected s hs).toAvailable.single hp hr hv he.symm)
    rw [load,h s.U (mem_insert_self _ _),h s.V (mem_insert_of_mem (mem_singleton_self _)),zero_add]
  have h' : q.sideCredit s = q.outsidePrincipal s :=
    (q.allWitnesses.credit_weak hs hp hw).2.1
  rw [h',outsidePrincipal]
  refine le_of_eq (sum_subset (sdiff_subset_sdiff (q.after _ hs) (Subset.refl s.C))
    (fun U hu hn => ?_)).symm
  obtain ⟨hr,hc⟩ := mem_sdiff.mp hu
  have hu' : U ∉ q.final := fun hf => hn (mem_sdiff.mpr ⟨hf,hc⟩)
  have h (V) (hv : V ∈ s.ends) : R.link V U = 0 :=
    R.link_zero fun he => hw.ne (q.allWitnesses.credit_of_contact hs hr hc hv he (.inl hu'))
  rw [load,h s.U (mem_insert_self _ _),h s.V (mem_insert_of_mem (mem_singleton_self _)),zero_add]

end Reservations.Bands.Region.Schedule

end

/-! # Principal capacities and secondary incidence payments, §10 (pair:inputs) -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

/-- The difference D' = b_W - b_U from (pair:capacities). -/
def mateDifference (x : Vec n) (s : Step n) :=
  cutSum x s.V - pairSum x s.U s.V - (s.trial x).b - pairSum x s.V (s.C.biUnion id)

theorem mateDifference_nn (hs : s ∈ q.steps) : 0 ≤ mateDifference x s :=
  sub_nonneg.mpr ((q.selected s hs).dual (mem_insert_of_mem (mem_singleton_self _)))

theorem principal_links (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hu : U ∈ s.ends) :
    (∑ B ∈ s.C, R.link U B) ≤ pairSum x U (s.C.biUnion id) := by
  have h := (q.selected s hs).toAvailable
  have hc := h.C_sub.trans (s.rest_sub.trans h.sub)
  rw [← R.union_mass U hc]
  refine sum_le_sum fun B hb => ?_
  have hne : U ≠ B := fun he => disjoint_left.mp s.disjoint_ends (he ▸ hu) (h.C_sub hb)
  have hh := R.link_le hx (h.sub (Step.ends_sub h hu)) (hc hb)
  rw [mass,ite_eq_right hne] at hh
  exact hh

theorem principal_capacities (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ B ∈ s.C, R.load s B) + mateDifference x s ≤ (s.trial x).H := by
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have hh := (q.selected s hs).site_terms hx
  unfold load mateDifference
  rw [sum_add_distrib]
  linarith only [hh.2.2,(q.selected s hs).dual hu,
    q.principal_links hx hs hu,q.principal_links hx hs hv]

theorem allocation_with_final (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    q.finalMass s + q.allocated s ≤ future R s := by
  unfold finalMass future allocated
  rw [q.rest_partition hs]
  refine add_le_add le_rfl (sum_le_sum fun t ht => ?_)
  refine (add_le_add (q.part_valid hx ht (mem_insert_self _ _) s).2
    (q.part_valid hx ht (mem_insert_of_mem (mem_singleton_self _)) s).2).trans_eq ?_
  split <;> simp

/-- When the exposure allowance is below one unit, all interval links
to a contributing vertex are principal.  In particular, a positive
increment elsewhere forces the strong case of the manuscript. -/
theorem weak_principal (_hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hw : q.sideCredit s < 1)
    (hu : U ∈ q.contributes) (hv : V ∈ s.ends) (he : R.graph.Adj V U) : U ∈ s.C := by
  by_contra hn
  obtain ⟨hf,_,_,ha,_⟩ := mem_filter.mp hu
  exact hw.ne (q.allWitnesses.credit_of_contact hs (q.after _ hs hf) hn hv he (.inr ha))

theorem secondary_forces_unit (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hu : U ∈ q.contributes) (hn : U ∉ s.C) (hr : 0 < q.rise Incidence.paperPolicy.θ U s) :
    q.sideCredit s = 1 := by
  refine (q.sideCredit_bounds hx hs).2.eq_or_lt.resolve_right fun hw => ?_
  obtain ⟨_,_,_,⟨_,ha⟩,he,_⟩ := mem_filter.mp hu
  obtain ⟨V,hv,hvu,_⟩ := ha.increase_contact hx hq he hs hr
  exact hn (q.weak_principal hx hs hw hu hv hvu.symm)

/-- The incidence deficit after allocation, with the support at a
secondary site charged only once.  At a primary step this gives D'. -/
theorem weak_deficit (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hw : q.sideCredit s < 1) :
    mateDifference x s + 2*(if s.increase R = 0 then 0 else (s.trial x).b) ≤
      q.deficit s - q.allocated s + q.sideCredit s := by
  have h := q.allocation_with_final hx hs
  rw [future,← sum_sdiff (q.selected s hs).toAvailable.C_sub] at h
  unfold deficit
  linarith only [h,q.principal_capacities hx hs,q.weak_mass hx hs hw]

theorem primary_deficit (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hp : s.increase R = 0) :
    mateDifference x s ≤ q.deficit s - q.allocated s := by
  have hh := q.sideCredit_primary hx hs hp
  have h := q.weak_deficit hx hs (hh.trans_lt zero_lt_one)
  simpa only [ite_eq_left hp,hh,mul_zero,add_zero] using h

end Reservations.Bands.Region.Schedule

end

/-! # The local Y payment and the fee on secondary components (pair:inputs) -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

/-- The paper's incidence payment with the witnessed secondary credit. -/
def incidencePay (hx : x ∈ subtourLP n) (s : Step n) :=
  (q.account hx q.sideCredit s).Y paperRates q.D

theorem incidencePay_eq (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    q.incidencePay hx s = (q.account hx (fun _ => 0) s).Y paperRates q.D +
      paperRates.R*q.sideCredit s := by
  rw [incidencePay,Site.Y,Site.Y,account,dite_eq_left hs,account,dite_eq_left hs]
  dsimp only
  by_cases hp : s.increase R = 0
  · simp only [ite_eq_left hp,q.sideCredit_primary hx hs hp,mul_zero,add_zero]
  · simp only [ite_eq_right hp]
    ring

theorem primary_pay (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hp : s.increase R = 0) :
    paperRates.b₁ * high R s + (2*paperRates.b₀-paperRates.ω)*(s.trial x).b +
      (if 0 < q.D then paperRates.d*mateDifference x s +
        (paperRates.d-paperRates.b₀)*(q.deficit s - mateDifference x s) else paperRates.Bp)
      ≤ q.incidencePay hx s := by
  rw [incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  rw [ite_eq_left hp]
  split
  · have hh := mul_le_mul_of_nonneg_left (q.primary_deficit hx hs hp) paperRates.b₀_nn
    linarith only [hh]
  · exact le_of_eq (by ring)

theorem paper_secondary_rates :
    0.073 ≤ paperRates.R ∧ paperRates.R ≤ paperRates.d ∧
    0 ≤ paperRates.ω ∧ 2*(paperRates.d-paperRates.R) + paperRates.ω ≥ 0 ∧
    0.5 ≤ 2*paperRates.R - (2*paperRates.d+paperRates.ω)*paperRates.θ - 0.073 ∧
    0 ≤ paperRates.R - (2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ - 0.073 ∧
    0 ≤ 2*paperRates.b₀-paperRates.ω ∧ 0 ≤ paperRates.Bp := by
  have h1 := Grid.sc_le (by decide +kernel : (73:ℚ)/1000 ≤ Column.R)
  have h2 := Grid.sc_le (by decide +kernel : Column.R ≤ Column.d)
  have h3 := Grid.sc_le (by decide +kernel : (0:ℚ) ≤ Column.rho/Column.v)
  have h4 := Grid.sc_le (by decide +kernel : (1:ℚ)/2 ≤
    2*Column.R - (2*Column.d+Column.rho/Column.v)*Column.theta - 73/1000)
  have h5 := Grid.sc_le (by decide +kernel : (0:ℚ) ≤
    Column.R - (2*(Column.d-Column.R)+Column.rho/Column.v)*Column.theta - 73/1000)
  have h6 := Grid.sc_le (by decide +kernel : (0:ℚ) ≤ 2*Column.share-Column.rho/Column.v)
  have h7 := Grid.sc_le (by decide +kernel : (0:ℚ) ≤ 2*(Column.d-Column.mu*Column.gamma) -
    (2*(Column.mu*Column.gamma)+max (2*Column.share) (Column.rho/Column.v))*Column.theta)
  simp only [paperRates,Rates.Bp]
  push_cast at h1 h2 h3 h4 h5 h6 h7 ⊢
  exact ⟨by linarith only [h1],h2,h3,by linarith only [h2,h3],by linarith only [h4],
    by linarith only [h5],h6,h7⟩

/-- The weak estimate includes R times D'. The strong estimate reserves
at least 0.5 above the 0.073 fee for each nonprincipal component. -/
theorem secondary_pay (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hp : s.increase R ≠ 0) :
    paperRates.b₁ * high R s + 0.073*(s.increase R : ℝ) +
      (if q.sideCredit s < 1 then
        paperRates.R - (2*(paperRates.d-paperRates.R)+paperRates.ω)*paperRates.θ -
          0.073 + paperRates.R*mateDifference x s
       else 0.5) ≤ q.incidencePay hx s := by
  obtain ⟨hR,hd,hω,hf,hStrong,_,_,_⟩ := paper_secondary_rates
  obtain ⟨ha,hD⟩ := q.bounded hx hs
  have hb := (q.selected _ hs).eligible.2.1
  change (s.trial x).b ≤ paperRates.θ at hb
  have hq : (1:ℝ) ≤ s.increase R := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp
  have hc := mul_nonneg (sub_nonneg.mpr hR) (sub_nonneg.mpr hq)
  have ha' := mul_nonneg (show 0 ≤ paperRates.d-paperRates.b₀ by
    linarith only [paperRates.gap,paperRates.mg_nn]) ha
  have hR0 : 0 ≤ paperRates.R := by linarith only [hR]
  have hd0 : 0 ≤ paperRates.d := hR0.trans hd
  rw [incidencePay,Site.Y,account,dite_eq_left hs]
  dsimp only
  simp only [ite_eq_right hp]
  split
  next hw =>
    have hh := q.weak_deficit hx hs hw
    rw [ite_eq_right hp] at hh
    have a := mul_le_mul_of_nonneg_left hh hR0
    have b := mul_nonneg (sub_nonneg.mpr hd) (sub_nonneg.mpr hD)
    have e := mul_le_mul_of_nonneg_left hb hf
    linarith only [a,b,e,ha',hc]
  next hw =>
    have hunit : q.sideCredit s = 1 := le_antisymm (q.sideCredit_bounds hx hs).2 (not_lt.mp hw)
    rw [hunit]
    have b := mul_nonneg hd0 (sub_nonneg.mpr hD)
    have e := mul_le_mul_of_nonneg_left hb (show 0 ≤ 2*paperRates.d + paperRates.ω by
      linarith only [hd0,hω])
    linarith only [b,e,ha',hc,hStrong]

theorem incidencePay_floor (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    0.073*(s.increase R : ℝ) + (if q.sideCredit s < 1 then 0 else 0.5) ≤
      q.incidencePay hx s := by
  have hm := mul_nonneg paperRates.b₁_nn (q.high_bounds hx hs).1
  obtain ⟨hR,hd,_,_,_,hW,hβ,hBp⟩ := paper_secondary_rates
  have hR0 : 0 ≤ paperRates.R := by linarith only [hR]
  have hd0 : 0 ≤ paperRates.d := hR0.trans hd
  have hd' := q.mateDifference_nn hs
  by_cases hp : s.increase R = 0
  · refine le_trans ?_ (q.primary_pay hx hs hp)
    rw [q.sideCredit_primary hx hs hp,ite_eq_left zero_lt_one,hp,Nat.cast_zero,mul_zero,zero_add]
    have he := mul_nonneg hβ ((q.selected s hs).site_terms hx).2.1
    refine add_nonneg (add_nonneg hm he) ?_
    split
    · have hf := q.primary_deficit hx hs hp
      have ha := (q.bounded hx hs).1
      refine add_nonneg (mul_nonneg hd0 hd') (mul_nonneg ?_ ?_)
      · linarith only [paperRates.gap,paperRates.mg_nn]
      · linarith only [hf,ha]
    · exact hBp
  · refine le_trans ?_ (q.secondary_pay hx hs hp)
    split
    · linarith only [hm,hW,mul_nonneg hR0 hd']
    · linarith only [hm]

end Reservations.Bands.Region.Schedule

end

/-! # The assignment and the outgoing pool at the small member (§12)
A positive increase is assigned using (pair:inc). If a particular end
can receive an assignment we exhibit a contact and the actual mass
1-z-t. Its unused allocation pays γt. If it cannot, the other end
alone bounds the increments.
-/
noncomputable section
namespace Reservations.Grid
open Column Incidence
set_option maxHeartbeats 1200000

theorem medium_multipliers {z : ℝ} (hz : (k0:ℝ) ≤ z) (hf : z < (fH:ℝ)) :
    0 ≤ z ∧ z < 1-paperPolicy.θ ∧
    Incidence.alpha paperPolicy.θ z = scAlpha z ∧
    0 ≤ scAlpha (k0:ℝ) ∧ scAlpha (k0:ℝ) ≤ scAlpha z ∧
    (gamma:ℝ) ≤ (cQ:ℝ)*(1-scAlpha z) := by
  have h0 : (0:ℝ) ≤ k0 := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ k0)
  have h1 : (fH:ℝ) < 1 := by exact_mod_cast (by decide +kernel : fH < 1)
  have h2 : (fH:ℝ) < 1-(theta:ℝ) := by exact_mod_cast (by decide +kernel : fH < 1-theta)
  have hq : (0:ℝ) ≤ scQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ scQ)
  have hQ : (0:ℝ) ≤ cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ cQ)
  have hγ : (gamma:ℝ) ≤ (cQ:ℝ)*(1-(scQ:ℝ)*(fH:ℝ)/(1-(fH:ℝ))) := by
    exact_mod_cast (by decide +kernel : gamma ≤ cQ*(1-scQ*fH/(1-fH)))
  have hm {b a : ℝ} (hb : 0 ≤ b) (ha : a < 1) (he : b ≤ a) :
      (scQ:ℝ)*b/(1-b) ≤ (scQ:ℝ)*a/(1-a) :=
    (div_le_div_iff₀ (sub_pos.mpr (he.trans_lt ha)) (sub_pos.mpr ha)).mpr (by
      linarith only [mul_le_mul_of_nonneg_left he hq])
  have hz1 := hf.trans h1
  have eq : Incidence.odds Incidence.paperPolicy.θ = (scQ:ℝ) := by
    change (theta:ℝ)/(1-(theta:ℝ)) = ((theta/(1-theta):ℚ):ℝ)
    push_cast
    rfl
  refine ⟨h0.trans hz,hf.trans h2,?_,?_,?_,?_⟩
  · rw [Incidence.alpha,ite_eq_right hz1.ne,eq,scAlpha]
  · exact le_min zero_le_one (div_nonneg (mul_nonneg hq h0) (sub_nonneg.mpr (hz.trans hz1.le)))
  · exact min_le_min le_rfl (hm h0 hz1 hz)
  · exact hγ.trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_left ((min_le_right _ _).trans (hm (h0.trans hz) h1 hf.le)) _) hQ)

end Reservations.Grid
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1700000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

def canAssign (s : Step n) (U V : Piece n) : Prop :=
  V ∈ q.contributes ∧ 0 < q.rise thresholdQ V s ∧ R.graph.Adj U V ∧
  1-(s.trial x).z ≤ q.time V s.live + R.link U V ∧
  q.rise thresholdQ V s ≤ scAlpha (s.trial x).z*R.link U V -
    (1-scAlpha (s.trial x).z)*q.time V s.live

/-- A concrete direction or the absence of any assignment to this end. -/
def mediumPool (s : Step n) (U : Piece n) (p : ℝ) : Prop :=
  (p = 0 ∧ ¬∃ V, q.canAssign s U V) ∨
  ∃ V, q.canAssign s U V ∧ p = 1-(s.trial x).z-q.time V s.live ∧
    0 ≤ p ∧ p ≤ 1 ∧ p ≤ R.link U V

theorem medium_assignment (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hv : V ∈ q.contributes) (hr : 0 < q.rise thresholdQ V s) :
    ∃ U ∈ s.ends, q.canAssign s U V := by
  obtain ⟨_,_,_,⟨_,ha⟩,he,_⟩ := mem_filter.mp hv
  obtain ⟨U,hu,hadj,hm,_,h⟩ := ha.increase_contact hx hq he hs hr
  obtain ⟨_,hzt,heq,_⟩ := medium_multipliers hz hf
  refine ⟨U,hu,hv,hr,hadj.symm,hm,?_⟩
  rw [← heq]
  exact (h hzt).1.trans (h hzt).2

theorem medium_unused (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hn : ¬∃ B, q.canAssign s U B) (he : s.ends = {U,V}) :
    (∑ B ∈ q.contributes, q.rise thresholdQ B s) ≤
      scAlpha (s.trial x).z * ∑ B ∈ q.contributes, R.link V B := by
  obtain ⟨_,_,_,hk,hl,_⟩ := medium_multipliers hz hf
  have hα := hk.trans hl
  have h1 : scAlpha (s.trial x).z ≤ 1 := min_le_left _ _
  rw [mul_sum]
  refine sum_le_sum fun B hb => ?_
  rcases le_or_gt (q.rise thresholdQ B s) 0 with h|h
  · exact h.trans (mul_nonneg hα (R.link_nn hx _ _))
  obtain ⟨A,ha,hA⟩ := q.medium_assignment hx hq hs hz hf hb h
  rw [he] at ha
  rcases mem_insert.mp ha with rfl|ha
  · exact (hn ⟨B,hA⟩).elim
  rw [mem_singleton.mp ha] at hA
  exact hA.2.2.2.2.trans (sub_le_self _
    (mul_nonneg (sub_nonneg.mpr h1) (q.time_nn hx (mem_filter.mp hb).1 hs)))

theorem medium_attached (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) (ha : q.canAssign s U V) :
    ∃ p, q.mediumPool s U p ∧
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        (Column.gamma:ℝ)*(1-(s.trial x).z) ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*(∑ B ∈ q.contributes, R.load s B) +
        (Column.gamma:ℝ)*p := by
  obtain ⟨hz0,hzt,heq,hk,hl,hγ⟩ := medium_multipliers hz hf
  have hα := hk.trans hl
  have hc : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  have hAssignment := ha
  obtain ⟨hv,hr,_,hm,hsave⟩ := ha
  have ht := q.time_nn hx (mem_filter.mp hv).1 hs
  have ht' := positive_increase paperPolicy.theta_nn paperPolicy.theta_lt (R.load_nn hx s V) hr
  have hz1 : (s.trial x).z ≤ 1 := by linarith only [hzt,paperPolicy.theta_nn]
  refine ⟨1-(s.trial x).z-q.time V s.live,Or.inr ⟨V,hAssignment,rfl,
    by linarith only [hzt,ht'],by linarith only [hz0,ht],by linarith only [hm]⟩,?_⟩
  have total : scAlpha (s.trial x).z * R.load s V - q.rise thresholdQ V s ≤
      ∑ B ∈ q.contributes, (scAlpha (s.trial x).z * R.load s B - q.rise thresholdQ B s) := by
    refine single_le_sum (f := fun B => scAlpha (s.trial x).z * R.load s B - q.rise thresholdQ B s)
      (fun B hb => sub_nonneg.mpr ?_) hv
    rw [← heq]
    exact q.rise_le_links hx hq hs hb hz0 hz1
  rw [sum_sub_distrib,← mul_sum] at total
  have hlv : R.link U V ≤ R.load s V := by
    rcases mem_insert.mp hu with rfl|hu
    · exact le_add_of_nonneg_right (R.link_nn hx _ _)
    rw [mem_singleton.mp hu]
    exact le_add_of_nonneg_left (R.link_nn hx _ _)
  have hs' := mul_le_mul_of_nonneg_left hlv hα
  have hgain := mul_le_mul_of_nonneg_right hγ ht
  have saving : (1-scAlpha (s.trial x).z)*q.time V s.live ≤
      scAlpha (s.trial x).z * ∑ B ∈ q.contributes, R.load s B -
      (∑ B ∈ q.contributes, q.rise thresholdQ B s) := by
    linarith only [total,hsave,hs']
  linarith only [hgain,mul_le_mul_of_nonneg_left saving hc]

end Reservations.Bands.Region.Schedule

end

/-! # Pricing medium-site assignments by the two capacities (§12) -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Incidence Grid
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U V : Piece n}

/-- In the weak case only the principal capacity is used. -/
def sideRoom (s : Step n) : ℝ :=
  if q.sideCredit s < 1 then 0 else (Column.theta:ℝ)

theorem sideRoom_nn (s : Step n) : 0 ≤ q.sideRoom s := by
  unfold sideRoom
  split
  · exact le_rfl
  · exact paperPolicy.theta_nn

theorem member_capacity (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) (hu : U ∈ s.ends) :
    (∑ B ∈ q.contributes, R.link U B) ≤
      1+(s.trial x).z+(cutSum x U-2)+q.sideRoom s := by
  have hc := q.selected s hs
  have hz : (s.trial x).z = 1 - pairSum x s.U s.V - (s.trial x).b := rfl
  unfold sideRoom
  split
  next hw =>
    have heq : (∑ B ∈ q.contributes ∩ s.C, R.link U B) =
        ∑ B ∈ q.contributes, R.link U B := by
      refine sum_subset inter_subset_left fun B hb hn => ?_
      exact R.link_zero fun he => hn (mem_inter.mpr ⟨hb,q.weak_principal hx hs hw hb hu he⟩)
    rw [← heq]
    have hi : (∑ B ∈ q.contributes ∩ s.C, R.link U B) ≤ ∑ B ∈ s.C, R.link U B :=
      sum_le_sum_of_subset_of_nonneg inter_subset_right (fun _ _ _ => R.link_nn hx _ _)
    linarith only [hz,hi,q.principal_links hx hs hu,hc.dual hu]
  next _ =>
    have sub : q.contributes ⊆ s.rest :=
      (filter_subset _ _).trans (q.after _ hs)
    have hi : (∑ B ∈ q.contributes, R.link U B) ≤ ∑ B ∈ s.rest, R.link U B :=
      sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => R.link_nn hx _ _)
    have hb : (s.trial x).b ≤ (Column.theta:ℝ) := hc.eligible.2.1
    linarith only [hz,hi,hb,q.room hx hs hu,R.outer_nn hx U,q.prior_nn hx s U]

theorem both_capacity (hx : x ∈ subtourLP n) (hs : s ∈ q.steps) :
    (∑ B ∈ q.contributes, R.load s B) ≤ (s.trial x).H + 2*q.sideRoom s := by
  have hu := q.member_capacity hx hs (mem_insert_self _ _)
  have hv := q.member_capacity hx hs (mem_insert_of_mem (mem_singleton_self _))
  rw [Trial.H]
  unfold load
  rw [sum_add_distrib]
  have he : (s.trial x).left = cutSum x s.U - 2 := rfl
  have hf : (s.trial x).right = cutSum x s.V - 2 := rfl
  linarith only [hu,hv,he,hf]

theorem single_capacity (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hv : V ∈ s.ends) :
    (∑ B ∈ q.contributes, R.link V B) + (1+(Column.k0:ℝ)) ≤
      (s.trial x).H + 2*q.sideRoom s := by
  have h := q.selected s hs
  have he : (s.trial x).left = cutSum x s.U - 2 := rfl
  have hf : (s.trial x).right = cutSum x s.V - 2 := rfl
  have hh := q.member_capacity hx hs hv
  rw [Trial.H,he,hf]
  rcases mem_insert.mp hv with rfl|hv
  · linarith only [hz,hh,q.sideRoom_nn s,R.child_excess hx (h.sub h.right)]
  rw [mem_singleton.mp hv] at hh ⊢
  linarith only [hz,hh,q.sideRoom_nn s,R.child_excess hx (h.sub h.left)]

theorem medium_offer (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) :
    ∃ p, q.mediumPool s U p ∧
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        min ((Column.gamma:ℝ)*(1-(s.trial x).z))
          ((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)*(1+(Column.k0:ℝ))) ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*((s.trial x).H + 2*q.sideRoom s) +
        (Column.gamma:ℝ)*p := by
  have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
  obtain ⟨_,_,_,hk,hl,_⟩ := medium_multipliers hz hf
  have ha := mul_nonneg hQ (hk.trans hl)
  by_cases he : ∃ V, q.canAssign s U V
  · obtain ⟨V,hv⟩ := he
    obtain ⟨p,hp,h⟩ := q.medium_attached hx hq hs hz hf hu hv
    refine ⟨p,hp,?_⟩
    exact ((add_le_add_right (min_le_left _ _) _).trans h).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (q.both_capacity hx hs) ha) _)
  refine ⟨0,Or.inl ⟨rfl,he⟩,?_⟩
  obtain ⟨V,hv,hends⟩ : ∃ V ∈ s.ends, s.ends = {U,V} := by
    rcases mem_insert.mp hu with rfl|hu
    · exact ⟨s.V,mem_insert_of_mem (mem_singleton_self _),rfl⟩
    rw [mem_singleton.mp hu]
    exact ⟨s.U,mem_insert_self _ _,pair_comm _ _⟩
  have hcap := q.single_capacity hx hs hz hv
  have hinc := q.medium_unused hx hq hs hz hf he hends
  have hk0 : (0:ℝ) ≤ Column.k0 := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.k0)
  have hstep := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl hQ)
    (add_nonneg zero_le_one hk0)
  rw [mul_zero,add_zero]
  refine (add_le_add (mul_le_mul_of_nonneg_left hinc hQ) ((min_le_right _ _).trans hstep)).trans ?_
  rw [← mul_assoc,← mul_add]
  exact mul_le_mul_of_nonneg_left hcap ha

/-- The medium-rate inequality for the increments, before the head bills. -/
theorem medium_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : s ∈ q.steps)
    (hz : (Column.k0:ℝ) ≤ (s.trial x).z) (hf : (s.trial x).z < (Column.fH:ℝ))
    (hu : U ∈ s.ends) :
    ∃ p, q.mediumPool s U p ∧
      (Column.cQ:ℝ)*(∑ B ∈ q.contributes, q.rise thresholdQ B s) +
        0.073*(s.increase R:ℝ) - q.incidencePay hx s - (Column.gamma:ℝ)*p ≤
      (Column.cQ:ℝ)*scAlpha (s.trial x).z*((s.trial x).H + 2*(Column.theta:ℝ)) -
        min (1/2) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ))) -
        min ((Column.gamma:ℝ)*(1-(s.trial x).z))
          ((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)*(1+(Column.k0:ℝ))) := by
  obtain ⟨p,hp,h⟩ := q.medium_offer hx hq hs hz hf hu
  refine ⟨p,hp,?_⟩
  have hy := q.incidencePay_floor hx hs
  unfold sideRoom at h
  by_cases hw : q.sideCredit s < 1
  · rw [ite_eq_left hw] at hy h
    have hQ : (0:ℝ) ≤ Column.cQ := by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cQ)
    have hθ : (0:ℝ) ≤ Column.theta := paperPolicy.theta_nn
    obtain ⟨_,_,_,_,hl,_⟩ := medium_multipliers hz hf
    have hstep := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl hQ)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hθ)
    have hmin := min_le_right (1/2:ℝ) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)))
    linarith only [h,hy,hstep,hmin]
  · rw [ite_eq_right hw] at hy h
    have hmin := min_le_left (1/2:ℝ) (2*(Column.theta:ℝ)*((Column.cQ:ℝ)*scAlpha (Column.k0:ℝ)))
    linarith only [h,hy,hmin]

end Reservations.Bands.Region.Schedule

end

/-! # Realizing the medium direction on actual graph labels
The mass promised by (pair:inc) is selected from the same interval
labels as the full supplementary pool, with at most the available
portion from each label. The prescribed link uses a cheapest label.
-/
noncomputable section
namespace Reservations.Laminar
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Grid
set_option maxHeartbeats 1000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x}

theorem allMass_link (A : Adjacency d) :
    lowAllMass A = A.parent.link A.U A.V := by
  rw [Bands.Region.link,ite_eq_right A.adjacent.ne]
  unfold lowAllMass lowAll Adjacency.labels
  congr 1
  ext e
  rw [mem_filter,mem_inter]
  constructor
  · rintro ⟨he,hc⟩
    refine ⟨he,mem_filter.mpr ⟨?_,?_⟩⟩
    · exact Grid.off_label A.sep he
    · rw [d.upper]
      exact hc
  · rintro ⟨he,h⟩
    have hc := (mem_filter.mp h).2
    rw [d.upper] at hc
    exact ⟨he,hc⟩

theorem allPortion_mass (A : Adjacency d) :
    (∑ e, allPortion A e) = min 1 (A.parent.link A.U A.V) := by
  rw [← allMass_link]
  have h : ∑ e, allPortion A e = allFactor A * lowAllMass A := by
    unfold allPortion lowAllMass
    rw [mul_sum,← sum_filter]
    congr 1
    ext e
    simp
  rw [h,allFactor]
  split
  next hl => rw [min_eq_right hl,one_mul]
  next hl =>
    have hp : 0 < lowAllMass A := zero_lt_one.trans (lt_of_not_ge hl)
    rw [inv_mul_cancel₀ hp.ne',min_eq_left (le_of_not_ge hl)]

def ExactDirection (A : Adjacency d) (p : ℝ) (portion : Label n → ℝ) : Prop :=
  (∑ e, portion e) = p ∧
  (∀ e, 0 ≤ portion e ∧ portion e ≤ allPortion A e ∧ portion e ≤ x e) ∧
  (∀ e, 0 < portion e → e ∈ A.labels ∧ c e < (Column.mu:ℝ)*A.parent.price) ∧
  (A.least ∈ A.labels ∧ ∀ e ∈ A.labels, c A.least ≤ c e)

theorem exactDirection (hx : x ∈ subtourLP n) (A : Adjacency d) {p : ℝ}
    (hp : 0 ≤ p) (h1 : p ≤ 1) (hl : p ≤ A.parent.link A.U A.V) :
    ∃ portion, ExactDirection A p portion := by
  let m := ∑ e, allPortion A e
  have hm : p ≤ m := by rw [show m = _ from allPortion_mass A]; exact le_min h1 hl
  have hn := hp.trans hm
  have k0 : 0 ≤ p/m := div_nonneg hp hn
  have k1 : p/m ≤ 1 := by
    rcases hn.eq_or_lt with h|h
    · rw [← h,div_zero]; exact zero_le_one
    · exact (div_le_one h).mpr hm
  have total : (p/m)*m = p := by
    rcases hn.eq_or_lt with h|h
    · rw [← h,mul_zero]; exact (hp.antisymm (hm.trans_eq h.symm))
    exact div_mul_cancel₀ _ h.ne'
  have le (e : Label n) : (p/m)*allPortion A e ≤ allPortion A e :=
    mul_le_of_le_one_left (allPortion_nn hx.1 A e) k1
  refine ⟨fun e => (p/m)*allPortion A e,?_,fun e =>
    ⟨mul_nonneg k0 (allPortion_nn hx.1 A e),le e,(le e).trans (allPortion_le hx.1 A e)⟩,
    fun e he => allPortion_pos (he.trans_le (le e)),A.cheapest⟩
  rw [← mul_sum]
  exact total
end Reservations.Laminar

namespace Reservations.Bands.Region.Schedule
open Finset Classical TSPGap RecursiveTSP RecursiveTSP.Price Grid Laminar
set_option maxHeartbeats 1200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n} {U : Piece n}

theorem mediumPool_direction (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (hu : U ∈ s.ends) {p : ℝ} (hp : q.mediumPool s U p) :
    (p = 0 ∧ ¬∃ V, q.canAssign s U V) ∨
    ∃ (A : Adjacency d) (portion : Label n → ℝ),
      A.parent = R ∧ A.U = U ∧ q.canAssign s U A.V ∧ ExactDirection A p portion := by
  rcases hp with h|⟨V,ha,_,h0,h1,hl⟩
  · exact .inl h
  have ht := (q.selected s hs).toAvailable
  let A : Adjacency d :=
    ⟨R,U,V,ht.sub (Step.ends_sub ht hu),q.final_sub (mem_filter.mp ha.1).1,ha.2.2.1⟩
  obtain ⟨p,hp⟩ := exactDirection hx A h0 h1 hl
  exact .inr ⟨A,p,rfl,rfl,ha,hp⟩

end Reservations.Bands.Region.Schedule

end

/-!
# Medium sites of the joint comparison (pair:payment, §12)

The comparison holds for every medium step of a full schedule.
The outgoing pool and the witnessed secondary credit are kept on
the right because the zero-credit ledger has yet to receive them.
The component fees and γj/2 are retained on the cost side.
-/
noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
set_option maxHeartbeats 2500000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx)

def smallerEnd (i : Fin L.m) :=
  if (L.trial i).left ≤ (L.trial i).right then (L.step i).U else (L.step i).V

theorem smallerEnd_spec (i : Fin L.m) :
    smallerEnd L i ∈ (L.step i).ends ∧ cutSum x (smallerEnd L i)-2 = smallEx L i := by
  rw [smallerEnd,smallEx]
  split
  next h =>
    rw [min_eq_left h]
    exact ⟨mem_insert_self _ _,rfl⟩
  next h =>
    rw [min_eq_right (le_of_not_ge h)]
    exact ⟨mem_insert_of_mem (mem_singleton_self _),rfl⟩

def isMedium (i : Fin L.m) : Prop :=
  (k0:ℝ) ≤ (L.trial i).z ∧ (L.trial i).z < (fH:ℝ)

def mediumTransfer (p : Fin L.m → ℝ) (i : Fin L.m) :=
  (Column.R:ℝ)*(L.localPlan (L.site i)).sideCredit (L.step i) + (gamma:ℝ)*p i -
    0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2

theorem medium_step (i : Fin L.m) (full : (L.localPlan (L.site i)).Full)
    (hz : (k0:ℝ) ≤ (L.trial i).z) (hf : (L.trial i).z < (fH:ℝ)) :
    ∃ p, (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) p ∧
      siteCharge L (fun _ _ => 0) i + memberBill L i +
        0.073*((L.step i).increase (L.site i):ℝ) + (gamma:ℝ)*smallEx L i/2 ≤
        (Column.R:ℝ)*(L.localPlan (L.site i)).sideCredit (L.step i) + (gamma:ℝ)*p := by
  obtain ⟨hl,hr⟩ := sc_cut L i
  obtain ⟨hj,he⟩ := sc_eligible_medium L i hf
  have hj0 : 0 ≤ smallEx L i := le_min hl hr
  have he0 : 0 ≤ largeEx L i := hl.trans (le_max_left _ _)
  have chk := medium_check hz hf.le hj0 hj he0 he
  rw [small_add_large] at chk
  have bill := memberBill_medium L i hf
  obtain ⟨p,hp,h⟩ := (L.localPlan (L.site i)).medium_net hx full
    (L.in_plan i) hz hf (smallerEnd_spec L i).1
  refine ⟨p,hp,?_⟩
  rw [sc_siteCharge L i hz]
  rw [(L.localPlan (L.site i)).incidencePay_eq hx (L.in_plan i)] at h
  change (cQ:ℝ)*siteIncrement L i + 0.073*((L.step i).increase (L.site i):ℝ) -
      (siteY L (fun _ _ => 0) i + (Column.R:ℝ)*(L.localPlan (L.site i)).sideCredit (L.step i)) -
      (gamma:ℝ)*p ≤
    (cQ:ℝ)*scAlpha (L.trial i).z*(Hsite L i + 2*(theta:ℝ)) -
      min (1/2) (2*(theta:ℝ)*((cQ:ℝ)*scAlpha (k0:ℝ))) -
      min ((gamma:ℝ)*(1-(L.trial i).z)) ((cQ:ℝ)*scAlpha (k0:ℝ)*(1+(k0:ℝ))) at h
  rw [Hsite_eq] at h
  linarith only [h,chk,bill]

/-- Simultaneous choice of the pools. No medium-increment data hypothesis
is required. The supplied transfer records the actual mass and exposure
slack of each individual step. -/
theorem medium_verified (full : ∀ R, (L.localPlan R).Full) :
    ∃ p : Fin L.m → ℝ, MediumBillOpen L (mediumTransfer L p) ∧
      (∀ i, ¬ isMedium L i → p i = 0) ∧
      ∀ i, isMedium L i →
        (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) (p i) := by
  have hh (i : Fin L.m) : ∃ p : ℝ, (¬ isMedium L i → p = 0) ∧
      (isMedium L i →
        (L.localPlan (L.site i)).mediumPool (L.step i) (smallerEnd L i) p ∧
        siteCharge L (fun _ _ => 0) i + memberBill L i ≤
          (Column.R:ℝ)*(L.localPlan (L.site i)).sideCredit (L.step i) + (gamma:ℝ)*p -
            0.073*((L.step i).increase (L.site i):ℝ) - (gamma:ℝ)*smallEx L i/2) := by
    by_cases h : isMedium L i
    · obtain ⟨p,hp,hb⟩ := medium_step L i (full _) h.1 h.2
      exact ⟨p,fun hn => (hn h).elim,fun _ => ⟨hp,by linarith only [hb]⟩⟩
    · exact ⟨0,fun _ => rfl,fun h' => (h h').elim⟩
  choose p hp using hh
  exact ⟨p,fun i hz hf => ((hp i).2 ⟨hz,hf⟩).2,fun i => (hp i).1,
    fun i h => ((hp i).2 h).1⟩

end Reservations.Assembly

end
