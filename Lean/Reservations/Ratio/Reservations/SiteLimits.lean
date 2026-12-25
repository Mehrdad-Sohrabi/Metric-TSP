import Reservations.SiteAnchors

/-!
# Price limits of a connector at a realized site

The price conditions of `Connectors.Limits` concern the adjusted costs
`d.adjusted (c e)` of the pair, the kept link and the reserved link, against the adjusted unit
`(1 + u)·s` of the site's level `s`. Every label the connector uses lies in the price window
`[s, s·μ)` of that level, so:

* `adjusted_window`: its adjusted cost lies in `[(1 + u)s, (1 + u)s(1 + ratio)]`;
* the realized pair `a i`, second link `b i` and repair `alt i` lie in the window
  (`mate_window`, `second_window`, `repair_window`);
* an anchor link lies in the window as well (it is an interval label between two children
  of the site's region); this last step is not formalized here.

Hence `Limits.price` and the price parts of `Limits.off` (`d(fixed) ≤ u(1 + ratio)`,
`d(pair) ≤ u(1 + ratio)`) hold at every realized site. The rate window
`f ≤ z ≤ f + 0.0044`, `deficit ≤ 0.145`, the forbidden mass `≤ 0.063` when off and the
band of the displaced edge are the paper's selection of sites (Draft lines 5135–5148 and
5269–5341) and remain claims.
-/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 2000000
variable {n : ℕ} {c x : Vec n} (d : Bands c x)

theorem surcharge_le_ratio {i : ℤ} {b : ℝ} (_h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    surcharge (d.s i) b ≤ ratio := by
  have hpos := d.positive i
  have hs := d.succ i
  have hu : 0 < 1+(Column.u:ℝ) := by linarith [u_pos]
  unfold surcharge ratio
  apply div_le_div_of_nonneg_right _ hu.le
  have hds : (0:ℝ) ≤ Column.ds := by norm_num [Column.ds,Column.rho,Column.u]
  have heq : (1.07248769684326:ℝ) = 1 + (Column.u:ℝ) + (Column.ds:ℝ) := by
    norm_num [Column.ds,Column.rho,Column.u]
  have hlt : b / d.s i < 1.07248769684326 := by
    rw [div_lt_iff₀ hpos]
    linarith
  exact max_le hds (by linarith)

/-- In the price window of a level the adjusted cost lies between the adjusted unit and the
adjusted unit times `1 + ratio`. -/
theorem adjusted_window {i : ℤ} {b : ℝ} (h : d.s i ≤ b) (h' : b < d.s (i+1)) :
    (1+(Column.u:ℝ))*d.s i ≤ d.adjusted b ∧ d.adjusted b ≤ (1+(Column.u:ℝ))*d.s i*(1+ratio) := by
  rw [d.adjusted_edge h h']
  have hpos := d.positive i
  have hu : 0 < 1+(Column.u:ℝ) := by linarith [u_pos]
  have hn := Schedules.surcharge_nn (d.s i) b
  have hr := d.surcharge_le_ratio h h'
  have hk : 0 < (1+(Column.u:ℝ))*d.s i := mul_pos hu hpos
  constructor <;> nlinarith

namespace Schedules
variable {d} {hx : x ∈ subtourLP n} (P : Schedules d hx)

namespace Realized
variable {P} {T : Labels n} (Q : Realized P T)

theorem mate_window (i : Fin P.m) :
    d.s (P.site i).level ≤ c (Q.plan.a i) ∧ c (Q.plan.a i) < d.s ((P.site i).level+1) :=
  d.band_eq.mp (P.stage_spec (Q.mate i).1).1.1

theorem second_window (i : Fin P.m) :
    d.s (P.site i).level ≤ c (Q.plan.b i) ∧ c (Q.plan.b i) < d.s ((P.site i).level+1) :=
  d.band_eq.mp (P.stage_spec (Q.second i).1).1.1

theorem repair_window (i : Fin P.m) :
    d.s (P.site i).level ≤ c (Q.plan.alt i) ∧ c (Q.plan.alt i) < d.s ((P.site i).level+1) := by
  refine ⟨?_,(Q.repair i).2.1⟩
  have hU : d.Cell (P.site i).level (P.U i) :=
    ((P.site i).mem_children.mp ((P.avail i).sub (P.avail i).left)).1
  have hd : Disjoint (P.U i) (P.C i) := by
    have h := Q.plan.uc i
    rw [Q.left,Q.principal] at h
    exact h
  exact hU.price hd (Q.repair i).1


/-- **Price parts of `Limits` at a realized site.** With the adjusted unit
`u = (1 + u₀)·s` of the site's level, the realized pair is worth at least `u`
(`Limits.price`), and the pair, the second link and the repair are worth at most
`u(1 + ratio)` (the price parts of `Limits.off` for both deactivations). -/
theorem limits_prices (i : Fin P.m) :
    (1+(Column.u:ℝ))*d.s (P.site i).level ≤ d.adjusted (c (Q.plan.a i)) ∧
    d.adjusted (c (Q.plan.a i)) ≤ (1+(Column.u:ℝ))*d.s (P.site i).level*(1+ratio) ∧
    d.adjusted (c (Q.plan.b i)) ≤ (1+(Column.u:ℝ))*d.s (P.site i).level*(1+ratio) ∧
    d.adjusted (c (Q.plan.alt i)) ≤ (1+(Column.u:ℝ))*d.s (P.site i).level*(1+ratio) := by
  obtain ⟨a₁,a₂⟩ := Q.mate_window i
  obtain ⟨b₁,b₂⟩ := Q.second_window i
  obtain ⟨r₁,r₂⟩ := Q.repair_window i
  exact ⟨(d.adjusted_window a₁ a₂).1,(d.adjusted_window a₁ a₂).2,(d.adjusted_window b₁ b₂).2,
    (d.adjusted_window r₁ r₂).2⟩

end Realized


/-- An anchor link lies in the price window of its site. -/
theorem anchor_window {i : Fin P.m} {p A : Piece n} (hp : p ∈ (P.step i).ends)
    (h : A ∈ P.contactsAt i p) :
    d.s (P.site i).level ≤ c (P.anchorLink h) ∧
      c (P.anchorLink h) < d.s ((P.site i).level+1) := by
  have hm := (P.anchorLink_spec h).1
  have hF := (mem_inter.mp hm).2
  have hb := (mem_inter.mp hm).1
  refine ⟨?_,(mem_filter.mp hF).2⟩
  have hpc : p ∈ (P.site i).children := (P.avail i).sub (Region.Step.ends_sub (P.avail i) hp)
  have hAC : A ∈ (P.step i).C := (mem_filter.mp h).1
  obtain ⟨a,_,heq⟩ := (P.avail i).comp
  rw [heq] at hAC
  have hAl : A ∈ (P.step i).live :=
    mem_of_mem_erase (mem_of_mem_erase (RecursiveTSP.Price.Exposure.mem_component.mp hAC).1)
  have hAc : A ∈ (P.site i).children := (P.avail i).sub hAl
  have hne : p ≠ A := ((mem_filter.mp h).2).1
  have hd : Disjoint p A := (P.site i).children_disjoint hpc hAc hne
  exact ((P.site i).mem_children.mp hpc).1.price hd hb

/-- The adjusted cost of an anchor link lies between the adjusted unit and the adjusted unit
times `1 + ratio`: the price parts of `Limits.on` for the kept and reserved anchor links, with
`f, r` their surcharges. -/
theorem anchor_adjusted {i : Fin P.m} {p A : Piece n} (hp : p ∈ (P.step i).ends)
    (h : A ∈ P.contactsAt i p) :
    d.adjusted (c (P.anchorLink h)) =
      (1+(Column.u:ℝ))*d.s (P.site i).level*(1+surcharge (d.s (P.site i).level)
        (c (P.anchorLink h))) ∧
    d.adjusted (c (P.anchorLink h)) ≤ (1+(Column.u:ℝ))*d.s (P.site i).level*(1+ratio) := by
  obtain ⟨h₁,h₂⟩ := P.anchor_window hp h
  exact ⟨d.adjusted_edge h₁ h₂,(d.adjusted_window h₁ h₂).2⟩

end Schedules
end Reservations.Bands
