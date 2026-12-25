import Reservations.SiteAnchorPremise
import Reservations.DeepestVertex

/-!
# Heavy contacts: the farthest-contact argument

Draft lines 4021–4030 and 5226–5237. For a small member `w` with partner `w'` put
`x_w = b_w + m`. When `x_w ≤ θ`, choose an interval neighbour `v` of `w` in `C₀` that is
farthest from `w'`. Deleting `w` and `v`, the component at `w'` keeps every other interval
neighbour and touches both deleted vertices. The alternative step `(w, v)` has outside mass
at most `x_w`, and outside mass plus pair mass at most `x_w` plus the interval mass of `v`.
At a globally maximal step this gives interval mass at least `1 - max(z, f_H) - x_w` on `v`.

In Lean:

* `Step.contactStep s R v` is the alternative step and `contactStep_available` its geometry;
  the farthest choice is `deepest_contact` (from `Deepest.deepest_remaining`, graph distance
  from the partner in place of a rooted spanning tree);
* `Step.xw s R` is `x_w` for the tested member `s.U`: the trial's outside mass plus the
  above-interval mass from `s.U` into `C₀`. The paper's `m = m_i^+` (Draft lines 568, 3894)
  counts above-interval mass from both members to all other children, so it is at least ours
  and our bound is the stronger one;
* `contact_trial`: the two mass inequalities of the alternative;
* `Step.Maximal` is the paper's "globally maximal step": no eligible available step on the same
  live set has a larger rate. `Choice.optimal` compares only steps with the same ends, and
  `Selected` maximizes over preferred trials only under its override, so maximality is a
  hypothesis; `Chosen.maximal` derives it when the override does not apply,
  `Chosen.maximal_of_not_preferred` when the chosen trial is not preferred (Draft line 502),
  and `farthest_contact_chosen` covers the override when the contact is small;
* `farthest_contact_maximal`, `exists_heavy_contact`: the bound and the existence of a heavy
  contact; the partner is handled by the reversed step `swapEnds`;
* for the schedules: `heavy_contactU`, `heavy_contactW`, and with the capacity bounds the
  unique heavy contacts of Draft line 5229 (`unique_heavy_contactU/W`, `..._small`). Sites
  of rate at most `z₁ < κ₀` are low, so with a full local plan they are globally maximal
  (`maximal_of_rate`), and the orientation gives `D' ≥ 0` (`orientGap_nonneg`), which give
  `anchorU_exists_unique`, `anchorW_exists_unique_paper` and the `_small` companions.
-/
noncomputable section

namespace Reservations.Incidence

theorem Policy.threshold_le_fH (k : Policy) (e : ℝ) : k.threshold e ≤ k.fH := by
  unfold Policy.threshold
  split_ifs
  · exact k.ordered.trans k.ordered'
  · exact k.ordered'
  · exact le_rfl

open scoped Classical in
/-- The override of the selection rule `Selected`: some eligible trial reaches `f_H` and some
eligible trial is preferred. Then only preferred trials are compared. -/
def Override (k : Policy) (pool : Finset Trial) : Prop :=
  (∃ j ∈ pool, j.eligible k ∧ k.fH ≤ j.z) ∧ (∃ j ∈ pool, j.eligible k ∧ j.preferred k)

/-- **Comparison at the threshold `f_H` against a maximal trial.** A trial with a small left
excess and outside mass at most `θ` has rate at most `max(z, f_H)`. -/
theorem maximal_cap {k : Policy} {a j : Trial} (hmax : j.eligible k → j.z ≤ a.z)
    (hl : j.left ≤ k.y) (hb : j.b ≤ k.θ) : j.z ≤ max a.z k.fH := by
  by_contra! h
  have hz : k.fH < j.z := lt_of_le_of_lt (le_max_right _ _) h
  exact (lt_of_le_of_lt (le_max_left _ _) h).not_ge
    (hmax ⟨.inl hl,hb,(k.threshold_le_fH _).trans hz.le⟩)

/-- **Comparison at the threshold `f_H` against a selected trial.** Under the override the
alternative must also have a small right excess, so that it is preferred. -/
theorem selected_cap {k : Policy} {pool : Finset Trial} {a j : Trial}
    (hs : Selected k pool a) (hj : j ∈ pool) (hl : j.left ≤ k.y) (hb : j.b ≤ k.θ)
    (hr : Override k pool → j.right ≤ k.y) : j.z ≤ max a.z k.fH := by
  by_contra! h
  have hz : k.fH < j.z := lt_of_le_of_lt (le_max_right _ _) h
  have hza : a.z < j.z := lt_of_le_of_lt (le_max_left _ _) h
  have he : j.eligible k := ⟨.inl hl,hb,(k.threshold_le_fH _).trans hz.le⟩
  have hbest := hs.2.2
  split at hbest
  · rename_i hov
    have hp : j.preferred k := ⟨max_le hl (hr hov),k.ordered'.trans hz.le⟩
    exact hza.not_ge (hbest.2 _ hj he hp)
  · exact hza.not_ge (hbest _ hj he)

end Reservations.Incidence

namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}

/-- The paper's "globally maximal step" (Draft line 4029): no eligible available step on the
same live set has a larger rate. -/
def Maximal (R : Region d) (s : Step n) : Prop :=
  ∀ t : Step n, t.live = s.live → t.Available R →
    (t.trial x).eligible Incidence.paperPolicy → (t.trial x).z ≤ (s.trial x).z

/-- Without the override of the selection rule a chosen step is globally maximal. -/
theorem Chosen.maximal (hc : s.Chosen R)
    (hno : ¬ Incidence.Override Incidence.paperPolicy (pool R s.live)) : s.Maximal R := by
  intro t ht ha he
  have hmem : t.trial x ∈ pool R s.live := (mem_pool R s.live _).mpr ⟨t,ht,ha,rfl⟩
  have hbest := hc.2.2.2
  split at hbest
  · rename_i hov
    exact absurd hov hno
  · exact hbest _ hmem he

/-- **A chosen step that is not preferred is globally maximal** (Draft line 502: at a low site,
or one with only one small member, the rate is globally maximal at that step). Under the
override the chosen trial is preferred. -/
theorem Chosen.maximal_of_not_preferred (hc : s.Chosen R)
    (hp : ¬ (s.trial x).preferred Incidence.paperPolicy) : s.Maximal R := by
  intro t ht ha he
  have hmem : t.trial x ∈ pool R s.live := (mem_pool R s.live _).mpr ⟨t,ht,ha,rfl⟩
  have hbest := hc.2.2.2
  split at hbest
  · exact absurd hbest.1 hp
  · exact hbest _ hmem he

/-- Every vertex of the principal component is reached from the partner once the tested
member is deleted. -/
theorem Available.reach_C (hs : s.Available R) {u : Piece n} (hu : u ∈ s.C) :
    (remaining R.graph (s.live.erase s.U)).Reachable s.V u := by
  obtain ⟨a,_,hC⟩ := hs.comp
  obtain ⟨b,hb,hVb⟩ := hs.touchV
  rw [hC] at hb hu
  obtain ⟨hbL,hab⟩ := mem_component.mp hb
  obtain ⟨_,hau⟩ := mem_component.mp hu
  have hmono := remaining_mono R.graph (erase_subset s.V (s.live.erase s.U))
  have hVL : s.V ∈ s.live.erase s.U := mem_erase.mpr ⟨hs.adj.ne.symm,hs.right⟩
  have hedge : (remaining R.graph (s.live.erase s.U)).Adj s.V b :=
    ⟨hVb,hVL,mem_of_mem_erase hbL⟩
  exact hedge.reachable.trans ((hab.symm.trans hau).mono hmono)

/-- **The farthest contact.** Some interval neighbour `v` of the tested member in the principal
component can be deleted without separating any other interval neighbour from the partner. -/
theorem deepest_contact (hs : s.Available R) :
    ∃ v ∈ s.C, R.graph.Adj s.U v ∧ ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u := by
  obtain ⟨b,hb,hUb⟩ := hs.touchU
  have hN : (s.C.filter (R.graph.Adj s.U)).Nonempty := ⟨b,mem_filter.mpr ⟨hb,hUb⟩⟩
  obtain ⟨v,hv,h⟩ := Deepest.deepest_remaining (s.live.erase s.U)
    (s.C.filter (R.graph.Adj s.U)) hN (fun u hu => hs.reach_C (mem_filter.mp hu).1)
  obtain ⟨hvC,hUv⟩ := mem_filter.mp hv
  exact ⟨v,hvC,hUv,fun u hu hUu hne => h u (mem_filter.mpr ⟨hu,hUu⟩) hne⟩

/-- The alternative step of the farthest-contact argument: keep the tested member, take the
contact `v` as the second member and the component of the partner as principal component. -/
def contactStep (s : Step n) (R : Region d) (v : Piece n) : Step n :=
  ⟨s.live, s.U, v, component R.graph (s.live.erase s.U) v s.V⟩

theorem partner_mem_contact (hs : s.Available R) {v : Piece n} (hv : v ∈ s.C) :
    s.V ∈ (s.contactStep R v).C := by
  have hvr : v ∈ (s.live.erase s.U).erase s.V := hs.C_sub hv
  have hVL : s.V ∈ s.live.erase s.U := mem_erase.mpr ⟨hs.adj.ne.symm,hs.right⟩
  exact mem_component.mpr ⟨mem_erase.mpr ⟨(ne_of_mem_erase hvr).symm,hVL⟩,
    SimpleGraph.Reachable.refl _⟩

/-- **The geometry of the alternative**: deleting the tested member and the contact, the
component of the partner touches both. -/
theorem contactStep_available (hs : s.Available R) {v : Piece n} (hv : v ∈ s.C)
    (hadj : R.graph.Adj s.U v) : (s.contactStep R v).Available R := by
  have hvr : v ∈ (s.live.erase s.U).erase s.V := hs.C_sub hv
  have hvl : v ∈ s.live := mem_of_mem_erase (mem_of_mem_erase hvr)
  have hVL : s.V ∈ s.live.erase s.U := mem_erase.mpr ⟨hs.adj.ne.symm,hs.right⟩
  have hVv : s.V ∈ (s.live.erase s.U).erase v :=
    mem_erase.mpr ⟨(ne_of_mem_erase hvr).symm,hVL⟩
  obtain ⟨b,hb,hvb,hr⟩ := neighbor_of_reachable R.graph (s.live.erase s.U) hVv (hs.reach_C hv)
  exact ⟨hs.sub,hs.left,hvl,hadj,⟨s.V,hVv,rfl⟩,⟨s.V,partner_mem_contact hs hv,hs.adj⟩,
    ⟨b,mem_component.mpr ⟨hb,hr⟩,hvb⟩⟩

/-- The paper's `x_w = b_w + m` for the tested member `w = s.U` (Draft line 4022): the outside
mass of the trial plus the above-interval mass from `w` into the principal component. -/
def xw (s : Step n) (R : Region d) : ℝ := (s.trial x).b + ∑ A ∈ s.C, R.above s.U A

theorem C_children (hs : s.Available R) : s.C ⊆ R.children :=
  fun _ hA => hs.sub (s.rest_sub (hs.C_sub hA))

theorem ne_U_of_C (hs : s.Available R) {A : Piece n} (hA : A ∈ s.C) : s.U ≠ A := fun he =>
  ne_of_mem_erase (mem_of_mem_erase (hs.C_sub hA)) he.symm

/-- Pair mass from the tested member into the principal component, split into interval and
above-interval mass. -/
theorem pair_C (hs : s.Available R) :
    pairSum x s.U (s.C.biUnion id) = ∑ A ∈ s.C, R.link s.U A + ∑ A ∈ s.C, R.above s.U A := by
  rw [← R.union_mass s.U (C_children hs),← sum_add_distrib]
  refine sum_congr rfl fun A hA => ?_
  unfold Region.above Region.mass
  rw [ite_eq_right (ne_U_of_C hs hA)]
  ring

/-- Interval mass into the principal component sits on the interval neighbours. -/
theorem link_C (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v) :
    ∑ A ∈ s.C, R.link s.U A =
      R.link s.U v + ∑ A ∈ (s.C.filter (R.graph.Adj s.U)).erase v, R.link s.U A := by
  rw [add_sum_erase _ _ (mem_filter.mpr ⟨hv,hadj⟩)]
  refine (sum_filter_of_ne fun A _ hne => ?_).symm
  by_contra h
  exact hne (R.link_zero h)

/-- **The key inequality**: the principal component of the alternative contains the partner
and every other interval neighbour. -/
theorem contact_key (hx : x ∈ subtourLP n) (hs : s.Available R) {v : Piece n}
    (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v)
    (hfar : ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u) :
    pairSum x s.U s.V + ∑ A ∈ s.C, R.link s.U A ≤
      pairSum x s.U ((s.contactStep R v).C.biUnion id) + R.link s.U v := by
  set N := (s.C.filter (R.graph.Adj s.U)).erase v
  have hsubC : (s.contactStep R v).C ⊆ R.children := fun A hA =>
    hs.sub (mem_of_mem_erase (mem_of_mem_erase ((mem_component.mp hA).1)))
  have hVN : s.V ∉ N := fun h =>
    ne_of_mem_erase (hs.C_sub (mem_filter.mp (mem_of_mem_erase h)).1) rfl
  have hins : insert s.V N ⊆ (s.contactStep R v).C := by
    intro A hA
    rcases mem_insert.mp hA with rfl|hA
    · exact partner_mem_contact hs hv
    obtain ⟨hne,hA⟩ := mem_erase.mp hA
    obtain ⟨hAC,hUA⟩ := mem_filter.mp hA
    have hAr : A ∈ (s.live.erase s.U).erase s.V := hs.C_sub hAC
    exact mem_component.mpr ⟨mem_erase.mpr ⟨hne,mem_of_mem_erase hAr⟩,hfar A hAC hUA hne⟩
  have h1 : pairSum x s.U s.V + ∑ A ∈ N, pairSum x s.U A ≤
      pairSum x s.U ((s.contactStep R v).C.biUnion id) := by
    rw [← R.union_mass s.U hsubC,← sum_insert hVN]
    exact sum_le_sum_of_subset_of_nonneg hins fun _ _ _ => pairSum_nonneg hx.1 _ _
  have h2 : ∑ A ∈ N, R.link s.U A ≤ ∑ A ∈ N, pairSum x s.U A := by
    refine sum_le_sum fun A hA => ?_
    have hAC := (mem_filter.mp (mem_of_mem_erase hA)).1
    have hle := R.link_le hx (hs.sub hs.left) (C_children hs hAC)
    unfold Region.mass at hle
    rwa [ite_eq_right (ne_U_of_C hs hAC)] at hle
  rw [link_C hv hadj]
  linarith

/-- **The masses of the alternative** (Draft lines 4026–4029): its outside mass is at most
`x_w`, and its outside mass plus pair mass is at most `x_w` plus the interval mass of the
contact. -/
theorem contact_trial (hx : x ∈ subtourLP n) (hs : s.Available R) {v : Piece n}
    (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v)
    (hfar : ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u) :
    ((s.contactStep R v).trial x).b ≤ s.xw R ∧
      ((s.contactStep R v).trial x).x + ((s.contactStep R v).trial x).b ≤
        s.xw R + R.link s.U v := by
  have key := contact_key hx hs hv hadj hfar
  have hpc := pair_C (x := x) hs
  have hlv : R.link s.U v ≤ pairSum x s.U v := by
    have hle := R.link_le hx (hs.sub hs.left) (C_children hs hv)
    unfold Region.mass at hle
    rwa [ite_eq_right (ne_U_of_C hs hv)] at hle
  have tb : ((s.contactStep R v).trial x).b = cutSum x s.U - pairSum x s.U v -
      pairSum x s.U ((s.contactStep R v).C.biUnion id) := rfl
  have tx : ((s.contactStep R v).trial x).x = pairSum x s.U v := rfl
  have sb : (s.trial x).b = cutSum x s.U - pairSum x s.U s.V - pairSum x s.U (s.C.biUnion id) :=
    rfl
  unfold xw
  rw [tb,tx,sb]
  constructor <;> linarith

/-- The rate of the alternative is at least `1 - x_w` less the interval mass of the contact. -/
theorem contact_rate (hx : x ∈ subtourLP n) (hs : s.Available R) {v : Piece n}
    (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v)
    (hfar : ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u) :
    1 - s.xw R - R.link s.U v ≤ ((s.contactStep R v).trial x).z := by
  have h := (contact_trial hx hs hv hadj hfar).2
  unfold Incidence.Trial.z
  linarith

/-- **Farthest contact at a globally maximal step** (Draft line 4030). The step `s` tests the
member `s.U`; `s₀` is the globally maximal step on the same live set (`s` itself, or `s₀` with
its ends exchanged when the partner is tested). -/
theorem farthest_contact_maximal (hx : x ∈ subtourLP n) (hs : s.Available R) {s₀ : Step n}
    (hlive : s.live = s₀.live) (hmax : s₀.Maximal R)
    (hsmall : cutSum x s.U - 2 ≤ Incidence.paperPolicy.y)
    (hθ : s.xw R ≤ Incidence.paperPolicy.θ) {v : Piece n}
    (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v)
    (hfar : ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u) :
    1 - max (s₀.trial x).z Incidence.paperPolicy.fH - s.xw R ≤ R.link s.U v := by
  have hb := (contact_trial hx hs hv hadj hfar).1
  have hz := contact_rate hx hs hv hadj hfar
  have hcap := Incidence.maximal_cap
    (hmax (s.contactStep R v) hlive (contactStep_available hs hv hadj)) hsmall (hb.trans hθ)
  linarith

/-- **Farthest contact at a chosen step.** Under the override of the selection rule the
contact must be small too. -/
theorem farthest_contact_chosen (hx : x ∈ subtourLP n) (hs : s.Available R) {s₀ : Step n}
    (hlive : s.live = s₀.live) (hc : s₀.Chosen R)
    (hsmall : cutSum x s.U - 2 ≤ Incidence.paperPolicy.y)
    (hθ : s.xw R ≤ Incidence.paperPolicy.θ) {v : Piece n}
    (hv : v ∈ s.C) (hadj : R.graph.Adj s.U v)
    (hfar : ∀ u ∈ s.C, R.graph.Adj s.U u → u ≠ v →
      (remaining R.graph ((s.live.erase s.U).erase v)).Reachable s.V u)
    (hr : Incidence.Override Incidence.paperPolicy (pool R s₀.live) →
      cutSum x v - 2 ≤ Incidence.paperPolicy.y) :
    1 - max (s₀.trial x).z Incidence.paperPolicy.fH - s.xw R ≤ R.link s.U v := by
  have hb := (contact_trial hx hs hv hadj hfar).1
  have hz := contact_rate hx hs hv hadj hfar
  have hmem : (s.contactStep R v).trial x ∈ pool R s₀.live :=
    (mem_pool R s₀.live _).mpr ⟨s.contactStep R v,hlive,contactStep_available hs hv hadj,rfl⟩
  have hcap := Incidence.selected_cap hc.2 hmem hsmall (hb.trans hθ) hr
  linarith

/-- **A heavy contact exists** at a globally maximal step: some interval neighbour of the
tested member in the principal component carries interval mass `1 - max(z, f_H) - x_w`. -/
theorem exists_heavy_contact (hx : x ∈ subtourLP n) (hs : s.Available R) {s₀ : Step n}
    (hlive : s.live = s₀.live) (hmax : s₀.Maximal R)
    (hsmall : cutSum x s.U - 2 ≤ Incidence.paperPolicy.y)
    (hθ : s.xw R ≤ Incidence.paperPolicy.θ) :
    ∃ v ∈ s.C, R.graph.Adj s.U v ∧
      1 - max (s₀.trial x).z Incidence.paperPolicy.fH - s.xw R ≤ R.link s.U v := by
  obtain ⟨v,hv,hadj,hfar⟩ := deepest_contact hs
  exact ⟨v,hv,hadj,farthest_contact_maximal hx hs hlive hmax hsmall hθ hv hadj hfar⟩

/-- `x_w` is at most the outside mass plus all above-interval mass of the tested member
(`Region.up`), which the paper's `m = m_i^+` includes. -/
theorem xw_le_up (hx : x ∈ subtourLP n) (hs : s.Available R) :
    s.xw R ≤ (s.trial x).b + R.up s.U := by
  unfold xw Region.up
  have := sum_le_sum_of_subset_of_nonneg (C_children hs)
    (fun B hB _ => R.above_nn hx (hs.sub hs.left) hB)
  linarith

/-- The step with its two members exchanged: it tests the partner. -/
def swapEnds (s : Step n) : Step n := ⟨s.live, s.V, s.U, s.C⟩

theorem Available.swapEnds (hs : s.Available R) : s.swapEnds.Available R := by
  obtain ⟨a,ha,hC⟩ := hs.comp
  have hr : (s.live.erase s.V).erase s.U = (s.live.erase s.U).erase s.V := erase_right_comm
  refine ⟨hs.sub,hs.right,hs.left,hs.adj.symm,⟨a,?_,?_⟩,hs.touchV,hs.touchU⟩
  · change a ∈ (s.live.erase s.V).erase s.U
    rw [hr]
    exact ha
  · change s.C = component R.graph (s.live.erase s.V) s.U a
    rw [hC]
    unfold component
    rw [hr]

/-- **A heavy contact of the partner** at a globally maximal step. Here `x_W` is
`s.swapEnds.xw R`: the partner's outside mass `b_W` plus its above-interval mass into `C₀`. -/
theorem exists_heavy_contact_partner (hx : x ∈ subtourLP n) (hs : s.Available R)
    (hmax : s.Maximal R) (hsmall : cutSum x s.V - 2 ≤ Incidence.paperPolicy.y)
    (hθ : s.swapEnds.xw R ≤ Incidence.paperPolicy.θ) :
    ∃ v ∈ s.C, R.graph.Adj s.V v ∧
      1 - max (s.trial x).z Incidence.paperPolicy.fH - s.swapEnds.xw R ≤ R.link s.V v :=
  exists_heavy_contact hx hs.swapEnds rfl hmax hsmall hθ

end Reservations.Bands.Region.Step

namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n} (P : Schedules d hx)

/-- With a full local plan the step of a site is chosen by the selection rule. -/
theorem step_chosen {i : Fin P.m} (hq : (P.localPlan (P.site i)).Full) :
    (P.step i).Chosen (P.site i) :=
  hq.1 _ (P.in_plan i)

/-- The outside mass of the step's trial is the step's `b`. -/
theorem trial_b_eq (i : Fin P.m) : ((P.step i).trial x).b = (P.step i).b x := by
  have hpm := P.principal_mass i
  have hUV := sum_betweenEdges x (P.UV_disjoint i)
  have hUC := sum_betweenEdges x (P.principal_disjoint_U i)
  have sb : ((P.step i).trial x).b = cutSum x (P.step i).U -
      pairSum x (P.step i).U (P.step i).V - pairSum x (P.step i).U (P.C i) := rfl
  have hr : (P.step i).rate x = 1 - (P.step i).z x - (P.step i).b x := rfl
  have hz : (P.step i).z x = ∑ e ∈ betweenEdges (P.step i).U (P.step i).V, x e := rfl
  rw [sb]
  linarith

/-- The rate of the trial is the step's rate (the paper's `z`). -/
theorem trial_z_eq (i : Fin P.m) : ((P.step i).trial x).z = (P.step i).rate x := by
  have hb := P.trial_b_eq i
  have hUV := sum_betweenEdges x (P.UV_disjoint i)
  have hz : ((P.step i).trial x).z = 1 - ((P.step i).trial x).x - ((P.step i).trial x).b := rfl
  have hx' : ((P.step i).trial x).x = pairSum x (P.step i).U (P.step i).V := rfl
  have hr : (P.step i).rate x = 1 - (P.step i).z x - (P.step i).b x := rfl
  have hzz : (P.step i).z x = ∑ e ∈ betweenEdges (P.step i).U (P.step i).V, x e := rfl
  linarith

/-- The outside mass of the reversed trial is the partner's outside mass `b_W`. -/
theorem swap_trial_b (i : Fin P.m) :
    ((P.step i).swapEnds.trial x).b = P.outsideW (x := x) i := by
  have hpm := P.principal_massW i
  have hVC := sum_betweenEdges x (P.principal_disjoint_V i)
  have hUV := sum_betweenEdges x (P.UV_disjoint i)
  have sb : ((P.step i).swapEnds.trial x).b = cutSum x (P.step i).V -
      pairSum x (P.step i).V (P.step i).U - pairSum x (P.step i).V (P.C i) := rfl
  have hz : (P.step i).z x = ∑ e ∈ betweenEdges (P.step i).U (P.step i).V, x e := rfl
  rw [sb,pairSum_comm x (P.step i).V (P.step i).U]
  linarith

/-- `x_U = b + m_U` at site `i`. -/
theorem xw_U (i : Fin P.m) : (P.step i).xw (P.site i) =
    (P.step i).b x + ∑ A ∈ (P.step i).C, (P.site i).above (P.step i).U A := by
  unfold Region.Step.xw
  rw [P.trial_b_eq i]

/-- `x_W = b_W + m_W` at site `i`. -/
theorem xw_W (i : Fin P.m) : (P.step i).swapEnds.xw (P.site i) =
    P.outsideW (x := x) i + ∑ A ∈ (P.step i).C, (P.site i).above (P.step i).V A := by
  unfold Region.Step.xw
  rw [P.swap_trial_b i]
  rfl

/-- **The orientation `D' ≥ 0`** (Draft line 3900) holds at every step of the schedules: the
step's orientation has the larger rate of its two orientations (`Choice.optimal`). -/
theorem orientGap_nonneg (i : Fin P.m) : 0 ≤ P.orientGap (x := x) i := by
  have hends : (P.step i).swapEnds.ends = (P.step i).ends := by
    show ({(P.step i).V, (P.step i).U} : Finset (Piece n)) = {(P.step i).U, (P.step i).V}
    exact Finset.pair_comm _ _
  have hopt := (P.selected i).optimal (P.step i).swapEnds rfl (P.avail i).swapEnds hends
  have hb := P.trial_b_eq i
  have hbw := P.swap_trial_b i
  have hz1 : ((P.step i).swapEnds.trial x).z =
      1 - pairSum x (P.step i).V (P.step i).U - ((P.step i).swapEnds.trial x).b := rfl
  have hz2 : ((P.step i).trial x).z =
      1 - pairSum x (P.step i).U (P.step i).V - ((P.step i).trial x).b := rfl
  rw [pairSum_comm x (P.step i).V (P.step i).U] at hz1
  unfold orientGap
  linarith

/-- At rate at most `z₁ = f + 0.0044` the threshold `max(z, f_H)` is `f_H`. -/
theorem max_rate_fH {i : Fin P.m} (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044) :
    max ((P.step i).trial x).z Incidence.paperPolicy.fH = (Column.fH:ℝ) := by
  have hf : ((Column.f + 0.0044 : ℚ):ℝ) ≤ ((Column.fH:ℚ):ℝ) := by
    exact_mod_cast (by norm_num [Column.f,Column.fH] : Column.f + 0.0044 ≤ Column.fH)
  push_cast at hf
  rw [P.trial_z_eq i]
  exact max_eq_right (hr.trans hf)

theorem theta_ge {t : ℚ} (h : t ≤ Column.theta) : (t:ℝ) ≤ Incidence.paperPolicy.θ := by
  show (t:ℝ) ≤ ((Column.theta:ℚ):ℝ)
  exact_mod_cast h

theorem y_ge {t : ℚ} (h : t ≤ Column.y) : (t:ℝ) ≤ Incidence.paperPolicy.y := by
  show (t:ℝ) ≤ ((Column.y:ℚ):ℝ)
  exact_mod_cast h

/-- **Sites of rate at most `z₁` are globally maximal.** With a full local plan the step is
chosen; its rate is below `κ₀`, so it is low and not preferred (Draft line 502). -/
theorem maximal_of_rate {i : Fin P.m} (hq : (P.localPlan (P.site i)).Full)
    (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044) : (P.step i).Maximal (P.site i) := by
  refine (P.step_chosen hq).maximal_of_not_preferred fun hp => ?_
  have hk : ((Column.f + 0.0044 : ℚ):ℝ) < ((Column.k0:ℚ):ℝ) := by
    exact_mod_cast (by norm_num [Column.f,Column.k0] : Column.f + 0.0044 < Column.k0)
  push_cast at hk
  have h2 : Incidence.paperPolicy.κ₀ ≤ ((P.step i).trial x).z := hp.2
  have hκ : Incidence.paperPolicy.κ₀ = (Column.k0:ℝ) := rfl
  rw [P.trial_z_eq i,hκ] at h2
  linarith

/-- **A heavy contact of the tested member** (Draft lines 4030 and 5231): at a globally maximal
step with rate at most `z₁`, a small member with `x_U ≤ X ≤ θ` has a contact of interval mass
at least `1 - f_H - X`. -/
theorem heavy_contactU (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (hsmall : cutSum x (P.step i).U - 2 ≤ Incidence.paperPolicy.y)
    {X : ℝ} (hX : (P.step i).xw (P.site i) ≤ X) (hθ : X ≤ Incidence.paperPolicy.θ) :
    ∃ A ∈ P.contactsAt i (P.step i).U,
      1 - (Column.fH:ℝ) - X ≤ (P.site i).link (P.step i).U A := by
  obtain ⟨v,hv,hadj,hb⟩ :=
    Region.Step.exists_heavy_contact hxlp (P.avail i) rfl hmax hsmall (hX.trans hθ)
  rw [P.max_rate_fH hr] at hb
  exact ⟨v,mem_filter.mpr ⟨hv,hadj⟩,by linarith⟩

/-- **A heavy contact of the partner**, with `x_W = b_W + m_W ≤ X ≤ θ`. -/
theorem heavy_contactW (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (hsmall : cutSum x (P.step i).V - 2 ≤ Incidence.paperPolicy.y)
    {X : ℝ} (hX : (P.step i).swapEnds.xw (P.site i) ≤ X) (hθ : X ≤ Incidence.paperPolicy.θ) :
    ∃ A ∈ P.contactsAt i (P.step i).V,
      1 - (Column.fH:ℝ) - X ≤ (P.site i).link (P.step i).V A := by
  obtain ⟨v,hv,hadj,hb⟩ :=
    Region.Step.exists_heavy_contact_partner hxlp (P.avail i) hmax hsmall (hX.trans hθ)
  rw [P.max_rate_fH hr] at hb
  exact ⟨v,mem_filter.mpr ⟨hv,hadj⟩,by linarith⟩

/-- **The anchor of the tested member, first case of Draft line 5231**: with `x_U ≤ 0.05` at a
site of `AnchorClass`, exactly one contact carries interval mass `1 - f_H - 0.05`. -/
theorem unique_heavy_contactU (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hc : P.AnchorClass i)
    (hX : (P.step i).xw (P.site i) ≤ 0.05) :
    ∃! A, A ∈ P.contactsAt i (P.step i).U ∧
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).U A := by
  have hθ : ((0.05:ℚ):ℝ) ≤ Incidence.paperPolicy.θ :=
    theta_ge (by norm_num [Column.theta])
  have hy : ((0.23:ℚ):ℝ) ≤ Incidence.paperPolicy.y := y_ge (by norm_num [Column.y])
  push_cast at hθ hy
  obtain ⟨A,hA,hm⟩ := P.heavy_contactU hxlp hmax hc.rate_le (hc.excess_le.trans hy) hX hθ
  exact ⟨A,⟨hA,hm⟩,fun B hB => P.anchor_unique_of_class hxlp hc hB.1 hA hB.2 hm⟩

/-- **The anchor of the partner, first case of Draft line 5231**: with `x_W ≤ 0.05` at a site
of `AnchorClassW`. -/
theorem unique_heavy_contactW (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hc : P.AnchorClassW i)
    (hsmall : cutSum x (P.step i).V - 2 ≤ Incidence.paperPolicy.y)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.05) :
    ∃! A, A ∈ P.contactsAt i (P.step i).V ∧
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).V A := by
  have hθ : ((0.05:ℚ):ℝ) ≤ Incidence.paperPolicy.θ :=
    theta_ge (by norm_num [Column.theta])
  push_cast at hθ
  obtain ⟨A,hA,hm⟩ := P.heavy_contactW hxlp hmax hc.rate_le hsmall hX hθ
  exact ⟨A,⟨hA,hm⟩,fun B hB => P.anchorW_unique_of_class hxlp hc hB.1 hA hB.2 hm⟩

/-- **The anchor of the tested member, second case of Draft line 5234**: excess at most `0.10`
and `x_U ≤ 0.063`. -/
theorem unique_heavy_contactU_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).U - 2 ≤ 0.10) (hX : (P.step i).xw (P.site i) ≤ 0.063) :
    ∃! A, A ∈ P.contactsAt i (P.step i).U ∧
      1 - (Column.fH:ℝ) - 0.063 ≤ (P.site i).link (P.step i).U A := by
  have hθ : ((0.063:ℚ):ℝ) ≤ Incidence.paperPolicy.θ :=
    theta_ge (by norm_num [Column.theta])
  have hy : ((0.10:ℚ):ℝ) ≤ Incidence.paperPolicy.y := y_ge (by norm_num [Column.y])
  push_cast at hθ hy
  obtain ⟨A,hA,hm⟩ := P.heavy_contactU hxlp hmax hr (he.trans hy) hX hθ
  exact ⟨A,⟨hA,hm⟩,fun B hB => P.anchorU_unique_small hxlp hr he hB.1 hA hB.2 hm⟩

/-- **The anchor of the partner, second case of Draft line 5234**: excess at most `0.10`,
orientation `D' ≥ 0` and `x_W ≤ 0.063`. -/
theorem unique_heavy_contactW_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hmax : (P.step i).Maximal (P.site i)) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).V - 2 ≤ 0.10) (ho : 0 ≤ P.orientGap (x := x) i)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.063) :
    ∃! A, A ∈ P.contactsAt i (P.step i).V ∧
      1 - (Column.fH:ℝ) - 0.063 ≤ (P.site i).link (P.step i).V A := by
  have hθ : ((0.063:ℚ):ℝ) ≤ Incidence.paperPolicy.θ :=
    theta_ge (by norm_num [Column.theta])
  have hy : ((0.10:ℚ):ℝ) ≤ Incidence.paperPolicy.y := y_ge (by norm_num [Column.y])
  push_cast at hθ hy
  obtain ⟨A,hA,hm⟩ := P.heavy_contactW hxlp hmax hr (he.trans hy) hX hθ
  exact ⟨A,⟨hA,hm⟩,fun B hB => P.anchorW_unique_small hxlp hr he ho hB.1 hA hB.2 hm⟩

/-- **Draft lines 5229–5233 for the tested member, from the schedules alone**: with a full
local plan, at a site of `AnchorClass` with `x_U ≤ 0.05`, exactly one contact carries interval
mass `1 - f_H - 0.05`. -/
theorem anchorU_exists_unique (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hc : P.AnchorClass i)
    (hX : (P.step i).xw (P.site i) ≤ 0.05) :
    ∃! A, A ∈ P.contactsAt i (P.step i).U ∧
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).U A :=
  P.unique_heavy_contactU hxlp (P.maximal_of_rate hq hc.rate_le) hc hX

/-- **Draft lines 5229–5233 for the partner, from the schedules alone.** -/
theorem anchorW_exists_unique (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hc : P.AnchorClassW i)
    (hsmall : cutSum x (P.step i).V - 2 ≤ Incidence.paperPolicy.y)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.05) :
    ∃! A, A ∈ P.contactsAt i (P.step i).V ∧
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).V A :=
  P.unique_heavy_contactW hxlp (P.maximal_of_rate hq hc.rate_le) hc hsmall hX

/-- **Draft lines 5229–5233 for the partner from the paper's own premises**: rate at most
`z₁`, `e(W) ≤ 0.23` and `x_W ≤ 0.05`. The partner is then small, the orientation gives
`D' ≥ 0` (`orientGap_nonneg`) and `AnchorClassW` holds by `anchorClassW_of_paper`. -/
theorem anchorW_exists_unique_paper (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).V - 2 ≤ 0.23)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.05) :
    ∃! A, A ∈ P.contactsAt i (P.step i).V ∧
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).V A := by
  have hy : ((0.23:ℚ):ℝ) ≤ Incidence.paperPolicy.y := y_ge (by norm_num [Column.y])
  push_cast at hy
  exact P.anchorW_exists_unique hxlp hq (P.anchorClassW_of_paper hr he (P.orientGap_nonneg i))
    (he.trans hy) hX

/-- **Draft line 5234 for the tested member, from the schedules alone.** -/
theorem anchorU_exists_unique_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).U - 2 ≤ 0.10) (hX : (P.step i).xw (P.site i) ≤ 0.063) :
    ∃! A, A ∈ P.contactsAt i (P.step i).U ∧
      1 - (Column.fH:ℝ) - 0.063 ≤ (P.site i).link (P.step i).U A :=
  P.unique_heavy_contactU_small hxlp (P.maximal_of_rate hq hr) hr he hX

/-- **Draft line 5234 for the partner, from the schedules alone** (`D' ≥ 0` by
`orientGap_nonneg`). -/
theorem anchorW_exists_unique_small (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).V - 2 ≤ 0.10)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.063) :
    ∃! A, A ∈ P.contactsAt i (P.step i).V ∧
      1 - (Column.fH:ℝ) - 0.063 ≤ (P.site i).link (P.step i).V A :=
  P.unique_heavy_contactW_small hxlp (P.maximal_of_rate hq hr) hr he (P.orientGap_nonneg i) hX

/-- **An anchor from a heavy final contact.** The farthest-contact argument gives a heavy
contact; when it is final it is an `Anchor`. The paper treats a required contact removed later
separately (Draft lines 5046 and 5107). -/
def anchorOfHeavy {i : Fin P.m} {p : Piece n} {M : ℝ} {A : Piece n}
    (hA : A ∈ P.contactsAt i p) (hm : M ≤ (P.site i).link p A)
    (hf : A ∈ (P.localPlan (P.site i)).final) : P.Anchor i p M :=
  ⟨A,mem_filter.mpr ⟨hA,hf⟩,hm⟩

/-- **The anchor of the tested member exists** (Draft lines 5229–5233) once its heavy contact
is final; it is unique by `Anchor.unique_of_class`. -/
theorem anchorU_nonempty (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hc : P.AnchorClass i)
    (hX : (P.step i).xw (P.site i) ≤ 0.05)
    (hfinal : ∀ A ∈ P.contactsAt i (P.step i).U,
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).U A →
        A ∈ (P.localPlan (P.site i)).final) :
    Nonempty (P.Anchor i (P.step i).U (1 - (Column.fH:ℝ) - 0.05)) := by
  obtain ⟨A,⟨hA,hm⟩,-⟩ := P.anchorU_exists_unique hxlp hq hc hX
  exact ⟨P.anchorOfHeavy hA hm (hfinal A hA hm)⟩

/-- **The anchor of the partner exists** (Draft lines 5229–5233, from the paper's premises)
once its heavy contact is final; it is unique by `AnchorW.unique_of_class`. -/
theorem anchorW_nonempty (hxlp : x ∈ subtourLP n) {i : Fin P.m}
    (hq : (P.localPlan (P.site i)).Full) (hr : (P.step i).rate x ≤ (Column.f:ℝ) + 0.0044)
    (he : cutSum x (P.step i).V - 2 ≤ 0.23)
    (hX : (P.step i).swapEnds.xw (P.site i) ≤ 0.05)
    (hfinal : ∀ A ∈ P.contactsAt i (P.step i).V,
      1 - (Column.fH:ℝ) - 0.05 ≤ (P.site i).link (P.step i).V A →
        A ∈ (P.localPlan (P.site i)).final) :
    Nonempty (P.Anchor i (P.step i).V (1 - (Column.fH:ℝ) - 0.05)) := by
  obtain ⟨A,⟨hA,hm⟩,-⟩ := P.anchorW_exists_unique_paper hxlp hq hr he hX
  exact ⟨P.anchorOfHeavy hA hm (hfinal A hA hm)⟩

end Reservations.Bands.Schedules
