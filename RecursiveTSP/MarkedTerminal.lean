import RecursiveTSP.TerminalPair

/-! Bounds on the maximum charge at a marked bundle. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {laws : ∀ h, BoundaryLaw μ (links h).data} {hx : x ∈ subtourLP n}
  {S U V P Q : Shore n} {F G : Labels n}

theorem Terminal.control (s : Terminal d r links S P) (a : Actual d links)
    (laws : ∀ h, BoundaryLaw μ (links h).data) :
    μ.expect (pay links laws a.hx S) ≤ beta * 0.115 * 0.64 := by
  exact (s.mean a laws).trans (mul_le_mul_of_nonneg_left (by linarith only [s.mass a])
    (mul_nonneg beta_pos.le (by norm_num)))

theorem max_pay (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) (S U : Shore n) :
    μ.expect (fun T => max (pay links laws hx S T) (pay links laws hx U T)) ≤
      μ.expect (pay links laws hx S) + μ.expect (pay links laws hx U) := by
  rw [← μ.expect_add]
  exact avg_mono μ fun T _ => max_le (le_add_of_nonneg_right (charge_nonneg _ _ _ _ _ _))
    (le_add_of_nonneg_left (charge_nonneg _ _ _ _ _ _))

theorem inside_interface {e : Sym2 (Fin n)} (he : e ∈ cutEdges S)
    (hp : ∀ v ∈ e, v ∈ P) : e ∈ interface P S := by
  obtain ⟨u,hu,v,hv,rfl⟩ := mem_cutEdges_iff'.mp he
  exact mem_betweenEdges_pair.mpr (.inr ⟨mem_sdiff.mpr ⟨hp _ (by simp),hv⟩,
    mem_inter.mpr ⟨hp _ (by simp),hu⟩⟩)

theorem small_remainder (s : Terminal d r links S P) (t : Terminal d r links U P)
    (a : Actual d links) (hd : Disjoint S U) (hf : F ⊆ interface P S)
    (hg : F ⊆ interface P U) (hm : 0.9915 ≤ ∑ e ∈ F, x e)
    (hne : P ∩ U ≠ P \ S) :
    (∑ e ∈ active links S, x e) + (∑ e ∈ active links U, x e) ≤ 1.019 := by
  have hs : (P \ (S ∪ U)).Nonempty := by
    refine sdiff_nonempty.mpr fun h => hne ?_
    refine Subset.antisymm (fun i hi => mem_sdiff.mpr ⟨(mem_inter.mp hi).1,
      fun hh => disjoint_left.mp hd hh (mem_inter.mp hi).2⟩) (fun i hi => ?_)
    exact mem_inter.mpr ⟨(mem_sdiff.mp hi).1,
      (mem_union.mp (h (mem_sdiff.mp hi).1)).resolve_left (mem_sdiff.mp hi).2⟩
  have hw : SplitWitness r (S ∪ U) P := ⟨hs,
    s.split.split.second.mono (inter_subset_inter_left subset_union_left),s.split.split.avoid⟩
  have hb : 0.9985 ≤ ∑ e ∈ interface P (S ∪ U), x e := by
    linarith only [hw.interface_mass a.hx,(node_bounds a.hx a.h₁ s.split.node).2]
  have hsub : interface P (S ∪ U) ⊆ (interface P S \ F) ∪ (interface P U \ F) := by
    intro e he
    have hend := interface_ends he
    obtain ⟨i,hi,j,hj,rfl⟩ := mem_cutEdges_iff'.mp (interface_subset _ _ he)
    simp only [mem_union,not_or] at hj
    rcases mem_union.mp hi with hi | hi
    · refine mem_union_left _ (mem_sdiff.mpr
        ⟨inside_interface (mem_cutEdges_pair.mpr (.inl ⟨hi,hj.1⟩)) hend,fun h => ?_⟩)
      rcases mem_cutEdges_pair.mp (interface_subset _ _ (hg h)) with h'|h'
      · exact disjoint_left.mp hd hi h'.1
      exact hj.2 h'.1
    · refine mem_union_right _ (mem_sdiff.mpr
        ⟨inside_interface (mem_cutEdges_pair.mpr (.inl ⟨hi,hj.2⟩)) hend,fun h => ?_⟩)
      rcases mem_cutEdges_pair.mp (interface_subset _ _ (hf h)) with h'|h'
      · exact disjoint_left.mp hd h'.1 hi
      exact hj.1 h'.1
  have hsum : (∑ e ∈ (interface P S \ F) ∪ (interface P U \ F), x e) +
      (∑ e ∈ (interface P S \ F) ∩ (interface P U \ F), x e) =
      (∑ e ∈ interface P S \ F, x e) + ∑ e ∈ interface P U \ F, x e := sum_union_inter
  have hn := sum_nonneg (s := (interface P S \ F) ∩ (interface P U \ F))
    (fun e _ => a.hx.1 e)
  have h1 := sum_sdiff (f := x) (interface_subset P S)
  have h2 := sum_sdiff (f := x) (interface_subset P U)
  rw [← cutSum] at h1 h2
  linarith only [s.small.mass,t.small.mass,hm,hb,sum_lower a.hx hsub,hsum,hn,
    sum_sdiff (f := x) hf,sum_sdiff (f := x) hg,h1,h2,
    sum_lower a.hx (s.active_subset a),sum_lower a.hx (t.active_subset a)]

def Claims (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (H : Labels n) (S : Shore n) : Prop :=
  (∃ P, Terminal d r links S P ∧ H ⊆ interface P S) ∨
  μ.expect (pay links laws hx S) ≤ beta*0.115*0.03

theorem Claims.control (h : Claims d links laws hx F S) (a : Actual d links) :
    μ.expect (pay links laws hx S) ≤ beta*0.115*0.64 := by
  rcases h with ⟨P,s,_⟩ | ht
  · exact s.control a laws
  linarith only [ht,beta_pos]

theorem claims_max (a : Actual d links) (pc : PeakControl d links laws hx)
    (hf : F ∈ B.family) (hd : Disjoint S U) (hs : Claims d links laws hx F S)
    (hu : Claims d links laws hx F U) :
    ∃ z, TerminalEstimate z ∧
      μ.expect (fun T => max (pay links laws hx S T) (pay links laws hx U T)) ≤ beta*0.115*z := by
  have hl := hs.control a
  have hr := hu.control a
  have hb := max_pay links laws hx S U
  rcases hs with ⟨P,s,h1⟩ | hs
  case inr => exact ⟨0.67,.inl le_rfl,by linarith only [hs,hr,hb]⟩
  rcases hu with ⟨Q,t,h2⟩ | hu
  case inr => exact ⟨0.67,.inl le_rfl,by linarith only [hu,hl,hb]⟩
  have hm := B.mass F hf
  have hn : F.Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h,sum_empty] at hm
    norm_num at hm
  obtain ⟨e,he⟩ := hn
  have hh := s.split.parent_eq t.split (h1 he) (h2 he)
  subst Q
  by_cases hc : P ∩ U = P \ S
  · obtain ⟨w,hw,he'⟩ := pc s t hc
    exact ⟨w,.inr hw,he'⟩
  refine ⟨0.67,.inl le_rfl,hb.trans ((add_le_add (s.mean a laws) (t.mean a laws)).trans ?_)⟩
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith only [small_remainder s t a hd h1 h2 hm hc])
    (mul_nonneg beta_pos.le (by norm_num))

def portion (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (H : Labels n) (S : Shore n) (T : Labels n) :=
  if Claims d links laws hx H S then pay links laws hx S T else 0

def marked (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (H : Labels n) : ShorePair n :=
  if h : H ∈ B.family then
    let j : ↥B.family := ⟨H,h⟩
    ⟨(links j).U,(links j).V,portion d links laws hx H (links j).U,
      portion d links laws hx H (links j).V,
      fun _ => ite_nonneg (charge_nonneg _ _ _ _ _ _) le_rfl,
      fun _ => ite_nonneg (charge_nonneg _ _ _ _ _ _) le_rfl⟩
  else zeroGroup n

theorem marked_bound (a : Actual d links) (pc : PeakControl d links laws hx)
    (H : Labels n) (hh : H ∈ B.family) :
    ∃ z, TerminalEstimate z ∧ μ.expect (marked d links laws hx H).peak ≤ beta*0.115*z := by
  let j : ↥B.family := ⟨H,hh⟩
  let S := (links j).U
  let U := (links j).V
  rw [marked,dite_eq_left hh]
  change ∃ z, TerminalEstimate z ∧ μ.expect (fun T => max (portion d links laws hx H S T)
    (portion d links laws hx H U T)) ≤ beta*0.115*z
  by_cases hs : Claims d links laws hx H S
  · by_cases hu : Claims d links laws hx H U
    · simp only [portion,ite_eq_left hs,ite_eq_left hu]
      exact claims_max a pc hh (links j).sep hs hu
    refine ⟨0.64,.inl (by norm_num),(avg_mono μ ?_).trans (hs.control a)⟩
    intro T _
    simp only [portion,ite_eq_left hs,ite_eq_right hu]
    exact max_le le_rfl (charge_nonneg _ _ _ _ _ _)
  by_cases hu : Claims d links laws hx H U
  · refine ⟨0.64,.inl (by norm_num),(avg_mono μ ?_).trans (hu.control a)⟩
    intro T _
    simp only [portion,ite_eq_right hs,ite_eq_left hu]
    exact max_le (charge_nonneg _ _ _ _ _ _) le_rfl
  refine ⟨0,.inl (by norm_num),?_⟩
  simp [portion,hs,hu,TreeDist.expect]

end RecursiveTSP.Classification
