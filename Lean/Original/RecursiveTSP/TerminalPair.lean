import RecursiveTSP.Opposite

/-! Paying at most one unordered terminal partition on a reference edge. -/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical
variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {laws : ∀ h, BoundaryLaw μ (links h).data} {hx : x ∈ subtourLP n}
  {ν : TreeDist n (referencePoint r x)} {S U V P Q : Shore n} {e : Sym2 (Fin n)}
  {R : Labels n}

abbrev pay (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) (S : Shore n) :=
  charge links laws hx S (cutEdges S)

def PeakControl (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n) : Prop :=
  ∀ {P S U}, Terminal d r links S P → Terminal d r links U P → P ∩ U = P \ S →
    ∃ w, Charges.TerminalCases w ∧
      μ.expect (fun T => max (pay links laws hx S T) (pay links laws hx U T)) ≤ beta*0.115*w

def paired (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val) (P S : Shore n) :=
  ∃ U, Terminal d r links U P ∧ P ∩ U = P \ S

def twoGroup (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) (P S U : Shore n) : ShorePair n where
  left := S
  right := U
  one T := pay links laws hx S T / probability ν P S
  two T := pay links laws hx U T / probability ν P S
  one_nn T := div_nonneg (charge_nonneg _ _ _ S _ T) (by
    rw [probability,ν.probEvent_eq_sum]; exact sum_nonneg fun T _ => ite_nonneg (ν.prob_nonneg T) le_rfl)
  two_nn T := div_nonneg (charge_nonneg _ _ _ U _ T) (by
    rw [probability,ν.probEvent_eq_sum]; exact sum_nonneg fun T _ => ite_nonneg (ν.prob_nonneg T) le_rfl)

theorem pair_kept (s : Terminal d r links S P) (t : Terminal d r links U P)
    (h : P ∩ U = P \ S) (a : Actual d links) (ν : TreeDist n (referencePoint r x)) :
    1 - 0.003 - 0.00025 ≤ probability ν P S :=
  pair_probability_of_shores s.split.split a.hx (node_bounds a.hx a.h₁ s.split.node).2
    s.small.mass t.small.mass h (opposite_disjoint s t a h)
    (t.small.avoids.union s.small.avoids).1 ν

theorem two_mean (s : Terminal d r links S P) (t : Terminal d r links U P)
    (h : P ∩ U = P \ S) (a : Actual d links) (ν : TreeDist n (referencePoint r x))
    (pc : PeakControl d links laws hx) :
    ∃ z, UnmarkedEstimate z ∧ μ.expect (twoGroup links laws hx ν P S U).peak ≤ beta*0.115*z := by
  obtain ⟨w,hw,hh⟩ := pc s t h
  have hl := pair_kept s t h a ν
  have hp : 0 < probability ν P S := by linarith
  apply pair_mean hl hw
  refine le_trans (avg_mono μ fun T _ => ?_) hh
  change probability ν P S * max (_ / probability ν P S) (_ / probability ν P S) ≤ _
  rw [mul_max_of_nonneg _ _ hp.le, mul_div_cancel₀ _ hp.ne',mul_div_cancel₀ _ hp.ne']

def required (d : Grid c x) (links : ∀ h : ↥B.family, Link x r h.val)
    (laws : ∀ h, BoundaryLaw μ (links h).data) (hx : x ∈ subtourLP n)
    (ν : TreeDist n (referencePoint r x)) (P S : Shore n) (e : Sym2 (Fin n)) (g : ShorePair n) :=
  (paired d links P S → ∀ T, pay links laws hx S T / probability ν P S ≤ g.bill {e} T S) ∧
  (¬paired d links P S → g = singleGroup links laws hx S (regular links S))

theorem no_compl (s : Small x r S) (t : Small x r U) : Uᶜ ≠ S := by
  intro h
  exact s.avoids.1 (h ▸ mem_compl.mpr t.avoids.1)

theorem two_required (s : Terminal d r links S P) (t : Terminal d r links U P)
    (h : P ∩ U = P \ S) (a : Actual d links) (hR : IsSpanningTree n R)
    (hs : keep P S R) (he : e ∈ interface P S ∩ R)
    (v : Terminal d r links V P) (hv : keep P V R) (hev : e ∈ interface P V ∩ R) :
    required d links laws hx ν P V e (twoGroup links laws hx ν P S U) := by
  have hsub : ({e} : Labels n) ⊆ cutEdges V := singleton_subset_iff.mpr
    (interface_subset P V (mem_inter.mp hev).1)
  rcases retained_partition s.split v.split hR hs hv he hev with heq | heq
  · have hV := v.equal s a.hx a.h₁ heq
    subst V
    refine ⟨fun _ T => ?_,fun hn => (hn ⟨U,t,h⟩).elim⟩
    simp [ShorePair.bill,twoGroup,hsub]
  · have hq : V = U := v.equal t a.hx a.h₁ (heq.trans h.symm)
    subst V
    have hn : U ≠ S := fun eq => by
      obtain ⟨i,hi⟩ := t.small.nonempty
      exact disjoint_left.mp (opposite_disjoint s t a h) hi (eq ▸ hi)
    refine ⟨fun _ T => ?_,fun hh => (hh ⟨S,s,flip h⟩).elim⟩
    have heq' : probability ν P U = probability ν P S := by rw [probability,keep_eq h,probability]
    simp [ShorePair.bill,twoGroup,hsub,hn,no_compl s.small t.small,heq']

def zeroGroup (n : ℕ) : ShorePair n := ⟨∅,∅,fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl⟩

theorem edge_group (a : Actual d links) (pc : PeakControl d links laws hx)
    (ν : TreeDist n (referencePoint r x)) (e : Sym2 (Fin n)) (R : Labels n) :
    ∃ g : ShorePair n, (∃ z, UnmarkedEstimate z ∧ μ.expect g.peak ≤ beta*0.115*z) ∧
      ∀ P S, IsSpanningTree n R → Terminal d r links S P → keep P S R → e ∈ interface P S ∩ R →
        required d links laws hx ν P S e g := by
  by_cases ha : ∃ (P S : Shore n), Terminal d r links S P ∧ keep P S R ∧ e ∈ interface P S ∩ R
  · obtain ⟨P,S,s,hs,he⟩ := ha
    by_cases hu : paired d links P S
    · obtain ⟨U,t,hh⟩ := hu
      refine ⟨_,two_mean s t hh a ν pc,fun Q V hR v hv hev => ?_⟩
      have hq := v.split.parent_eq s.split (mem_inter.mp hev).1 (mem_inter.mp he).1
      subst Q
      exact two_required s t hh a hR hs he v hv hev
    refine ⟨_,singleGroup_mean links laws hx s.small.nonempty
      (by linarith [s.small.mass]) (regular_good links S),fun Q V hR v hv hev => ?_⟩
    have hq := v.split.parent_eq s.split (mem_inter.mp hev).1 (mem_inter.mp he).1
    subst Q
    rcases retained_partition s.split v.split hR hs hv he hev with heq | heq
    · have hV := v.equal s a.hx a.h₁ heq
      subst V
      exact ⟨fun ht => (hu ht).elim,fun _ => rfl⟩
    exact (hu ⟨V,v,heq⟩).elim
  refine ⟨zeroGroup n,⟨0,.inl (by norm_num),?_⟩,
    fun P S _ s hs he => (ha ⟨P,S,s,hs,he⟩).elim⟩
  simp [zeroGroup,ShorePair.peak,TreeDist.expect]

end RecursiveTSP.Classification
