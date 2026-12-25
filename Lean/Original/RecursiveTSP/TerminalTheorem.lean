import RecursiveTSP.MarkedTerminal

/-!
# Simultaneous routing of all terminal shores

A terminal meeting a marked bundle in its split interface charges the
whole bundle. Otherwise all interface labels are unmarked, so a retained
reference edge pays the appropriate single or paired charge. Every group
is fixed before the realized tree and shore are inspected.
-/
noncomputable section
namespace RecursiveTSP.Classification
open TSPGap Finset Price Retention Geometry Exterior TerminalReference CleanLabels Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {B : Bundles c x} {d : Grid c x} {μ : TreeDist n (r.restrict x)}
  {links : ∀ h : ↥B.family, Link x r h.val}
  {laws : ∀ h, BoundaryLaw μ (links h).data} {hx : x ∈ subtourLP n}
  {ν : TreeDist n (referencePoint r x)} {S P : Shore n} {T : Labels n}

private theorem endpoint_cut {H : Labels n} (l : Link x r H) (h : S = l.U ∨ S = l.V) :
    H ⊆ cutEdges S := by
  intro e he
  rw [l.label] at he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have hu' := l.left.inside hu
  have hv' := l.right.inside hv
  rcases h with rfl | rfl
  · exact mem_cutEdges_pair.mpr (.inl ⟨hu',fun h => disjoint_left.mp l.sep h hv'⟩)
  · exact mem_cutEdges_pair.mpr (.inr ⟨hv',disjoint_left.mp l.sep hu'⟩)

private theorem marked_payment (j : ↥B.family) (h : S = (links j).U ∨ S = (links j).V)
    (hclaim : Claims d links laws hx j.val S) :
    pay links laws hx S T ≤
      ∑ H ∈ B.family, (marked d links laws hx H).bill H T S := by
  refine le_trans ?_ (single_le_sum (f := fun H => (marked d links laws hx H).bill H T S)
    (fun H _ => ShorePair.bill_nn _ _ _ _) j.property)
  rw [marked,dite_eq_left j.property,ShorePair.bill,ite_eq_left (endpoint_cut _ h)]
  rcases h with h | h
  · rw [ite_eq_left (Or.inl h)]
    simp [portion,← h,hclaim]
  have hn : ¬(S = (links j).U ∨ Sᶜ = (links j).U) := by
    rintro (he | he)
    · obtain ⟨w,hw⟩ := (links j).marked.left
      exact disjoint_left.mp (links j).sep ((links j).left.inside hw)
        ((he.symm.trans h) ▸ (links j).left.inside hw)
    · have hs : r.u₀ ∉ S := h.symm ▸ ((links j).avoid.mono subset_union_right).1
      exact (links j).avoid.1 (mem_union_left _ (he ▸ mem_compl.mpr hs))
  rw [ite_eq_right hn,ite_eq_left (Or.inl h)]
  simp [portion,← h,hclaim]

private theorem direct_nn (B : Bundles c x) (hx : x ∈ subtourLP n) (S : Shore n) :
    0 ≤ directResidual B S :=
  sum_nonneg fun e _ => ite_nonneg (mul_nonneg (by norm_num [residualRate,beta]) (hx.1 e)) le_rfl

private theorem ref_nn (B : Bundles c x) (ν : TreeDist n (referencePoint r x))
    (g : Sym2 (Fin n) → Labels n → ShorePair n) (T : Labels n) (S : Shore n) :
    0 ≤ bill B ν g T S :=
  sum_nonneg fun e _ => sum_nonneg fun R _ =>
    mul_nonneg (ν.prob_nonneg R) (ite_nonneg ((g e R).bill_nn _ _ _) le_rfl)

private theorem unmarked_payment (a : Actual d links)
    {g : Sym2 (Fin n) → Labels n → ShorePair n}
    (s : Terminal d r links S P) (hu : Disjoint (interface P S) B.marked)
    (hT : μ.prob T ≠ 0)
    (hg : ∀ R, ν.prob R ≠ 0 → keep P S R → ∀ e ∈ interface P S ∩ R,
      required d links laws hx ν P S e (g e R)) :
    pay links laws hx S T ≤ bill B ν g T S + directResidual B S := by
  by_cases hp : paired d links P S
  · obtain ⟨U,t,h⟩ := hp
    exact (pair_bill hu (pair_kept s t h a ν)
      (fun R hR hk e he => (hg R hR hk e he).1 ⟨U,t,h⟩ T)).trans
        (le_add_of_nonneg_right (direct_nn B hx S))
  have hm : regular links S ∪ unusual links S ⊆ cutEdges S \ interface P S := by
    rw [regular_union]
    exact s.active_subset a
  have hd : Disjoint (regular links S) (unusual links S) :=
    disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  rw [pay,s.full_charge laws hx hT,← regular_union]
  exact singleGroup_bill links laws hx T s.split.split (node_bounds a.hx a.h₁ s.split.node).2
    s.small.mass hu hm hd (s.bad_bound a) (fun R hR hk e he => (hg R hR hk e he).2 hp)

theorem terminal_routing (a : Actual d links) (pc : PeakControl d links laws hx)
    (ν : TreeDist n (referencePoint r x)) : Nonempty (TerminalRouting d links laws hx ν) := by
  let g := fun e R => (edge_group a pc ν e R).choose
  refine ⟨{
    markedPair := marked d links laws hx
    retainedPair := g
    localMarked := marked_bound a pc
    localUnmarked := fun e _ R _ _ => (edge_group a pc ν e R).choose_spec.1
    terminalBill := ?_
  }⟩
  intro T hT S _ hpaid
  let M := ∑ H ∈ B.family, (marked d links laws hx H).bill H T S
  change pay links laws hx S T ≤ M + bill B ν g T S + directResidual B S
  have hmark : 0 ≤ M := sum_nonneg fun _ _ => ShorePair.bill_nn _ _ _ _
  have heasy : M ≤ M + bill B ν g T S + directResidual B S :=
    (le_add_of_nonneg_right (ref_nn B ν g T S)).trans (le_add_of_nonneg_right (direct_nn B hx S))
  rcases hpaid with ⟨P,s⟩ | ⟨j,hj,hc⟩
  · by_cases hu : Disjoint (interface P S) B.marked
    · rw [add_assoc]
      refine le_trans (unmarked_payment a s hu hT ?_) (le_add_of_nonneg_left hmark)
      intro R hR hk e he
      exact (edge_group a pc ν e R).choose_spec.2 P S (ν.support_spanningTree R hR) s hk he
    obtain ⟨e,he,hb⟩ := not_disjoint_iff.mp hu
    obtain ⟨H,hH,heH⟩ := mem_biUnion.mp hb
    let j : ↥B.family := ⟨H,hH⟩
    obtain ⟨i,hi⟩ := a.selected j
    have hsub : j.val ⊆ interface P S := by
      have hm : e ∈ j.val := heH
      rw [(links j).label] at hm ⊢
      exact s.split.all_or_none a.h₀ hi hm he
    have hs := s.extremal j (split_of_cross _ (hsub.trans (interface_subset P S)))
    exact le_trans (marked_payment j hs (.inl ⟨P,s,hsub⟩)) heasy
  · exact le_trans (marked_payment j hj (.inr hc)) heasy

end RecursiveTSP.Classification
