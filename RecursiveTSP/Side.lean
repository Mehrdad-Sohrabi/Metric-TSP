import RecursiveTSP.TerminalParity

/-!
# The side chosen by a successfully connected bundle

A successful pair of trees admits an involution interchanging just the
bundle label. Exchange the interior of the union, and then exchange the
interiors of each of its children. The resulting probability identity is
polynomial in the weights and passes to the maximum entropy limit.
-/
noncomputable section
namespace RecursiveTSP.Link
open TSPGap Finset Retention Exterior
variable {n : ℕ} {x y : Sym2 (Fin n) → ℝ} {r : RootEdge n}
  {G : Labels n} (g : Link x r G) {T R : Labels n} {S : Shore n}
  {μ : TreeDist n y}

/-- All three ranks hold. -/
def success (T : Labels n) :=
  IsSpanningTree n T ∧ full g.A T ∧ full g.B T ∧ full (g.A ∪ g.B) T

theorem success_one (h : g.success T) : (G ∩ T).card = 1 := by
  rw [g.label]
  exact card_between_eq_one_of_counts g.marked.sep h.2.1 h.2.2.1 h.2.2.2

theorem inter_disjoint : Disjoint (internalEdges g.A ∪ internalEdges g.B) G := by
  conv_rhs => rw [g.label]
  exact disjoint_internalEdges_betweenEdges g.marked.sep

theorem inner : G ⊆ internalEdges (g.A ∪ g.B) := by
  rw [internalEdges_union_eq g.marked.sep,← g.label]
  exact subset_union_right

private def exchange (F T R : Labels n) := (F ∩ T) ∪ (R \ F)

private theorem exchange_inner {F D : Labels n} (hs : D ⊆ F) :
    D ∩ exchange F T R = D ∩ T := by
  ext e
  have he : e ∈ D → e ∈ F := fun h => hs h
  simp only [exchange,mem_inter,mem_union,mem_sdiff]
  tauto

private theorem exchange_outer {F D : Labels n} (hd : Disjoint D F) :
    D ∩ exchange F T R = D ∩ R := by
  ext e
  have he : e ∈ D → e ∉ F := fun h => disjoint_left.mp hd h
  simp only [exchange,mem_inter,mem_union,mem_sdiff]
  tauto

private theorem exchange_spanning (hT : IsSpanningTree n T) (hR : IsSpanningTree n R)
    (ht : full S T) (hr : full S R) :
    IsSpanningTree n (exchange (internalEdges S) T R) := by
  have ht' := (inducesTreeOn_iff_card hT S).mpr ht
  have hr' := (inducesTreeOn_iff_card hR S).mpr hr
  have he : outsidePart S R = R \ internalEdges S := by
    ext e
    rw [mem_outsidePart,mem_sdiff,mem_internalEdges]
    exact ⟨fun h => ⟨h.1,fun hh => h.2 hh.2⟩,fun h => ⟨h.1,fun hh => h.2 ⟨hR.1 e h.1,hh⟩⟩⟩
  have hg := (ht'.glue hr').1
  rw [insidePart_eq_internalEdges_inter hT.1,he] at hg
  exact hg

private theorem exchange_tree (ht : g.success T) (hr : g.success R) :
    IsSpanningTree n (exchange G T R) := by
  let A := internalEdges g.A
  let B := internalEdges g.B
  let C := internalEdges (g.A ∪ g.B)
  let V := exchange C T R
  have hV : IsSpanningTree n V := exchange_spanning ht.1 hr.1 ht.2.2.2 hr.2.2.2
  have hA : full g.A V := by
    unfold full V
    rw [exchange_inner (internalEdges_mono subset_union_left)]
    exact ht.2.1
  let U := exchange A R V
  have hU : IsSpanningTree n U := exchange_spanning hr.1 hV hr.2.1 hA
  have hB : full g.B U := by
    unfold full U
    rw [exchange_outer (disjoint_internalEdges g.marked.sep).symm]
    unfold V
    rw [exchange_inner (internalEdges_mono subset_union_right)]
    exact ht.2.2.1
  have hg : exchange B R U = exchange G T R := by
    have hC : C = (A ∪ B) ∪ G := by
      rw [g.label]
      exact internalEdges_union_eq g.marked.sep
    ext e
    have hA' : e ∈ A → e ∉ G := fun h => disjoint_left.mp g.inter_disjoint (mem_union_left _ h)
    have hB' : e ∈ B → e ∉ G := fun h => disjoint_left.mp g.inter_disjoint (mem_union_right _ h)
    simp only [U,V,exchange,hC,mem_inter,mem_sdiff,mem_union]
    tauto
  rw [← hg]
  exact exchange_spanning hr.1 hU hr.2.2.1 hB

private theorem exchange_success (ht : g.success T) (hr : g.success R) :
    g.success (exchange G T R) := by
  have ha := exchange_outer (T := T) (R := R) (g.inter_disjoint.mono_left subset_union_left)
  have hb := exchange_outer (T := T) (R := R) (g.inter_disjoint.mono_left subset_union_right)
  refine ⟨g.exchange_tree ht hr,?_,?_,?_⟩
  · rw [full,ha]; exact hr.2.1
  · rw [full,hb]; exact hr.2.2.1
  rw [full,card_internal_union_inter g.marked.sep,ha,hb,← g.label,exchange_inner Subset.rfl,
    g.success_one ht,card_union_of_disjoint g.marked.sep]
  have h₁ : (internalEdges g.A ∩ R).card + 1 = g.A.card := hr.2.1
  have h₂ : (internalEdges g.B ∩ R).card + 1 = g.B.card := hr.2.2.1
  omega

private theorem exchange_mass (hμ : IsMaxEntropyLimit μ) (ht : g.success T) (hr : g.success R) :
    μ.prob T * μ.prob R = μ.prob (exchange G T R) * μ.prob (exchange G R T) := by
  refine hμ.holds (P := fun w => w T * w R = w (exchange G T R) * w (exchange G R T))
    (limitClosed_eq ((continuous_apply _).mul (continuous_apply _))
      ((continuous_apply _).mul (continuous_apply _))) ?_
  intro y ν hν
  obtain ⟨lam,_,Z,_,hw⟩ := hν
  have he (T R : Labels n) : (∏ e ∈ exchange G T R, lam e) =
      (∏ e ∈ G ∩ T, lam e) * ∏ e ∈ R \ G, lam e :=
    prod_union (disjoint_left.mpr fun e he he' => (mem_sdiff.mp he').2 (mem_inter.mp he).1)
  have he' (T : Labels n) : (∏ e ∈ T, lam e) =
      (∏ e ∈ G ∩ T, lam e) * ∏ e ∈ T \ G, lam e := by
    have h : exchange G T T = T := by
      rw [exchange,inter_comm,union_comm,sdiff_union_inter]
    exact (congrArg (fun D => ∏ e ∈ D, lam e) h.symm).trans (he T T)
  rw [hw _ ht.1,hw _ hr.1,hw _ (g.exchange_tree ht hr),hw _ (g.exchange_tree hr ht),
    he' T,he' R,he,he]
  ring

private theorem reversed (G T R : Labels n) :
    exchange G (exchange G T R) (exchange G R T) = T := by
  ext e
  simp only [exchange,mem_union,mem_inter,mem_sdiff]
  tauto

private theorem outside_eq (G T R : Labels n) : exchange G T R \ G = R \ G := by
  ext e
  simp only [exchange,mem_union,mem_inter,mem_sdiff]
  tauto

/-- In the successful event any statistic of the chosen bundle edge is
independent of all other labels. -/
theorem independent (hμ : IsMaxEntropyLimit μ) (f b : Labels n → ℝ)
    (hf : ∀ T R, g.success T → g.success R → G ∩ T = G ∩ R → f T = f R)
    (hb : ∀ T R, g.success T → g.success R → T \ G = R \ G → b T = b R) :
    eventInt μ.prob g.success (fun T => f T * b T) * μ.probEvent g.success =
      eventInt μ.prob g.success f * eventInt μ.prob g.success b := by
  classical
  have he (a : Labels n → ℝ) : eventInt μ.prob g.success a =
      ∑ T ∈ univ.filter g.success, μ.prob T * a T := by
    rw [sum_filter]
    exact sum_congr rfl fun T _ => by by_cases h : g.success T <;> simp [h]
  rw [he,he,he,TreeDist.probEvent,sum_mul_sum,sum_mul_sum,← sum_product',← sum_product']
  let swap := fun p : Labels n × Labels n =>
    (exchange G p.1 p.2,exchange G p.2 p.1)
  let I := (univ.filter g.success) ×ˢ (univ.filter g.success)
  have hs : ∀ p ∈ I, swap p ∈ I := by
    rintro ⟨T,R⟩ h
    simp only [swap,I,mem_product,mem_filter,mem_univ,true_and] at h ⊢
    exact ⟨g.exchange_success h.1 h.2,g.exchange_success h.2 h.1⟩
  have hi : ∀ p ∈ I, swap (swap p) = p := by
    rintro ⟨T,R⟩ _
    exact Prod.ext (reversed G T R) (reversed G R T)
  refine sum_nbij' swap swap hs hs hi hi ?_
  rintro ⟨T,R⟩ h
  simp only [swap,mem_product,mem_filter,mem_univ,true_and] at h ⊢
  rw [← hf T _ h.1 (g.exchange_success h.1 h.2) (exchange_inner Subset.rfl).symm,
    ← hb T _ h.1 (g.exchange_success h.2 h.1) (outside_eq G R T).symm]
  linear_combination (f T * b T) * g.exchange_mass hμ h.1 h.2

end RecursiveTSP.Link
