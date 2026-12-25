import RecursiveTSP.Residual
import RecursiveTSP.Forest

/-!
# Restoration order and incidence of a scheduled removal

At one level, distinct sites delete disjoint pairs of cells. Every child
which is absent at a step was removed at a larger restoration index.
-/

noncomputable section
namespace RecursiveTSP.Price.Grid

open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}
  {hx : x ∈ subtourLP n} {R : Region d} {s : Region.Step n}

namespace Region.Step.Available

theorem C_sub (h : s.Available R) : s.C ⊆ s.rest := by
  obtain ⟨a,_,he⟩ := h.comp
  rw [he]
  exact fun _ hh => (Exposure.mem_component.mp hh).1

theorem comp_closed (h : s.Available R) {A B : Shore n} (ha : A ∈ s.C)
    (hb : B ∈ s.rest) (hadj : R.graph.Adj A B) : B ∈ s.C := by
  obtain ⟨a,_,he⟩ := h.comp
  have hh : (Exposure.remaining R.graph s.rest).Adj A B := ⟨hadj,h.C_sub ha,hb⟩
  rw [he] at ha ⊢
  exact Exposure.mem_component.mpr ⟨hb,(Exposure.mem_component.mp ha).2.trans hh.reachable⟩

theorem disjoint_C (h : s.Available R) {U : Shore n} (hu : U ∈ s.ends) :
    Disjoint U (s.C.biUnion id) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hw
  have hw' := h.C_sub hw
  exact disjoint_left.mp (R.children_disjoint (h.sub (ends_sub h hu))
    (h.sub (s.rest_sub hw')) (fun e => disjoint_left.mp s.disjoint_ends (e ▸ hu) hw')) hv hv'

theorem leftC (h : s.Available R) : Disjoint s.U (s.C.biUnion id) :=
  h.disjoint_C (mem_insert_self _ _)

theorem rightC (h : s.Available R) : Disjoint s.V (s.C.biUnion id) :=
  h.disjoint_C (mem_insert_of_mem (mem_singleton_self _))

theorem forbidden_sub (h : s.Available R) : betweenEdges s.U s.V ⊆ s.forbidden := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have hv' := disjoint_left.mp (disjoint_uv h).symm hv
  refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,hv'⟩),fun h' => ?_⟩
  rcases mem_betweenEdges_pair.mp h' with h' | h'
  · exact disjoint_left.mp h.rightC hv h'.2
  · exact hv' h'.1

theorem mass_eq (h : s.Available R) : (∑ e ∈ s.forbidden, x e) = s.z x + s.b x := by
  rw [b, sum_sdiff_eq_sub h.forbidden_sub, z]
  ring

theorem between_eq (h : s.Available R) :
    betweenEdges s.U s.V = cutEdges s.U ∩ cutEdges s.V := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    have h₁ : u ∈ s.U → u ∈ s.V → False := fun hu hv => disjoint_left.mp (disjoint_uv h) hu hv
    have h₂ : v ∈ s.U → v ∈ s.V → False := fun hu hv => disjoint_left.mp (disjoint_uv h) hu hv
    rw [mem_betweenEdges_pair,mem_inter,mem_cutEdges_pair,mem_cutEdges_pair]
    tauto

end Region.Step.Available

namespace Schedules
variable (P : Schedules d hx) {i j : Fin P.m}

def U (i : Fin P.m) := (P.step i).U
def V (i : Fin P.m) := (P.step i).V
def C (i : Fin P.m) := (P.step i).C.biUnion id
def live (i : Fin P.m) := (P.step i).live.biUnion id
def rest (i : Fin P.m) := (P.step i).rest.biUnion id
def touches (i : Fin P.m) := cutEdges (P.U i) ∪ cutEdges (P.V i)

theorem selected (i : Fin P.m) : (P.step i).Choice (P.site i) :=
  (P.localPlan (P.site i)).selected _ (P.enum i).2.property

theorem avail (i : Fin P.m) : (P.step i).Available (P.site i) := (P.selected i).toAvailable

theorem in_plan (i : Fin P.m) : P.step i ∈ (P.localPlan (P.site i)).steps :=
  (P.enum i).2.property

theorem U_mem (i : Fin P.m) : P.U i ∈ (P.site i).children :=
  (P.avail i).sub (P.avail i).left

theorem V_mem (i : Fin P.m) : P.V i ∈ (P.site i).children :=
  (P.avail i).sub (P.avail i).right

theorem U_cell (i : Fin P.m) : d.Cell (P.site i).level (P.U i) :=
  ((P.site i).mem_children.mp (P.U_mem i)).1

theorem V_cell (i : Fin P.m) : d.Cell (P.site i).level (P.V i) :=
  ((P.site i).mem_children.mp (P.V_mem i)).1

theorem same_step (he : P.site i = P.site j) (he' : P.step i = P.step j) : i = j := by
  apply P.enum.injective
  revert he he'
  unfold site step
  cases P.enum i
  cases P.enum j
  simp only
  rintro rfl h
  exact congrArg _ (Subtype.ext h)

theorem order (h : i < j) (he : P.site i = P.site j) :
    (P.step i).live ⊆ (P.step j).rest := by
  have hi := P.in_plan i
  rw [he] at hi
  have hcard : (P.step i).live.card ≤ (P.step j).live.card := by
    rcases P.rank h with h' | h'
    · rw [he] at h'
      exact (lt_irrefl _ h').elim
    · exact h'.2
  refine ((P.localPlan (P.site j)).order _ hi _ (P.in_plan j)
    (fun e => h.ne (P.same_step he e))).resolve_left ?_
  intro hh
  exact not_lt.mpr hcard ((card_le_card hh).trans_lt
    (card_lt_card (Region.Step.rest_strict (P.avail i))))

theorem absent {A : Shore n} (hA : A ∈ (P.site i).children)
    (ha : A ∉ (P.step i).live) :
    ∃ j, i < j ∧ P.site j = P.site i ∧ A ∈ (P.step j).ends := by
  rcases (P.localPlan (P.site i)).cover _ hA with hf | ⟨s,hs,h⟩
  · exact (ha ((P.step i).rest_sub
      ((P.localPlan (P.site i)).after _ (P.in_plan i) hf))).elim
  obtain ⟨j,hj⟩ := P.enum.surjective ⟨P.site i,⟨s,hs⟩⟩
  have he : P.site j = P.site i := by rw [site,hj]
  have he' : P.step j = s := by rw [step,hj]
  rw [← he'] at h
  refine ⟨j,?_,he,h⟩
  have hl := Region.Step.ends_sub (P.avail j) h
  rcases lt_trichotomy i j with h' | rfl | h'
  · exact h'
  · exact (ha hl).elim
  · exact (ha ((P.step i).rest_sub (P.order h' he hl))).elim

theorem live_sub (i : Fin P.m) : P.live i ⊆ (P.site i).P := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact ((P.site i).mem_children.mp ((P.avail i).sub hw)).2 hv'

theorem later_disjoint (h : i < j) (he : (P.site i).level = (P.site j).level)
    {W : Shore n} (hw : W ∈ (P.step j).ends) : Disjoint (P.live i) W := by
  have hw' := (P.avail j).sub (Region.Step.ends_sub (P.avail j) hw)
  by_cases eq : P.site i = P.site j
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨A,ha,hv⟩ := mem_biUnion.mp hv
    have hh := P.order h eq ha
    have hne : A ≠ W := fun e => disjoint_left.mp (P.step j).disjoint_ends hw (e ▸ hh)
    exact disjoint_left.mp ((P.site j).children_disjoint
      ((P.avail j).sub ((P.step j).rest_sub hh)) hw' hne) hv hv'
  · exact (Region.disjoint he eq).mono (P.live_sub i) (((P.site j).mem_children.mp hw').2)

theorem avoids_later (h : i < j) (he : (P.site i).level = (P.site j).level)
    {f : Sym2 (Fin n)} (hf : f ∈ insideEdges (P.live i)) : f ∉ P.touches j := by
  have aux {W : Shore n} (hw : W ∈ (P.step j).ends) : f ∉ cutEdges W := by
    intro hcut
    obtain ⟨u,hu,v,_,rfl⟩ := mem_cutEdges_iff''.mp hcut
    exact disjoint_left.mp (P.later_disjoint h he hw)
      ((mem_insideEdges.mp hf).2 u (Sym2.mem_iff.mpr (.inl rfl))) hu
  exact fun h' => (mem_union.mp h').elim (aux (mem_insert_self _ _))
    (aux (mem_insert_of_mem (mem_singleton_self _)))

theorem rest_sub (i : Fin P.m) : P.rest i ⊆ P.live i := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨W,(P.step i).rest_sub hw,hv'⟩

theorem C_sub (i : Fin P.m) : P.C i ⊆ P.rest i := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨W,(P.avail i).C_sub hw,hv'⟩

theorem U_live (i : Fin P.m) : P.U i ⊆ P.live i :=
  fun _ h => mem_biUnion.mpr ⟨_,(P.avail i).left,h⟩

theorem V_live (i : Fin P.m) : P.V i ⊆ P.live i :=
  fun _ h => mem_biUnion.mpr ⟨_,(P.avail i).right,h⟩

end Schedules
end RecursiveTSP.Price.Grid
