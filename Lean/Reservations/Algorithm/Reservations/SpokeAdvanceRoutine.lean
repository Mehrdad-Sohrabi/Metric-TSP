import Reservations.SpokeAdvancePriority
import Reservations.SiteTodayDisjoint

/-! Assigned labels survive the ordered completion. At an unrepresented
site no contact touches either endpoint cell. The mate is first across
one endpoint cut and the principal link is first across the pair cut. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2300000
set_option maxRecDepth 8400
variable {n m : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {e g : Label n}
  {i : Fin L.m} (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

omit [NeZero n] in
theorem earlier (le : index W g ≤ index W e) : L.stage g ≤ L.stage e := by
  unfold index at le
  split_ifs at le <;> omega

omit [NeZero n] in
theorem first (kind : W.plan.a i = e ∨ W.plan.b i = e) (ne : g ≠ e)
    (le : index W g ≤ index W e) :
    L.stage g ≤ i.val ∨ (W.plan.b i = e ∧ W.plan.a i = g) := by
  have st : L.stage e = i.val+1 := kind.elim
    (fun eq => eq ▸ (W.mate i).1) (fun eq => eq ▸ (W.second i).1)
  have prior := earlier W le
  by_cases old : L.stage g ≤ i.val
  · exact .inl old
  have same : L.stage g = i.val + 1 := by omega
  by_cases mate : ∃ l, W.plan.a l = g
  · obtain ⟨l,rfl⟩ := mate
    have eq := Fin.ext (Nat.succ.inj ((W.mate l).1.symm.trans same))
    subst l
    exact .inr ⟨kind.resolve_left ne,rfl⟩
  unfold index at le
  rw [ite_eq_right mate,same,st] at le
  rcases kind with rfl|rfl
  · rw [ite_eq_left (show ∃ l, W.plan.a l = W.plan.a i from ⟨i,rfl⟩)] at le
    split_ifs at le <;> omega
  have no : ¬∃ l, W.plan.b l = g := by
    rintro ⟨l,rfl⟩
    have eq := Fin.ext (Nat.succ.inj ((W.second l).1.symm.trans same))
    subst l
    exact ne rfl
  rw [ite_eq_right no,ite_eq_left (show ∃ l, W.plan.b l = W.plan.b i from ⟨i,rfl⟩)] at le
  split_ifs at le <;> omega

def keep (j : ℤ) := (complete A hh hT W (discard J A h) j).choose
def drop (j : ℤ) := available L h T (discard J A h) j \ keep J A hh hT W j
def drops := J.biUnion (drop J A hh hT W)

theorem drop_info (he : e ∈ drops J A hh hT W) :
    e ∈ T ∧ ¬discard J A h e ∧ ∃ j ∈ J, d.band e = d.s j ∧
      (L.stage e = 0 → ceiling d j h ≤ c e) ∧ e ∉ keep J A hh hT W j := by
  obtain ⟨j,hj,mem⟩ := mem_biUnion.mp he
  obtain ⟨he,off⟩ := mem_filter.mp (mem_sdiff.mp mem).1
  obtain ⟨tree,age,up⟩ := mem_filter.mp he
  exact ⟨tree,off,j,hj,age,up,(mem_sdiff.mp mem).2⟩

theorem contact_far (hj : j ∈ J) (lev : (L.site i).level = j) (off : i ∉ used J A hh)
    {a : Edge L} (ha : a ∈ ((A j).data hh).forest) :
    ((A j).point a).1 ∉ L.U i ∪ L.V i ∧ ((A j).point a).2 ∉ L.U i ∪ L.V i := by
  have mem := (mem_filter.mp (((A j).data hh).kruskal.sub ha)).1
  have site := ((A j).P.mem_contacts.mp mem).1
  have src := active_separate (window d j hh) ((A j).level _ site) ((A j).stays _ mem)
    ((window d j hh).active lev)
  have dst {K : Piece n} (hit : K ∈ (L.step i).ends) : ((A j).point a).2 ∉ K := by
    have cell : d.Cell j K := lev ▸ ((L.site i).mem_children.mp (L.removal_parent i hit)).1
    have ne : (A j).P.B a.1 ≠ K := by
      intro eq
      have id := L.no_repeat ((A j).P.ends _ site).mem.2 (show (A j).P.B a.1 ∈ (L.step i).ends by
        rw [eq];exact hit)
      exact off (mem_biUnion.mpr ⟨j,hj,mem_image.mpr ⟨a,ha,id⟩⟩)
    exact disjoint_left.mp (((A j).end_cell site).separate cell ne) ((A j).point_spec mem).2.1
  exact ⟨fun p => disjoint_left.mp src p ((A j).point_spec mem).1,
    fun p => (mem_union.mp p).elim (dst (mem_insert_self _ _))
      (dst (mem_insert_of_mem (mem_singleton_self _)))⟩

omit [NeZero n] in
private theorem uncross {u v : Fin n} {C : Piece n} (no : s(u,v) ∉ cutEdges C) :
    u ∈ C ↔ v ∈ C :=
  ⟨fun x => Classical.byContradiction fun y => no (mem_cutEdges_pair.mpr (.inl ⟨x,y⟩)),
   fun y => Classical.byContradiction fun x => no (mem_cutEdges_pair.mpr (.inr ⟨y,x⟩))⟩

theorem essential (off : i ∉ used J A hh) (kind : W.plan.a i = e ∨ W.plan.b i = e) :
    e ∉ drops J A hh hT W := by
  intro gone
  obtain ⟨tree,undel,j,hj,age,up,miss⟩ := drop_info J A hh hT W gone
  have st : L.stage e = i.val+1 := kind.elim
    (fun eq => eq ▸ (W.mate i).1) (fun eq => eq ▸ (W.second i).1)
  have lev := d.strict_price.injective ((L.stage_spec st).1.1.symm.trans age)
  let D := if W.plan.a i = e then L.U i else L.U i ∪ L.V i
  have small : D ⊆ L.U i ∪ L.V i := by unfold D; split <;> simp
  have cross : e ∈ cutEdges D := by
    unfold D
    split
    next eq =>
      rw [←eq]
      obtain ⟨u,hu,v,hv,id⟩ := (mem_filter.mp (Slot.original W i).pair).2
      change W.plan.a i = s(u,v) at id
      rw [id]
      exact mem_cutEdges_pair.mpr (.inl ⟨hu,disjoint_right.mp (Slot.original W i).sep hv⟩)
    next ne =>
      rw [←kind.resolve_left ne]
      obtain ⟨u,hu,v,hv,id⟩ := (mem_filter.mp (Slot.original W i).second).2
      change W.plan.b i = s(u,v) at id
      rw [id]
      exact mem_cutEdges_pair.mpr (.inl ⟨mem_union_right _ hu,fun p => (mem_union.mp p).elim
        (fun a => disjoint_left.mp (Slot.original W i).left a hv)
        (fun a => disjoint_left.mp (Slot.original W i).right a hv)⟩)
  have avoid {a b : Fin n} (no : s(a,b) ∉ L.touches i) : a ∈ D ↔ b ∈ D := by
    have left := uncross (show s(a,b) ∉ cutEdges (L.U i) from fun p => no (mem_union_left _ p))
    have right := uncross (show s(a,b) ∉ cutEdges (L.V i) from fun p => no (mem_union_right _ p))
    unfold D
    split
    · exact left
    rw [mem_union,mem_union,left,right]
  obtain ⟨u,hu,v,hv,eq⟩ := mem_cutEdges_iff''.mp cross
  apply mem_compl.mp hv
  have avail : s(u,v) ∈ available L h T (discard J A h) j :=
    eq ▸ (show e ∈ available L h T (discard J A h) j from mem_filter.mpr
      ⟨mem_filter.mpr ⟨tree,age,up⟩,undel⟩)
  refine ((complete A hh hT W (discard J A h) j).choose_spec.2.2.2 u v avail (fun x => x ∈ D)
    (fun _ _ p => avoid (L.prefix_avoids ((window d j hh).active lev) p)) ?_ ?_).mp hu
  · intro a ha
    have far := contact_far J A hh hj lev off ha
    exact iff_of_false (fun h => far.1 (small h)) (fun h => far.2 (small h))
  intro a b hk prior
  have ne : s(a,b) ≠ e := fun p => miss (p ▸ hk)
  rw [←eq] at prior
  rcases first W kind ne prior with old|⟨sec,mate⟩
  · have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
    obtain ⟨ht,band,_⟩ := mem_filter.mp (mem_filter.mp allowed).1
    apply avoid
    exact L.pre_avoids (mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,
      .inr ⟨band.trans (congrArg d.s lev.symm),old⟩⟩) le_rfl rfl
  have other : ¬W.plan.a i = e := fun p => ne (mate.symm.trans p)
  rw [show D = L.U i ∪ L.V i from ite_eq_right other]
  have link : s(a,b) ∈ betweenEdges (L.U i) (L.V i) :=
    mate ▸ (show W.plan.a i ∈ betweenEdges (L.U i) (L.V i) from (Slot.original W i).pair)
  rcases mem_betweenEdges_pair.mp link with p|p
  · exact iff_of_true (mem_union_left _ p.1) (mem_union_right _ p.2)
  exact iff_of_true (mem_union_right _ p.2) (mem_union_left _ p.1)

theorem unassigned {f : Fin m → Fin L.m} (off : ∀ i, f i ∉ used J A hh)
    (he : e ∈ drops J A hh hT W) : ¬assigned f W e := by
  rintro ⟨i,kind⟩
  exact essential J A hh hT W (off i) kind he

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.essential
