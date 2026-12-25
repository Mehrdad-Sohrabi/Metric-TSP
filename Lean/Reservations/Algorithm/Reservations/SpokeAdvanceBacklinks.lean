import Reservations.SpokeAdvanceSecondary
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! An unselected stage can lose a secondary attachment only when an
earlier selected site in the same region introduced a spoke. Here
“earlier” refers to removal order, the reverse of restoration order. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.PriorityRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan SimpleGraph
set_option maxHeartbeats 2400000
set_option maxRecDepth 9100
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ} {i : Fin L.m}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
local notation "δ" => Windows.clipped d
local notation "μ" => Windows.floorPrice d
local notation "𝑋" => total J A hh hT W
local notation "𝑑" => debit J A hh hT W

omit [NeZero n] in
/-- The prefix of the greedy tree connects the endpoints of any
prefix edge without passing over a missing, later edge. -/
private theorem prefix_path {B : Labels n} (down : Bands.Down L.priorityKey B)
    {e : Label n} (miss : e ∉ B) {a b : Fin n} (mem : s(a,b) ∈ B)
    (tree : Bands.Greedy L.priorityKey T) :
    ((edgeGraph T).deleteEdges {e}).Reachable a b := by
  by_cases eq : a = b
  · rw [eq]
  have path := (edgeGraph_adj.mpr ⟨mem,eq⟩).reachable
  rw [←tree.prefix_reach B down] at path
  refine path.mono ?_
  intro u v adj
  refine deleteEdges_adj.mpr ⟨edgeGraph_mono inter_subset_left adj,?_⟩
  intro bad
  exact miss (Set.mem_singleton_iff.mp bad ▸ (mem_inter.mp (edgeGraph_adj.mp adj).1).2)

theorem responsible {e : Label n} (gone : e ∈ 𝑋 j) (st : L.stage e = i.val+1)
    (off : i ∉ (A j).P.sites) :
    ∃ k ∈ (A j).P.sites, L.site k = L.site i ∧ i < k := by
  obtain ⟨base,miss⟩ := mem_sdiff.mp gone
  obtain ⟨tree,age,_⟩ := mem_filter.mp base
  obtain ⟨tier,hit⟩ := (L.stage_spec st).1
  have lev := d.strict_price.injective (tier.symm.trans age)
  have nd : ¬discard J A h e := by
    rintro ⟨l,bad⟩
    have eq := Fin.ext (Nat.succ.inj (bad.1.symm.trans st))
    subst l
    obtain ⟨m,_,hm⟩ := mem_biUnion.mp (claimed (hh:=hh) bad)
    have same := (used_level A hh hm).symm.trans lev
    subst m
    exact off (FinalRefund.selected A hh j hm)
  obtain ⟨U,hu,cross⟩ : ∃ U ∈ (L.step i).ends, e ∈ cutEdges U := by
    rcases mem_union.mp hit with u|v
    · exact ⟨_,mem_insert_self ..,u⟩
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),v⟩
  obtain ⟨u,mem,v,_,rfl⟩ := mem_cutEdges_iff''.mp cross
  have point := ((L.site i).mem_children.mp (L.removal_parent i hu)).2 mem
  have ac := isAcyclic_edgeGraph_of_isSpanningTree hT.tree
  have adj := edgeGraph_adj.mpr ⟨tree,mt Sym2.mk_isDiag_iff.mpr (hT.tree.1 _ tree)⟩
  let G := (edgeGraph T).deleteEdges {s(u,v)}
  let P := fun w => w ∈ (L.site i).P ∧ G.Reachable u w
  have step {a b : Fin n} (mem : s(a,b) ∈ d.F ((L.site i).level+1)) (reach : G.Reachable a b) :
      P a ↔ P b := by
    by_cases eq : a = b
    · rw [eq]
    have r := (edgeGraph_adj.mpr ⟨mem,eq⟩).reachable
    exact ⟨fun h => ⟨(L.site i).upper.absorb h.1 r,h.2.trans reach⟩,
      fun h => ⟨(L.site i).upper.absorb h.1 r.symm,h.2.trans reach.symm⟩⟩
  by_contra! no
  apply isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp ac adj)
  have avail : s(u,v) ∈ available L h T (discard J A h) j := mem_filter.mpr ⟨base,nd⟩
  refine (((complete A hh hT W (discard J A h) j).choose_spec.2.2.2 u v avail P
    ?_ ?_ ?_).mp ⟨point,.rfl⟩).2
  · intro a b p
    refine step ?_ (prefix_path (L.lowPrefix_down (window d j hh).pos)
      (fun he => L.prefix_stage ((window d j hh).active lev) he st) p hT)
    rw [lev]
    obtain ⟨mem,lt⟩ := mem_filter.mp (mem_filter.mp p).1
    exact mem_filter.mpr ⟨mem,lt.trans_le (window d j hh).2⟩
  · intro a ha
    have mem := (mem_filter.mp (((A j).data hh).kruskal.sub ha)).1
    have site := ((A j).P.mem_contacts.mp mem).1
    by_cases same : L.site a.1 = L.site i
    · have lt : a.1 < i := lt_of_le_of_ne (no _ site same) (fun eq => off (eq ▸ site))
      have edge := cutEdges_subset_edgeFinset'' _ ((A j).cuts mem)
      have pre := L.earlier_pre edge ((A j).stage mem) lt
      refine step (L.pre_upper pre) (prefix_path (L.pre_down i) (fun he =>
        (lt_irrefl i) (L.index_pre he st)) pre hT)
    have dis := Bands.Region.disjoint (((A j).level _ site).trans lev.symm) same
    obtain ⟨tip,back,_⟩ := (A j).point_spec mem
    have left := ((L.site a.1).mem_children.mp ((L.localPlan _).final_sub ((A j).stays _ mem))).2 tip
    have right := ((L.site a.1).mem_children.mp
      (L.removal_parent _ ((A j).P.ends _ site).mem.2)).2 back
    exact iff_of_false (fun p => disjoint_left.mp dis left p.1)
      (fun p => disjoint_left.mp dis right p.1)
  intro a b hk _
  have allowed := (complete A hh hT W (discard J A h) j).choose_spec.1 hk
  obtain ⟨ht,band,_⟩ := mem_filter.mp (mem_filter.mp allowed).1
  have ne : a ≠ b := mt Sym2.mk_isDiag_iff.mpr (hT.tree.1 _ ht)
  refine step ?_ (Adj.reachable (deleteEdges_adj.mpr ⟨edgeGraph_adj.mpr ⟨ht,ne⟩,
    fun eq => miss (Set.mem_singleton_iff.mp eq ▸ hk)⟩))
  rw [lev]
  exact mem_filter.mpr ⟨subset_edgeFinset_of_isSpanningTree hT.tree ht,(d.band_eq.mp band).2⟩

def exposed (j : ℤ) :=
  ((A j).P.sitesᶜ).filter fun i => ∃ k ∈ (A j).P.sites, L.site k = L.site i ∧ i < k

def exposureRate :=
  ∑ j ∈ J, μ j * ∑ i ∈ exposed A j, ((L.step i).increase (L.site i) : ℝ)

theorem fee_exposure : FinalRefund.feeBound J A hh hc hT W ≤ h * exposureRate J A := by
  apply (fee_secondary J A hh hc hT W).trans
  rw [exposureRate,mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [←mul_assoc,mul_comm h,mul_sum,exposed,sum_filter]
  refine sum_le_sum fun i hi => ?_
  have off := mem_compl.mp hi
  split
  · have nb : W.plan.b i ∉ 𝑋 j := fun gone =>
      off (FinalRefund.selected A hh j (principal_paid J A hh hT W hj gone))
    simpa only [ite_eq_right nb,add_zero] using debit_bound J A hh hT W i j
  next no =>
    exact le_of_eq (sum_eq_zero fun e he => ite_eq_right (fun st =>
      no (responsible J A hh hT W he st off)))

end Reservations.Assembly.Discount.Cutoff.PriorityRefund
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.responsible
#print axioms Reservations.Assembly.Discount.Cutoff.PriorityRefund.fee_exposure
