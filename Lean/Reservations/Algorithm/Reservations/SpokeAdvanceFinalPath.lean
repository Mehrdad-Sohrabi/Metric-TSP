import Reservations.SpokeAdvanceOmissions

/-! The greedy prefix spans each final component using the low
prefix and high final tree labels only. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.FinalRefund
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
open Bands.Residual
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {h : ℝ} {j : ℤ}
  {i : Fin L.m} {U V : Piece n} {u v : Fin n}

omit [NeZero n] in
theorem final_path (hh : h ∈ Set.Ioc 0 0.07204) (hT : Bands.Greedy L.priorityKey T)
    (lev : (L.site i).level = j) (hU : U ∈ (L.localPlan (L.site i)).final)
    (hV : V ∈ (L.localPlan (L.site i)).final) (hu : u ∈ U) (hv : v ∈ V)
    (same : cluster (L.site i).graph (L.localPlan (L.site i)).final U =
      cluster (L.site i).graph (L.localPlan (L.site i)).final V) :
    (edgeGraph (Direct.pool L h j (high L h T j))).Reachable u v := by
  let w : Band d j (d.s (j+1)) := ⟨d.strict_price (by omega),le_rfl⟩
  have sub := L.lower_prefix (w.active lev)
  let M := edgeGraph (L.lowPrefix (d.s (j+1)))
  have inner {K : Piece n} (hk : K ∈ (L.localPlan (L.site i)).final)
      {a b : Fin n} (ha : a ∈ K) (hb : b ∈ K) : M.Reachable a b :=
    (((L.site i).mem_children.mp ((L.localPlan _).final_sub hk)).1.reach ha hb).mono
      (edgeGraph_mono sub)
  have path : M.Reachable u v := by
    have hit : V ∈ cluster (L.site i).graph (L.localPlan (L.site i)).final U :=
      same.symm ▸ cluster_self _ hV
    refine Bands.propagate_reachable (mem_cluster.mp hit).2
      (fun K => ∀ w ∈ K, M.Reachable u w) (fun _ h => inner hU hu h) ?_ v hv
    intro X Y ready run z hz
    obtain ⟨e,he⟩ := run.1.2
    obtain ⟨he,hf⟩ := mem_inter.mp he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    have nd := (mem_filter.mp (mem_filter.mp hf).1).2
    have edge : s(a,b) ∈ L.lowPrefix (d.s (j+1)) := by
      rcases lt_or_ge (c s(a,b)) (d.s (L.site i).level) with low|ge
      · exact sub (mem_filter.mpr ⟨(mem_filter.mp hf).1,low⟩)
      have age := d.band_eq.mpr ⟨ge,(mem_filter.mp hf).2⟩
      rw [lev] at hf age
      refine mem_filter.mpr ⟨hf,.inl ?_⟩
      rcases L.stage_cases s(a,b) with zero|⟨r,st⟩
      · exact zero
      obtain ⟨level,cut⟩ := (L.stage_spec st).1
      have act := w.active (L:=L) (i:=r) (d.strict_price.injective (level.symm.trans age))
      have left := active_separate w lev run.2.1 act
      have right := active_separate w lev run.2.2 act
      have aux {K : Piece n} (incl : K ⊆ L.U r ∪ L.V r) (cross : s(a,b) ∈ cutEdges K) : False := by
        rcases mem_cutEdges_pair.mp cross with p|p
        · exact disjoint_left.mp left (incl p.1) ha
        exact disjoint_left.mp right (incl p.1) hb
      exact ((mem_union.mp cut).elim (aux subset_union_left) (aux subset_union_right)).elim
    exact ((ready a ha).trans (edgeGraph_adj.mpr ⟨edge,mt Sym2.mk_isDiag_iff.mpr nd⟩).reachable).trans
      (inner run.2.2 hb hz)
  unfold M at path
  rw [←hT.prefix_reach _ (L.lowPrefix_down w.pos)] at path
  refine path.mono (edgeGraph_mono ?_)
  intro e he
  obtain ⟨tree,pre⟩ := mem_inter.mp he
  obtain ⟨under,st⟩ := mem_filter.mp pre
  rcases lt_or_ge (c e) (d.s j) with lo|ge
  · have low := L.lower_prefix ((window d j hh).active lev)
    rw [lev] at low
    exact mem_union_left _ (low (mem_filter.mpr ⟨(mem_filter.mp under).1,lo⟩))
  have age := d.band_eq.mpr ⟨ge,(mem_filter.mp under).2⟩
  have zero : L.stage e = 0 := st.resolve_right (by rw [age,←d.succ]; exact lt_irrefl _)
  rcases lt_or_ge (c e) (ceiling d j h) with cheap|price
  · exact mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp under).1,cheap⟩,.inl zero⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨tree,zero,age,price⟩)

variable (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)

def regions (j : ℤ) := (usedAt (A j) hh).image L.site

def contacts (j : ℤ) (R : d.Region) :=
  ((A j).data hh).forest.filter fun a => L.site a.1 = R

def finalKey (L : d.Schedules hx) (R : d.Region) (a : Edge L) :=
  cluster R.graph (L.localPlan R).final a.2

def splits (j : ℤ) (R : d.Region) :=
  ((contacts A hh j R).image (finalKey L R)).card - 1

omit [NeZero n] in
theorem splits_le (j : ℤ) (R : d.Region) :
    splits A hh j R ≤ ∑ s ∈ (L.localPlan R).steps, s.increase R := by
  have sub : (contacts A hh j R).image (finalKey L R) ⊆ (L.localPlan R).pieces := by
    intro u hu
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
    obtain ⟨mem,rfl⟩ := mem_filter.mp ha
    exact mem_image_of_mem _ ((A j).stays _ (mem_filter.mp (((A j).data hh).kruskal.sub mem)).1)
  have count : (L.localPlan R).pieces.card =
      1 + ∑ s ∈ (L.localPlan R).steps, s.increase R := by
    exact_mod_cast (L.localPlan R).piece_count
  have bound := card_le_card sub
  unfold splits
  omega

include hT in
theorem link_region (j : ℤ) (R : d.Region) :
    ∃ E : Labels n, E.card ≤ splits A hh j R ∧
      ∀ a ∈ contacts A hh j R, ∀ b ∈ contacts A hh j R,
        (edgeGraph (Direct.pool L h j (high L h T j ∪ E))).Reachable
          ((A j).point a).1 ((A j).point b).1 := by
  obtain ⟨S,sub,count,cover⟩ := PriorityRefund.representatives (contacts A hh j R) (finalKey L R)
  rcases S.eq_empty_or_nonempty with empty|⟨root,hr⟩
  · refine ⟨∅,by simp,?_⟩
    intro a ha
    obtain ⟨v,hv,_⟩ := cover a ha
    simp [empty] at hv
  let p := fun a => ((A j).point a).1
  let E := (S.erase root).image fun b => s(p b,p root)
  refine ⟨E,card_image_le.trans ?_,?_⟩
  · rw [card_erase_of_mem hr,count]
    exact le_rfl
  let M := edgeGraph (Direct.pool L h j (high L h T j ∪ E))
  have toRoot (a) (ha : a ∈ contacts A hh j R) : M.Reachable (p a) (p root) := by
    obtain ⟨b,hb,eq⟩ := cover a ha
    have path : (edgeGraph (Direct.pool L h j (high L h T j))).Reachable (p a) (p b) := by
      obtain ⟨ma,ra⟩ := mem_filter.mp ha
      obtain ⟨mb,rb⟩ := mem_filter.mp (sub hb)
      have ha' := (mem_filter.mp (((A j).data hh).kruskal.sub ma)).1
      have hb' := (mem_filter.mp (((A j).data hh).kruskal.sub mb)).1
      have bv := (A j).stays _ hb'
      rw [rb,←ra] at bv
      rw [←ra] at eq
      exact final_path hh hT ((A j).level _ ((A j).P.mem_contacts.mp ha').1) ((A j).stays _ ha')
        bv ((A j).point_spec ha').1 ((A j).point_spec hb').1 eq
    refine (path.mono (edgeGraph_mono (union_subset_union (Subset.refl _) subset_union_left))).trans ?_
    by_cases same : p b = p root
    · rw [same]
    exact (edgeGraph_adj.mpr ⟨mem_union_right _ (mem_union_right _
      (mem_image_of_mem (fun b => s(p b,p root)) (mem_erase.mpr ⟨mt (congrArg p) same,hb⟩))),same⟩).reachable
  exact fun a ha b hb => (toRoot a ha).trans (toRoot b hb).symm

local notation "Δ" => PriorityRefund.finals J A hh hT W

theorem regional_rank (j : ℤ) :
    ((A j).data hh).forest.card ≤ (Δ j).card + (A j).represented hh +
      ∑ R ∈ regions A hh j, splits A hh j R := by
  let F := ((A j).data hh).forest
  obtain ⟨S,sub,count,cover⟩ := PriorityRefund.representatives F Prod.fst
  choose E size joined using link_region A hh hT j
  let D := (regions A hh j).biUnion E
  have bound : D.card ≤ ∑ R ∈ regions A hh j, splits A hh j R :=
    card_biUnion_le.trans (sum_le_sum fun R _ => size R)
  change S.card = (A j).represented hh at count
  refine (PriorityRefund.final_bound J A hh hT W j D S ?_).trans
    (Nat.add_le_add (Nat.add_le_add le_rfl count.le) bound)
  intro a ha
  obtain ⟨b,hb,same⟩ := cover a ha
  refine ⟨b,hb,sub hb,same,?_⟩
  have mem : L.site a.1 ∈ regions A hh j :=
    mem_image_of_mem _ (mem_image_of_mem Prod.fst ha)
  have inside : E (L.site a.1) ⊆ D := subset_biUnion_of_mem E mem
  have path := joined (L.site a.1) a (mem_filter.mpr ⟨ha,rfl⟩) b
    (mem_filter.mpr ⟨sub hb,congrArg L.site same.symm⟩)
  exact path.mono (edgeGraph_mono (union_subset_union (Subset.refl _)
    (union_subset_union (Subset.refl _) inside)))

theorem region_payment :
    PriorityRefund.orderedCost J A hh hc hT W + unusedToll J A hh hc hT W ≤
      ∑ j ∈ J, Windows.floorPrice d j * h * (∑ R ∈ regions A hh j, splits A hh j R : ℕ) :=
  PriorityRefund.premium J A hh hc hT W (regional_rank J A hh hT W)

theorem missing_mass :
    PriorityRefund.orderedCost J A hh hc hT W + unusedToll J A hh hc hT W ≤
      ∑ j ∈ J, Windows.floorPrice d j * h *
        ∑ R ∈ regions A hh j, ((L.localPlan R).D / 2 - (L.localPlan R).bridge) := by
  refine (region_payment J A hh hc hT W).trans (sum_le_sum fun j hj => ?_)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (Windows.floor_pos d _).le hh.1.le)
  rw [Nat.cast_sum]
  refine sum_le_sum fun R _ => ?_
  have le := (Nat.cast_le (α:=ℝ)).mpr (splits_le A hh j R)
  rw [Nat.cast_sum] at le
  exact le.trans (le_sub_iff_add_le.mpr ((L.localPlan R).bridge_deficit hx))

end Reservations.Assembly.Discount.Cutoff.FinalRefund
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.final_path
#print axioms Reservations.Assembly.Discount.Cutoff.FinalRefund.missing_mass
