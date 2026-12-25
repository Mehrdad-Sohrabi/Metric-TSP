import RecursiveTSP.Contraction
import RecursiveTSP.ResidualCharges

/-!
# Exposed labels in an actual removal schedule

For an original articulation use a separated neighbor in the original
graph. In every other case use an incident slow removal. The live-set
sizes put these witnesses in priority order.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule
open TSPGap Finset Classical Exposure

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  (q : Schedule R R.children) {U V : Shore n}

def neighbors (U : Shore n) := q.survive.filter (R.graph.Adj U)

def pieces := clusters R.graph q.survive

def good := q.survive.filter fun U =>
  (q.neighbors U).Nonempty ∧ connectedOn R.graph ((cluster R.graph q.survive U).erase U) ∧
    cutSum x U - 2 ≤ 0.2 ∧ q.loss U ≤ 0.8

def slowNeighbor (U : Shore n) : Prop :=
  ∃ s ∈ q.steps, s.rate x < 0.2 ∧
    ∃ V ∈ s.ends, R.graph.Adj U V ∧ cutSum x V - 2 ≤ 58

/-- The forest estimate also applies to nonisolated vertices outside
cyclic blocks. Restricting this set to cyclic blocks can only reduce it. -/
def exposed := q.good.filter fun U => ¬R.nonarticulation U ∨ q.slowNeighbor U

theorem mem_good (h : U ∈ q.good) :
    U ∈ q.survive ∧ (q.neighbors U).Nonempty ∧
    connectedOn R.graph ((cluster R.graph q.survive U).erase U) ∧
    cutSum x U - 2 ≤ 0.2 ∧ q.loss U ≤ 0.8 :=
  mem_filter.mp h

theorem mem_exposed (h : U ∈ q.exposed) :
    U ∈ q.good ∧ (¬R.nonarticulation U ∨ q.slowNeighbor U) := mem_filter.mp h

theorem neighbors_mem (h : V ∈ q.neighbors U) : V ∈ q.survive ∧ R.graph.Adj U V :=
  mem_filter.mp h

theorem neighbors_disjoint (hu : U ∈ R.children) : Disjoint U ((q.neighbors U).biUnion id) := by
  refine disjoint_left.mpr ?_
  intro v hv hv'
  obtain ⟨V,hV,hv'⟩ := mem_biUnion.mp hv'
  obtain ⟨hs,he⟩ := q.neighbors_mem hV
  exact disjoint_left.mp (R.children_disjoint hu (q.survive_sub hs) he.ne) hv hv'

private theorem between_cut (h : Disjoint U V) : betweenEdges U V ⊆ cutEdges U := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  exact mem_cutEdges_iff''.mpr ⟨u,hu,v,mem_compl.mpr
    (fun h' => disjoint_left.mp h h' hv),rfl⟩

theorem loss_eq (hu : U ∈ R.children) :
    q.loss U = ∑ e ∈ cutEdges U \ betweenEdges U ((q.neighbors U).biUnion id), x e := by
  have hpair : ((q.neighbors U : Finset (Shore n)) : Set (Shore n)).PairwiseDisjoint id :=
    fun _ ha _ hb hne => R.children_disjoint
      (q.survive_sub (q.neighbors_mem ha).1) (q.survive_sub (q.neighbors_mem hb).1) hne
  have hd := q.neighbors_disjoint hu
  rw [sum_sdiff_eq_sub (between_cut hd),sum_betweenEdges x hd]
  unfold loss cutSum
  congr 1
  unfold pairSum
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => (sum_biUnion hpair).symm

theorem unexposed_safe (h : U ∈ q.good \ q.exposed) : q.Safe U := by
  obtain ⟨hg,hn⟩ := mem_sdiff.mp h
  obtain ⟨hs,-,-,he,hl⟩ := q.mem_good hg
  refine ⟨hs,by_contra (fun ha => hn (mem_filter.mpr ⟨hg,Or.inl ha⟩)),he,hl,?_⟩
  intro s hstep hslow V hv hv' hadj
  exact hn (mem_filter.mpr ⟨hg,Or.inr ⟨s,hstep,hslow,V,hv,hadj,hv'⟩⟩)

theorem unexposed_candidate (hx : x ∈ subtourLP n) (h : U ∈ q.good \ q.exposed) :
    U ∈ R.candidates :=
  q.safe_candidate hx (q.unexposed_safe h)

private def charge (x : Sym2 (Fin n) → ℝ) (U V : Shore n) (B : Finset (Shore n)) :=
  (Step.mk ∅ U V B).b x

theorem missing_bound (hx : x ∈ subtourLP n) (hu : U ∈ q.survive)
    (hv : V ∈ R.children \ q.survive) {B : Finset (Shore n)}
    (hb : (cluster R.graph q.survive U).erase U ⊆ B) :
    (∑ e ∈ betweenEdges U V, x e) + charge x U V B ≤ q.loss U := by
  have hc := q.survive_sub hu
  obtain ⟨hV,hgone⟩ := mem_sdiff.mp hv
  have hd := R.children_disjoint hc hV (fun he => hgone (he ▸ hu))
  let W := (q.neighbors U).biUnion id
  have hdis : Disjoint V W := by
    refine disjoint_left.mpr ?_
    intro v hv hv'
    obtain ⟨A,hA,ha⟩ := mem_biUnion.mp hv'
    have hs := (q.neighbors_mem hA).1
    exact disjoint_left.mp (R.children_disjoint hV (q.survive_sub hs)
      (fun he => hgone (he.symm ▸ hs))) hv ha
  have hsub : betweenEdges U V ⊆ cutEdges U \ betweenEdges U W := by
    intro e he
    refine mem_sdiff.mpr ⟨between_cut hd he,?_⟩
    intro he'
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    obtain ⟨a,ha,b,hb,heq⟩ := (mem_filter.mp he').2
    rcases Sym2.eq_iff.mp heq with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact disjoint_left.mp hdis hv hb
    · exact disjoint_left.mp hd ha hv
  rw [q.loss_eq hc, add_comm, ← le_sub_iff_add_le, ← sum_sdiff_eq_sub hsub]
  unfold charge Step.b Step.forbidden
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun e _ _ => hx.1 e)
  intro e he
  obtain ⟨hf,hne⟩ := mem_sdiff.mp he
  obtain ⟨hcut,hother⟩ := mem_sdiff.mp hf
  refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hcut,?_⟩,hne⟩
  intro hbad
  obtain ⟨a,ha,b,hb',he'⟩ := (mem_filter.mp hbad).2
  obtain ⟨A,hA,hm⟩ := mem_biUnion.mp hb'
  obtain ⟨hs,hadj⟩ := q.neighbors_mem hA
  exact hother (mem_filter.mpr ⟨mem_univ _,a,ha,b,
    mem_biUnion.mpr ⟨A,hb (adjacent_mem hu hs hadj),hm⟩,he'⟩)

theorem deleted_bound (hx : x ∈ subtourLP n) :
    ((R.children \ q.survive).card : ℝ) ≤ q.removed := by
  have hcount := q.decompose (fun _ => (1 : ℝ))
  simp only [sum_const,nsmul_eq_mul,mul_one] at hcount
  have hp : (∑ s ∈ q.steps, (1 + 1 : ℝ)) ≤ ∑ s ∈ q.steps, cutSum x (s.U ∪ s.V) := by
    refine sum_le_sum ?_
    intro s hs
    have ha := (q.selected s hs).toAvailable
    have hu := ha.sub ha.left
    have hv := ha.sub ha.right
    rw [one_add_one_eq_two]
    refine hx.2.2 _ ((R.mem_children.mp hu).1.nonempty.mono subset_union_left) ?_
    obtain ⟨A,hA,-⟩ := ha.comp
    have hc := ha.sub (s.rest_sub hA)
    obtain ⟨a,hm⟩ := (R.mem_children.mp hc).1.nonempty
    have hu' := R.children_disjoint hc hu (mem_erase.mp (mem_erase.mp hA).2).1
    have hv' := R.children_disjoint hc hv (mem_erase.mp hA).1
    intro he
    exact disjoint_left.mp (disjoint_union_right.mpr ⟨hu',hv'⟩) hm (he.symm ▸ mem_univ _)
  have hd : (∑ _ ∈ q.discarded, (1 : ℝ)) ≤ ∑ U ∈ q.discarded, cutSum x U :=
    sum_le_sum fun U hu => by linarith only [R.child_excess hx (q.discarded_sub hu)]
  simp only [sum_const,nsmul_eq_mul,mul_one] at hp hd
  rw [card_sdiff_of_subset q.survive_sub,Nat.cast_sub (card_le_card q.survive_sub),removed]
  linarith only [hp,hd,hcount]


private structure Witness (q : Schedule R R.children) (i : ↥q.exposed) where
  a : Shore n
  v : ↥(R.children \ q.survive)
  L : Finset (Shore n)
  r : ℕ
  in_part : a ∈ (cluster R.graph q.survive i.val).erase i.val
  anchor : R.graph.Adj i.val a
  adj : R.graph.Adj i.val v.val
  cases :
    (r = 0 ∧ L = R.children ∧
      ¬(Exposure.remaining R.graph (L.erase i.val)).Reachable a v.val) ∨
    (∃ s ∈ q.steps, L = s.live ∧ r = R.children.card + 1 - s.live.card ∧
      s.rate x < 0.2 ∧ cutSum x v.val - 2 ≤ 58 ∧ v.val ∈ s.ends)

private theorem exists_witness (i : ↥q.exposed) : Nonempty (Witness q i) := by
  obtain ⟨hg,hcase⟩ := q.mem_exposed i.property
  obtain ⟨hs,⟨a,ha⟩,hc,-,-⟩ := q.mem_good hg
  obtain ⟨ha,hadj⟩ := q.neighbors_mem ha
  have hh := adjacent_mem hs ha hadj
  rcases hcase with h | ⟨s,hstep,hslow,v,hv,hlink,hlow⟩
  · have hb : ¬connectedOn R.graph (R.children.erase i.val) :=
      fun hn => h (R.lift_nonart (q.survive_sub hs) hn)
    obtain ⟨v,hv,hlink,hsep⟩ :=
      articulation_neighbor R.graph_connected q.survive_sub hs hh hc hb
    exact ⟨⟨a,⟨v,hv⟩,R.children,0,hh,hadj,hlink,.inl ⟨rfl,rfl,hsep⟩⟩⟩
  · have hmem : v ∈ R.children \ q.survive := by
      refine mem_sdiff.mpr ⟨q.initial s hstep (Step.ends_sub
        (q.selected s hstep).toAvailable hv),?_⟩
      intro h
      exact disjoint_left.mp s.disjoint_ends hv (q.after s hstep (mem_filter.mp h).1)
    exact ⟨⟨a,⟨v,hmem⟩,s.live,R.children.card+1-s.live.card,hh,hadj,hlink,
      .inr ⟨s,hstep,rfl,rfl,hslow,hlow,hv⟩⟩⟩

namespace Witness
variable {q} {i j : ↥q.exposed} (w : Witness q i)

theorem cover : q.survive ⊆ w.L := by
  rcases w.cases with ⟨-,he,-⟩ | ⟨s,hs,he,-⟩
  · rw [he]
    exact q.survive_sub
  · rw [he]
    exact (filter_subset _ q.final).trans ((q.after s hs).trans s.rest_sub)

theorem later (t : Witness q j) (hle : w.r ≤ t.r) : t.v.val ∈ w.L := by
  rcases w.cases with ⟨-,he,-⟩ | ⟨s,hs,he,hr,-⟩
  · rw [he]
    exact (mem_sdiff.mp t.v.property).1
  rw [he]
  have hs' := card_le_card (q.initial s hs)
  rcases t.cases with ⟨hr',-⟩ | ⟨s',hs',-,hr',-,-,he'⟩
  · omega
  have hm := Step.ends_sub (q.selected s' hs').toAvailable he'
  by_cases heq : s = s'
  · exact heq.symm ▸ hm
  rcases q.order _ hs _ hs' heq with h | h
  · exact s.rest_sub (h hm)
  · have hlt := card_lt_card (Finset.ssubset_of_subset_of_ssubset h
      (Step.rest_strict (q.selected s' hs').toAvailable))
    omega

theorem separated (hr : w.r = 0) :
    ¬(Exposure.remaining R.graph (w.L.erase i.val)).Reachable w.a w.v.val := by
  rcases w.cases with ⟨-,-,h⟩ | ⟨s,hs,-,hr',-⟩
  · exact h
  · have := card_le_card (q.initial s hs)
    omega

theorem slow (hr : 0 < w.r) : cutSum x w.v.val - 2 ≤ 58 := by
  rcases w.cases with ⟨he,-⟩ | ⟨s,-,-,-,-,h,-⟩
  · omega
  · exact h

theorem priority (hr : 0 < w.r) :
    let B := component R.graph (w.L.erase i.val) w.v.val w.a
    let t : Step n := ⟨w.L,i.val,w.v.val,B⟩
    (∃ b ∈ B, R.graph.Adj w.v.val b) →
    0.006 * (1 + 2*t.b x + t.e x/2) ≤ t.rate x → t.rate x < 0.2 := by
  rcases w.cases with ⟨he,-⟩ | ⟨s,hs,he,-,hlow,-⟩
  · omega
  intro B t htouch htest
  have hi := (q.mem_good (q.mem_exposed i.property).1).1
  have ha := mem_erase.mp w.in_part
  have ham := (mem_cluster.mp ha.2).1
  have hrest : w.a ∈ t.rest := mem_erase.mpr
    ⟨fun h : w.a = w.v.val => (mem_sdiff.mp w.v.property).2 (h ▸ ham),mem_erase.mpr ⟨ha.1,w.cover ham⟩⟩
  refine lt_of_le_of_lt ((q.selected s hs).best t he ?_) hlow
  refine ⟨⟨?_,w.cover hi,w.later w le_rfl,w.adj,⟨w.a,hrest,rfl⟩,?_,htouch⟩,htest⟩
  · exact (show t.live = s.live from he).symm ▸ q.initial s hs
  · exact ⟨w.a,mem_component.mpr ⟨hrest,SimpleGraph.Reachable.refl _⟩,w.anchor⟩
end Witness


theorem piece_sub {C : Finset (Shore n)} (hC : C ∈ q.pieces) : C ⊆ q.survive := by
  obtain ⟨v,-,rfl⟩ := mem_image.mp hC
  exact fun _ hv => (mem_cluster.mp hv).1

def forests (hx : x ∈ subtourLP n) :
    Exposure.Data (Shore n) ↥q.pieces ↥(R.children \ q.survive) ↥q.exposed := by
  let w (i : ↥q.exposed) := (q.exists_witness i).some
  have hg (i : ↥q.exposed) := q.mem_good (q.mem_exposed i.property).1
  exact {
    G := R.graph
    part := Subtype.val
    d := Subtype.val
    left := fun i => ⟨cluster R.graph q.survive i.val,mem_image_of_mem _ (hg i).1⟩
    right := fun i => (w i).v
    u := Subtype.val
    anchor := fun i => (w i).a
    rank := fun i => (w i).r
    live := fun i => (w i).L
    inj := Subtype.val_injective
    inside := fun i => cluster_self _ (hg i).1
    absent := fun j c h => (mem_sdiff.mp j.property).2 (q.piece_sub c.property h)
    incident := fun i => (w i).adj
    anchor_mem := fun i => (w i).in_part
    anchor_adj := fun i => (w i).anchor
    present := fun i c => (q.piece_sub c.property).trans (w i).cover
    survive := fun i j => (w i).later (w j)
    nonart := fun i c a b ha hb =>
      erase_connected c.property (hg i).2.2.1 a ha b hb
    art := fun i => (w i).separated
    mass := fun U V => ∑ e ∈ betweenEdges U V, x e
    b := charge x
    excess := fun U => cutSum x U - 2
    nn := fun _ _ => sum_nonneg fun e _ => hx.1 e
    low := fun i => (hg i).2.2.2.1
    slow := fun i => (w i).slow
    missing := fun i _ h _ =>
      (q.missing_bound hx (hg i).1 (w i).v.property h).trans (hg i).2.2.2.2
    priority := fun i => (w i).priority
  }

/-- Equation (20) for the schedule, before substituting (19).
The component deficit is zero when the surviving graph is empty. -/
theorem exposed_bound (hx : x ∈ subtourLP n) :
    (q.exposed.card : ℝ) ≤ q.removed + max ((q.pieces.card : ℝ) - 1) 0 := by
  have hR := q.deleted_bound hx
  rcases q.survive.eq_empty_or_nonempty with h | ⟨v,hv⟩
  · have he : q.exposed = ∅ := eq_empty_iff_forall_notMem.mpr fun u hu =>
      notMem_empty u (h ▸ (q.mem_good (q.mem_exposed hu).1).1)
    rw [he,card_empty,Nat.cast_zero]
    exact add_nonneg (le_trans (by positivity) hR) (le_max_right ..)
  · have : Nonempty ↥q.pieces :=
      ⟨⟨cluster R.graph q.survive v,mem_image_of_mem _ hv⟩⟩
    have hk := (q.forests hx).count
    rw [Fintype.card_coe,Fintype.card_coe,Fintype.card_coe] at hk
    have hk' : (q.exposed.card : ℝ) + 1 ≤
        (q.pieces.card : ℝ) + ((R.children \ q.survive).card : ℝ) := by exact_mod_cast hk
    linarith only [hk',hR,le_max_left ((q.pieces.card : ℝ) - 1) 0]

end RecursiveTSP.Price.Grid.Region.Schedule
