import Shift.Links

/-!
# The computed attachment table encodes an incidence plan

The assembly argument follows Reservations.PairConstruction, with the
witnesses replaced by the three deterministic minimum-label selectors.
-/
namespace Reservations.ShiftMachine
open MetricTSP TSPGap Finset Bands RecursiveTSP RecursiveTSP.Pricing

variable {n : ℕ} {c : Prices n} {x : Vec n} {d : Bands (realCost c) x}
  {hx : x ∈ TSPGap.subtourLP n} {P : Schedules d hx} {es : Reservations.Edges}
  {T : Prim.Links n} {i : Fin P.m} {r r' : Event} {data : Layout}

lemma cheapest_congr (c : Prices n) (es : Reservations.Edges) {U V U' V' : Node}
    (hu : decode n U = decode n U') (hv : decode n V = decode n V') :
    cheapest (input c) (es,U,V) = cheapest (input c) (es,U',V') := by
  have he : bidders (input c) (es,U,V) = bidders (input c) (es,U',V') := by
    rw [bidders,bidders,normalize_input,Prim.cities_correct]
    apply List.filter_congr
    rintro ⟨a,b⟩ h
    obtain ⟨ha,hb⟩ := all_pairs_iff.mp h
    let i : Fin n := ⟨a,ha⟩
    let j : Fin n := ⟨b,hb⟩
    apply Bool.eq_iff_iff.mpr
    change permits (es,U,V) (i.val,j.val) = true ↔ permits (es,U',V') (i.val,j.val) = true
    simp only [permits,Bool.and_eq_true,between_iff,hu,hv]
  rw [cheapest,cheapest,he]

lemma attachments_congr (es : Reservations.Edges) (h : Match P r i) (h' : Match P r' i) :
    attachments (input c) es r = attachments (input c) es r' := by
  have he := h.2.trans h'.2.symm
  have hu : decode n r.2.2.1.1 = decode n r'.2.2.1.1 := congrArg Region.Step.U he
  have hv : decode n r.2.2.1.2 = decode n r'.2.2.1.2 := congrArg Region.Step.V he
  have hf := (principal_eq h).trans (principal_eq h').symm
  exact Prod.ext (cheapest_congr c es hu hv)
    (Prod.ext (cheapest_congr c es hv hf) (cheapest_congr c _ hu hf))

def Actual (Q : P.Realized T) (row : LabelsRow) (i : Fin P.m) : Prop :=
  Match P row.1 i ∧ Names row.2.1 (Q.plan.a i) ∧ Names row.2.2.1 (Q.plan.b i) ∧
    Names row.2.2.2 (Q.plan.alt i)

def ListsPlan (Q : P.Realized T) (ls : Table) : Prop :=
  (∀ row ∈ ls, ∃ i, Actual Q row i) ∧ ∀ i, ∃ row ∈ ls, Actual Q row i

theorem make_plan (hc : Metric c) (hr : Represents es T.val) (hT : Greedy P.priorityKey T)
    (hall : Coverage P data) : ∃ Q : P.Realized T, ListsPlan Q (labelRows (input c) es data) := by
  choose row hrow hm using hall.complete
  choose a ha ha' ha'' ma na using fun i => mate_link hc hr hT (hm i)
  choose b hb hb' hb'' mb nb using fun i => second_link hc hr hT (hm i)
  choose z hz hz' mz nz using fun i => repair_link hc es (hm i)
  obtain ⟨G,hG⟩ := P.split_tree (a := a) (b := b)
    (fun i => ⟨ha i,ha' i,ha'' i⟩) (fun i => ⟨hb i,hb' i,hb'' i⟩)
  have hedge := subset_edgeFinset_of_isSpanningTree hT.tree
  have small (i : Fin P.m) (A : Reservations.Piece n)
      (h : ∀ u ∈ A, ∀ v ∈ A, (edgeGraph (P.pre i)).Reachable u v) :
      Joined (before G a b i) A :=
    fun u hu v hv => P.reach_before hT hG ha' hb' (h u hu v hv)


  let Q : Incidence.Plan n P.m := {
    G := G
    a := a
    b := b
    alt := z
    U := P.U
    W := P.V
    C := P.C
    S := fun i => betweenEdges (P.U i) (P.C i)
    uv := fun i => Region.Step.disjoint_uv (P.avail i)
    uc := fun i => (P.avail i).leftC
    wc := fun i => (P.avail i).rightC
    pair := fun i => (mem_filter.mp ((P.kind_zero (ha' i)).mp (ha'' i))).2
    second := fun i => (mem_filter.mp ((P.kind_one (hb' i)).mp (hb'' i))).2
    allowed := fun _ _ he => (mem_filter.mp he).2
    cheap := hz
    earlier := fun i j h => ⟨
      fun he => P.pre_avoids (P.earlier_pre (hedge (ha i)) (ha' i) h) le_rfl rfl
        (mem_union.mpr (.inl he)),
      fun he => P.pre_avoids (P.earlier_pre (hedge (hb i)) (hb' i) h) le_rfl rfl
        (mem_union.mpr (.inl he))⟩
    parts := fun i => ⟨
      small i _ (fun _ hu _ hv => ((P.U_cell i).reach hu hv).mono (edgeGraph_mono (P.lower_pre i))),
      small i _ (fun _ hu _ hv => ((P.V_cell i).reach hu hv).mono (edgeGraph_mono (P.lower_pre i))),
      small i _ (fun _ hu _ hv => P.pre_reach_C hu hv)⟩
    loopless := by
      intro e he
      have h : e ∈ T.val := by
        rw [← hG]
        exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl he)))
      exact hT.tree.1 e h
    connected := by rw [hG]; exact hT.tree.2.2


  }
  refine ⟨⟨Q,hG,rfl,rfl,rfl,rfl,?_,?_,fun i => ⟨hz i,hz' i,mz i⟩⟩,?_⟩
  · intro i
    exact ⟨ha' i,ha'' i,P.link_cheap (P.U_live i) (P.V_live i)
      (P.U_cell i) (Region.Step.disjoint_uv (P.avail i)) (ha' i)
      (fun hs => (P.kind_zero hs).mpr) (ma i) (fun _ h => mem_union.mpr (.inl h))⟩
  · intro i
    exact ⟨hb' i,hb'' i,P.link_cheap (P.V_live i) ((P.C_sub i).trans (P.rest_sub i))
      (P.V_cell i) (P.avail i).rightC (hb' i)
      (fun hs => (P.kind_one hs).mpr) (mb i) (fun _ h => mem_union.mpr (.inr h))⟩
  · constructor
    · intro v hv
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hv
      obtain ⟨i,hi⟩ := hall.sound r hr
      refine ⟨i,hi,?_⟩
      dsimp only
      rw [attachments_congr es hi (hm i)]
      exact ⟨na i,nb i,nz i⟩
    · intro i
      exact ⟨_,List.mem_map.mpr ⟨_,hrow i,rfl⟩,hm i,na i,nb i,nz i⟩

end Reservations.ShiftMachine
