import Reservations.SpokeAdvanceClassBilling

/-! Quotient classes formed by an arbitrary graph containing the
pre-removal prefix. Only vertices in the original remainder may be
used as new attachment or repair endpoints. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {C E U V : Piece n} {e : Label n} {u v : Fin n}
  {F : Labels n}

def classAt (L : d.Schedules hx) (i : Fin L.m) (F : Labels n) (u : Fin n) :=
  L.rest i ∩ spanAt F u

def parts (L : d.Schedules hx) (i : Fin L.m) (F : Labels n) :=
  (univ.image (classAt L i F)).filter (fun C => (links L i C).Nonempty)

theorem part_of_mem (hc : C ∈ parts L i F) (hu : u ∈ C) : C = classAt L i F u := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
  have eq := SimpleGraph.ConnectedComponent.sound (spanAt_mem.mp (mem_inter.mp hu).2)
  unfold classAt spanAt
  rw [eq]

theorem part_path (hc : C ∈ parts L i F) (hu : u ∈ C) (hv : v ∈ C) :
    (edgeGraph F).Reachable u v := by
  rw [part_of_mem hc hu] at hv
  exact spanAt_mem.mp (mem_inter.mp hv).2

theorem part_sub (hc : C ∈ parts L i F) : C ⊆ L.rest i := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp (mem_filter.mp hc).1
  exact inter_subset_left

theorem ends_part (he : e ∈ links L i C) :
    ∃ a ∈ L.U i ∪ L.V i, ∃ b ∈ C, e = s(a,b) := by
  rcases mem_union.mp he with h|h
  · obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp (mem_inter.mp h).1).2
    exact ⟨a,mem_union_left _ ha,b,hb,eq⟩
  obtain ⟨a,ha,b,hb,eq⟩ := (mem_filter.mp (mem_inter.mp h).1).2
  exact ⟨a,mem_union_right _ ha,b,hb,eq⟩

theorem members_rest (L : d.Schedules hx) (i : Fin L.m) :
    Disjoint (L.U i ∪ L.V i) (L.rest i) := disjoint_union_left.mpr
  ⟨end_rest (mem_insert_self ..),end_rest (mem_insert_of_mem (mem_singleton_self _))⟩

theorem part_unique (hc : C ∈ parts L i F) (he : E ∈ parts L i F)
    (one : e ∈ links L i C) (two : e ∈ links L i E) : C = E := by
  obtain ⟨a,ha,b,hb,rfl⟩ := ends_part one
  obtain ⟨u,hu,v,hv,eq⟩ := ends_part two
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact (part_of_mem hc hb).trans (part_of_mem he hv).symm
  exact (disjoint_left.mp (members_rest L i) ha (part_sub he hv)).elim

theorem base_class (incl : L.pre i ⊆ F) :
    ∃ C ∈ parts L i F, L.C i ⊆ C := by
  obtain ⟨e,he,cheap,_⟩ := L.get_repair i
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  have sub : L.C i ⊆ classAt L i F b := fun _ h => mem_inter.mpr ⟨L.C_sub i h,
    spanAt_mem.mpr ((block_pre (L.primary i) hb h).mono (edgeGraph_mono incl))⟩
  have cut : s(a,b) ∈ cutEdges (L.U i) := mem_cutEdges_pair.mpr
    (.inl ⟨ha,disjoint_right.mp (L.primary i).left hb⟩)
  have mem : s(a,b) ∈ ports L i (L.U i) (classAt L i F b) := mem_inter.mpr
    ⟨enlarge sub he,mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ cut,cheap⟩⟩
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ b),
    ⟨_,mem_union_left _ mem⟩⟩,sub⟩

theorem find_part (F : Labels n) (hU : U ∈ (L.step i).ends)
    (he : e ∈ L.bills (L.topPrice i) i U) :
    ∃ C ∈ parts L i F, e ∈ ports L i U C := by
  obtain ⟨D,block,link⟩ := L.locate hU he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp link).2
  have dest : b ∈ classAt L i F b :=
    mem_inter.mpr ⟨block.in_rest hb,spanAt_mem.mpr .rfl⟩
  have low : s(a,b) ∈ d.F ((L.site i).level+1) := (mem_filter.mp (mem_inter.mp he).1).1
  have mem : s(a,b) ∈ ports L i U (classAt L i F b) :=
    mem_inter.mpr ⟨mem_betweenEdges_pair.mpr (.inl ⟨ha,dest⟩),low⟩
  exact ⟨_,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ b),⟨_,linked hU mem⟩⟩,mem⟩

def groups (L : d.Schedules hx) (i : Fin L.m) (F : Labels n) (incl : L.pre i ⊆ F) :
    Grouping L i where
  pieces := parts L i F
  inside := fun _ h => part_sub h
  separate := fun _ hc _ he _ => part_unique hc he
  touches := fun _ h => (mem_filter.mp h).2
  primary := base_class incl
  cover := fun _ h _ => find_part F h

theorem classify (F : Labels n) (he : e ∈ L.allBills i) :
    e ∈ betweenEdges (L.U i) (L.V i) ∨ ∃ C ∈ parts L i F, e ∈ links L i C := by
  by_cases mate : e ∈ betweenEdges (L.U i) (L.V i)
  · exact .inl mate
  obtain ⟨tree,st⟩ := mem_filter.mp he
  obtain ⟨U,hu,hit⟩ : ∃ U ∈ (L.step i).ends, e ∈ cutEdges U := by
    rcases mem_union.mp (L.stage_spec st).1.2 with left|right
    · exact ⟨_,mem_insert_self ..,left⟩
    exact ⟨_,mem_insert_of_mem (mem_singleton_self _),right⟩
  have bill : e ∈ L.bills (L.topPrice i) i U := mem_inter.mpr
    ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨tree,(d.band_eq.mp (L.stage_spec st).1.1).2⟩,st⟩,
      mem_sdiff.mpr ⟨hit,mate⟩⟩
  obtain ⟨C,hC,m⟩ := find_part F hu bill
  exact .inr ⟨C,hC,linked hu m⟩

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.groups
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.classify
