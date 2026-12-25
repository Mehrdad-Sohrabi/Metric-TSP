import Reservations.SpokeAdvanceClassPrice

/-! Choose the best orientation and principal class of an ordinary
step. Every new endpoint is still in the original live set. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 290000
set_option maxRecDepth 3500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {C E U V : Piece n} {e : Label n} {t : ℝ}

def ports (L : d.Schedules hx) (i : Fin L.m) (U C : Piece n) :=
  betweenEdges U C ∩ d.F ((L.site i).level+1)

def links (L : d.Schedules hx) (i : Fin L.m) (C : Piece n) :=
  ports L i (L.U i) C ∪ ports L i (L.V i) C

def eligible (L : d.Schedules hx) (i : Fin L.m) (C : Piece n) :=
  (ports L i (L.U i) C).Nonempty ∧ (ports L i (L.V i) C).Nonempty

structure Grouping (L : d.Schedules hx) (i : Fin L.m) where
  pieces : Finset (Piece n)
  inside : ∀ C ∈ pieces, C ⊆ L.rest i
  separate : ∀ C ∈ pieces, ∀ E ∈ pieces, ∀ e ∈ links L i C, e ∈ links L i E → C = E
  touches : ∀ C ∈ pieces, (links L i C).Nonempty
  primary : ∃ C ∈ pieces, L.C i ⊆ C
  cover : ∀ U ∈ (L.step i).ends, ∀ e ∈ L.bills (L.topPrice i) i U,
    ∃ C ∈ pieces, e ∈ ports L i U C

theorem port_all (hu : U ∈ (L.step i).ends) (sub : C ⊆ L.rest i) (he : e ∈ ports L i U C) :
    e ∈ L.allBills i := by
  obtain ⟨link,ok⟩ := mem_inter.mp he
  have dis := (end_rest hu).mono_right sub
  refine mem_filter.mpr ⟨(mem_filter.mp ok).1,L.stage_witness (fun _ h => mem_biUnion.mpr ⟨U,L.ends_live hu,h⟩)
    (sub.trans (L.rest_sub _)) ((L.end_cell hu).1.price dis link) ok link ?_⟩
  have cut : e ∈ cutEdges U := by
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp link).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_right.mp dis hb⟩)
  rcases mem_insert.mp hu with rfl|hv
  · exact mem_union_left _ cut
  obtain rfl := mem_singleton.mp hv
  exact mem_union_right _ cut

theorem link_all (sub : C ⊆ L.rest i) (he : e ∈ links L i C) :
    e ∈ L.allBills i :=
  (mem_union.mp he).elim (port_all (mem_insert_self ..) sub)
    (port_all (mem_insert_of_mem (mem_singleton_self _)) sub)

theorem linked (hu : U ∈ (L.step i).ends) (he : e ∈ ports L i U C) :
    e ∈ links L i C := by
  rcases mem_insert.mp hu with rfl|hv
  · exact mem_union_left _ he
  obtain rfl := mem_singleton.mp hv
  exact mem_union_right _ he

theorem enlarge (sub : C ⊆ E) : betweenEdges U C ⊆ betweenEdges U E := by
  intro e he
  obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
  exact mem_betweenEdges_pair.mpr (.inl ⟨ha,sub hb⟩)

def value (x : Vec n) (U C : Piece n) := 1 - ∑ e ∈ cutEdges U \ betweenEdges U C, x e

variable (W : Realized L T) (G : Grouping L i)

include W in
theorem principal_ok (sub : L.C i ⊆ C) :
    eligible L i C ∧ (L.trial i).z ≤ value x (L.U i) C := by
  have pair : W.plan.b i ∈ betweenEdges (L.V i) (L.C i) := (Slot.original W i).second
  have pr : W.plan.alt i ∈ betweenEdges (L.U i) (L.C i) := (W.repair i).1
  have edge {U : Piece n} {e : Label n} (hu : U ∈ (L.step i).ends)
      (p : e ∈ betweenEdges U (L.C i)) (cheap : c e < L.topPrice i) : e ∈ ports L i U C := by
    have cut : e ∈ cutEdges U := by
      obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp p).2
      exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_right.mp (end_rest hu) (L.C_sub i hb)⟩)
    exact mem_inter.mpr ⟨enlarge sub p,mem_filter.mpr ⟨cutEdges_subset_edgeFinset'' _ cut,cheap⟩⟩
  refine ⟨⟨⟨_,edge (mem_insert_self ..) pr (W.repair i).2.1⟩,
    ⟨_,edge (mem_insert_of_mem (mem_singleton_self _)) pair (W.prices i).2.1.2⟩⟩,?_⟩
  rw [← W.rate,Plan.rate,W.left,W.allowed]
  exact sub_le_sub le_rfl (mass_sub hx (sdiff_subset_sdiff (Subset.refl _) (enlarge sub)))

structure Best (D : Slot L i) : Prop where
  piece : D.C ∈ G.pieces
  mate : D.mate = W.plan.a i
  repair : D.swap ∈ ports L i D.U D.C
  link : D.link ∈ ports L i D.V D.C
  left : ∀ e ∈ ports L i D.U D.C, c D.swap ≤ c e
  right : ∀ e ∈ ports L i D.V D.C, c D.link ≤ c e
  maximal : ∀ C ∈ G.pieces, eligible L i C → ∀ U ∈ (L.step i).ends, value x U C ≤ rate D
  improved : (L.trial i).z ≤ rate D

theorem best_exists : ∃ D : Slot L i, Best W G D := by
  let P := ((L.step i).ends ×ˢ (G.pieces.filter (eligible L i)))
  obtain ⟨C,mem,sub⟩ := G.primary
  obtain ⟨both,oldle⟩ := principal_ok W sub
  have live : (L.U i,C) ∈ P := mem_product.mpr ⟨mem_insert_self ..,mem_filter.mpr ⟨mem,both⟩⟩
  obtain ⟨⟨X,K⟩,chosen,maximal⟩ := exists_max_image P (fun q => value x q.1 q.2) ⟨_,live⟩
  obtain ⟨hx',key⟩ := mem_product.mp chosen
  obtain ⟨key,ok⟩ := mem_filter.mp key
  obtain ⟨Y,ends⟩ : ∃ Y, L.Ends i X Y := by
    rcases mem_insert.mp hx' with p|p
    · exact ⟨L.V i,.inl ⟨p,rfl⟩⟩
    exact ⟨L.U i,.inr ⟨mem_singleton.mp p,rfl⟩⟩
  have havePort {U : Piece n} (hu : U ∈ (L.step i).ends) : (ports L i U K).Nonempty := by
    rcases mem_insert.mp hu with rfl|p
    · exact ok.1
    obtain rfl := mem_singleton.mp p
    exact ok.2
  obtain ⟨p,hp,pc⟩ := exists_min_image _ c (havePort ends.mem.1)
  obtain ⟨b,hb,bc⟩ := exists_min_image _ c (havePort ends.mem.2)
  have old : W.plan.a i ∈ betweenEdges X Y := by
    rcases ends with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (Slot.original W i).pair
    rw [Bands.Region.swap_between]
    exact (Slot.original W i).pair
  let D : Slot L i := ⟨X,Y,K,ends,G.inside K key,W.plan.a i,b,p,old,(mem_inter.mp hb).1,
    (mem_inter.mp hp).1,(W.prices i).1.2,(mem_filter.mp (mem_inter.mp hb).2).2⟩
  have best : ∀ R ∈ G.pieces, eligible L i R → ∀ U ∈ (L.step i).ends, value x U R ≤ value x X K :=
    fun R hR elig U hu => maximal (U,R) (mem_product.mpr ⟨hu,mem_filter.mpr ⟨hR,elig⟩⟩)
  have le : (L.trial i).z ≤ value x X K := oldle.trans (maximal (L.U i,C) live)
  have eq : rate D = value x X K := rfl
  refine ⟨D,?_⟩
  constructor
  · exact key
  · rfl
  · exact hp
  · exact hb
  · exact pc
  · exact bc
  · rw [eq]; exact best
  · rw [eq]; exact le

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.best_exists
