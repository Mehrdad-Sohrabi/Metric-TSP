import CloudKeepOpenSides
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Correctness of a complete opening ticket, including side multiplicities -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Laminar
open Bands Region Region.Step Region.Schedule Schedules Grid Route Residual Paths.Pairs
open Paper.Cable Flex Flex.Measure SmallCut MetricTSP ScanPrice
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600

def ticket (v : Rate) (M : ScanPrice.Ledger) (p : Location) : Ticket :=
  (attachments v p, menus v M p)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {L : d.Schedules hx} {R : d.Region} {cs xs : List ℚ} {s : ℚ}
    {p : Location} {t : Region.Step n} {M : ScanPrice.Ledger}

local notation "v₀" => ((n,cs,xs),s)

theorem attachments_spec (h : Context R cs xs s) (hp : AtStep t p) (ha : t.Available R) :
    ∃ a : SideLinks R t, Copies a.kept (attachments v₀ p) := by
  let K := sideCities v₀ p
  obtain ⟨nd,eq⟩ := list_sides h hp ha
  have ex (D) (hd : D ∈ t.sides R) :
      ∃ W ∈ K, members n W = group D := by
    rw [← List.mem_map,←List.mem_toFinset,eq]
    exact mem_image_of_mem _ hd
  choose! W hw he using ex
  have labs D (hd : D ∈ t.sides R) := attachment_spec h hp ha (he D hd) hd
  let : Nonempty (Label n) := ⟨(find_label ha.adj).choose⟩
  choose! b names cheap joins using labs
  let a : SideLinks R t := ⟨b,joins,cheap⟩
  have ex' (w : Cell) (hw : w ∈ K) :
      ∃ D ∈ t.sides R, group D = members n w :=
    mem_image.mp (eq ▸ List.mem_toFinset.mpr (List.mem_map_of_mem hw))
  choose! f hf hg using ex'
  have inj : Set.InjOn f ↑K.toFinset := by
    intro u hu v hv eq
    have hu' := List.mem_toFinset.mp hu
    have hv' := List.mem_toFinset.mp hv
    apply ((List.nodup_map_iff_inj_on nd.of_map).mp nd) u hu' v hv'
    rw [← hg u hu',← hg v hv',eq]
  have full : (K.map f).toFinset = t.sides R := by
    ext D
    rw [List.mem_toFinset,List.mem_map]
    constructor
    · rintro ⟨w,hw,rfl⟩
      exact hf _ hw
    intro hd
    exact ⟨_,hw D hd,group_inj ha (hf _ (hw D hd)) hd ((hg _ (hw D hd)).trans (he D hd))⟩
  have rel (K' : Cells) (sub : K' ⊆ K) :
      Copies (↑((K'.map f).map b) : Multiset (Label n)) (K'.map (attachment v₀ p)) := by
    induction K' with
    | nil => exact .nil
    | cons w ws ih =>
      have hK := sub (List.mem_cons_self ..)
      have hD := hf _ hK
      have eq : W (f w) = w := by
        apply ((List.nodup_map_iff_inj_on nd.of_map).mp nd) _ (hw _ hD) _ hK
        exact (he _ hD).trans (hg _ hK)
      have name := names _ hD
      rw [eq] at name
      exact .add name (ih (fun _ h => sub (List.mem_cons_of_mem _ h)))
  refine ⟨a,?_⟩
  have d : (K.map f).Nodup := List.Nodup.map_on (fun a ha b hb eq =>
    inj (List.mem_toFinset.mpr ha) (List.mem_toFinset.mpr hb) eq) (List.Nodup.of_map _ nd)
  have val : (K.map f : Multiset (Finset (Piece n))) = (t.sides R).val := by
    rw [← full,List.toFinset_val,d.dedup]
  have out := rel K (List.Subset.refl _)
  change Copies ((K.map f : Multiset (Finset (Piece n))).map b) _ at out
  rw [val] at out
  exact out

theorem ready (h : Context R cs xs s) (hp : AtStep t p)
    (ha : t.Available R) (hm : LedgerFor (L.quoted (Grid.PriceFamily.paperChords L) R) s M) :
    Nonempty (Ready L R t (ticket v₀ M p)) := by
  obtain ⟨links,cop⟩ := attachments_spec h hp ha
  obtain ⟨a,ha',na,fee⟩ := mate_spec h hp ha hm
  have eqC : members n p.2.2.flatten = group t.C := by
    rw [flatten_eq,group,show reads n p.2.2 = t.C from hp.component]
  obtain ⟨b,hb,cb⟩ := to_cell ha t.on_left
  obtain ⟨w,hw,cw⟩ := to_cell ha t.on_right
  have left : MarketFor t.U (group t.C) (v₀,p.1.1,p.2.2.flatten) :=
    ⟨rfl,hp.first,eqC,ha.leftC,b,hb⟩
  have right : MarketFor t.V (group t.C) (v₀,p.1.2,p.2.2.flatten) :=
    ⟨rfl,hp.second,eqC,ha.rightC,w,hw⟩
  have mate : MarketFor t.U t.V (v₀,p.1) := ⟨rfl,hp.first,hp.second,disjoint_uv ha,a,ha'⟩
  obtain ⟨b',hb',nb,_,lo⟩ := left.cheapest _ c (original h _)
  obtain ⟨w',hw',nw,_,lo'⟩ := right.cheapest _ c (original h _)
  have side : Side t.U p.1.1 := fun i => by rw [← hp.first];exact mem_members.symm
  refine ⟨⟨links,cop,b',a,w',hb',lo,ha',fee,hw',(lo' w hw).trans cw,
    ⟨na,nb,side,left.menu⟩,⟨nw,nb,side,?_⟩⟩⟩
  intro i j
  change _ ∈ sale (v₀,p.1.1,p.2.2.flatten) ++ sale (v₀,p.1) ∨
    _ ∈ sale (v₀,p.1.1,p.2.2.flatten) ++ sale (v₀,p.1) ↔
    _ ∈ betweenEdges t.U (group t.C) ∪ betweenEdges t.U t.V
  rw [List.mem_append,List.mem_append,mem_union,← left.menu,← mate.menu]
  tauto

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.ready
