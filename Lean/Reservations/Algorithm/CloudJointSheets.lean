import CloudFlexStaticSample
import CloudJointTreeCut
import CloudJointFacesProof
import CloudWallProgramTime
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Recovering each row's final contacts from the scheduled sheet

The two requirements are independent. A surviving cell must meet the
principal component, and an admissible edge to the member must exist.
The first test localizes the cell because the live children are disjoint.
The second uses the given rational costs and the next band ceiling. -/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Flex SmallCut
set_option maxHeartbeats 1450000
set_option maxRecDepth 10800

def near (v : Vectors) (upper : ℚ) (u c k : Cell) :=
  Proposals.overlaps v.1 c k && !(Market.priceList v (upper,u,k)).isEmpty

def survey (v : Vectors) (a : Sheet) (u : Cell) : Pins.Contact :=
  let top := a.1.1.2.1
  ((v,top,u),a.2.filter (near v top u a.1.2.1.2.2))

def port (v : Vectors) (a : Sheet) (j : ℕ) : Pins.Port :=
  ((j,a.1.1.1),false,a.1.2.2,a.1.2.1.2.2,
    survey v a a.1.2.1.1.1,survey v a a.1.2.1.1.2)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {s : KitData} {a : Sheet} {U K : Piece (n+1)} {u : Cell}

def SheetAt (W : Realized L T) (code : ℤ ↪ ℕ) (i : Fin L.m) (a : Sheet) :=
  At W code i a.1 ∧ (a.2.map (members (n+1))).toFinset = (L.localPlan (L.site i)).final

theorem cell_inside (fin : K ∈ (L.localPlan (L.site i)).final) :
    (L.C i ∩ K).Nonempty ↔ K ∈ (L.step i).C := by
  have live := (L.step i).rest_sub ((L.localPlan _).after _ (L.in_plan i) fin)
  constructor
  · rintro ⟨v,hv⟩
    obtain ⟨hc,hk⟩ := mem_inter.mp hv
    obtain ⟨X,hX,hx⟩ := mem_biUnion.mp hc
    have eq : X = K := by
      by_contra ne
      exact disjoint_left.mp (L.live_disjoint (L.C_live hX) live ne) hx hk
    exact eq ▸ hX
  intro h
  obtain ⟨v,hv⟩ := (L.live_cell live).1.nonempty
  exact ⟨v,mem_inter.mpr ⟨mem_biUnion.mpr ⟨K,h,hv⟩,hv⟩⟩

variable (ok : TreeAt W code S s) (sheet : SheetAt W code i a)
    (member : U ∈ (L.step i).ends) (hu : Side U u)
include ok sheet member hu

theorem near_iff {k : Cell} (hk : Side K k)
    (fin : K ∈ (L.localPlan (L.site i)).final) :
    near s.1 a.1.1.2.1 u a.1.2.1.2.2 k = true ↔ K ∈ L.finalContactsAt i U := by
  have sep := end_separate member ((L.localPlan _).after _ (L.in_plan i) fin)
  have ps : Market.Represents (Market.LabelCost (Market.vector (n+1) s.1.2.1))
      (L.contactEdges i U K) (Market.priceList s.1 (a.1.1.2.1,u,k)) := by
    change Market.Represents _ _ (Market.priceList (s.1.1,s.1.2.1,s.1.2.2) _)
    rw [ok.count]
    exact Market.prices_correct (p:=(a.1.1.2.1,u,k)) ok.cost sheet.1.price hu hk sep.2
  have main : members (n+1) a.1.2.1.2.2 = L.C i := by
    ext v;rw [mem_members,sheet.1.centre]
  have cell : members (n+1) k = K := by ext v;rw [mem_members,hk]
  simp only [near,Bool.and_eq_true,Proposals.overlaps_iff,ok.count,main,cell,cell_inside fin,
    Bool.not_eq_true',←Bool.not_eq_true,List.isEmpty_iff]
  constructor
  · rintro ⟨hit,yes⟩
    obtain ⟨q,hq⟩ := List.exists_mem_of_ne_nil _ yes
    obtain ⟨e,he,_⟩ := ps.valid _ hq
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hit,sep.1,e,he⟩,fin⟩
  intro h
  obtain ⟨e,he⟩ := L.contact_nonempty (L.final_sub i _ h)
  obtain ⟨q,hq,_⟩ := ps.complete _ he
  exact ⟨(mem_filter.mp (L.final_sub i _ h)).1,fun eq => by simp [eq] at hq⟩

theorem survey_spec : Pins.Raw L i U (survey s.1 a u) := by
  refine ⟨ok.count,ok.cost,ok.mass,sheet.1.price,hu,?_,?_⟩
  · intro k hk
    obtain ⟨h,nearby⟩ := List.mem_filter.mp hk
    have final : members (n+1) k ∈ (L.localPlan (L.site i)).final := by
      rw [←sheet.2]
      exact List.mem_toFinset.mpr (List.mem_map_of_mem h)
    exact ⟨_,(near_iff ok sheet member hu (side_of_members rfl) final).mp nearby,
      side_of_members rfl⟩
  intro K hK
  have final := (mem_filter.mp hK).2
  rw [←sheet.2,List.mem_toFinset,List.mem_map] at final
  obtain ⟨k,hk,eq⟩ := final
  have h := side_of_members eq
  have test := (near_iff ok sheet member hu h (mem_filter.mp hK).2).mpr hK
  exact ⟨k,List.mem_filter.mpr ⟨hk,test⟩,h⟩

omit sheet member hu
theorem port_spec {B : Batch W} {j : Fin B.sites.card} (row : SheetAt W code (B.pick j) a) :
    Pins.Spec B code ∅ j (port s.1 a j.val) := by
  exact ⟨rfl,row.1.rank,row.1.level,by simp [port],row.1.link,row.1.mate,row.1.alt,
    row.1.centre,survey_spec ok row (mem_insert_self ..) row.1.left,
    survey_spec ok row (mem_insert_of_mem (mem_singleton_self _)) row.1.right⟩

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.port_spec
