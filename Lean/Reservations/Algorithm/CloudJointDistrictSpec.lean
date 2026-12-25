import CloudJointDistrict
import Reservations.CloudKruskalPurchase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Reading the actual quotient of a prefix graph -/
noncomputable section
namespace Reservations.Paper.Cable.Market
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Bands.Schedules Bands.Schedules.Realized
open Assembly.Discount.Cutoff Assembly.Discount.Cutoff.Quotient
open SmallCut (members mem_members)
set_option maxHeartbeats 700000
set_option maxRecDepth 8000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
   {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
   {A : Finset (Fin L.m)} {ext : Fin L.m → Label n}
   {F : Labels n} {r : City} {g : Rows} {cs xs : List ℚ} {p : Flex.PaidRow}

theorem raw_eq (price : edgeVec n cs = c)
    (limit : (p.1:ℝ) = L.topPrice i) (left : Side (L.U i) p.2.1)
    (right : Side (L.V i) p.2.2) (rest : Side (L.rest i) r)
    (graph : Records F g) (wf : F ⊆ TSPGap.edgeFinset n) (K : Piece n) :
    K ∈ (rawClasses (((n,cs,xs),p),r,g)).map (members n) ↔ K ∈ parts L i F := by
  let R := fun u : Fin n => cluster (((n,cs,xs),p),r,g) u.val
  have eq (u : Fin n) : members n (R u) = classAt L i F u := cluster_eq rest graph wf u
  have sub (u : Fin n) : members n (R u) ⊆ L.rest i := by
    rw [eq u]
    exact inter_subset_left
  constructor
  · intro h
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp h
    obtain ⟨hY,ok⟩ := List.mem_filter.mp hY
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hY
    let u : Fin n := ⟨j,List.mem_range.mp hj⟩
    exact mem_filter.mpr ⟨mem_image.mpr ⟨u,mem_univ _,(eq u).symm⟩,
      (contact_iff (xs:=xs) price limit left right (sub u)).mp ok⟩
  intro h
  obtain ⟨key,hit⟩ := mem_filter.mp h
  obtain ⟨u,_,rfl⟩ := mem_image.mp key
  rw [←eq u] at hit
  exact List.mem_map.mpr ⟨R u,List.mem_filter.mpr
    ⟨List.mem_map.mpr ⟨u.val,List.mem_range.mpr u.isLt,rfl⟩,
      (contact_iff (xs:=xs) price limit left right (sub u)).mpr hit⟩,eq u⟩

structure Context (L : d.Schedules hx) (i : Fin L.m) (D : District) : Prop where
  size : D.1.1.1 = n
  costs : edgeVec n D.1.1.2.1 = c
  masses : edgeVec n D.1.1.2.2 = x
  top : (D.1.2.1:ℝ) = L.topPrice i
  left : Side (L.U i) D.1.2.2.1
  right : Side (L.V i) D.1.2.2.2
  rest : Side (L.rest i) D.2.1

theorem grouped_ok (valid : L.CablesValid A ext) :
    groupedPrefix L A ext i ⊆ TSPGap.edgeFinset n := by
  have sub : L.CablesValid (A.filter (fun j => i < j)) ext :=
    fun j hj => valid j (mem_filter.mp hj).1
  exact union_subset (filter_subset _ _) (sub.subset _)

theorem district_spec {D : District} (scene : Context L i D) (valid : L.CablesValid A ext)
    (read : Records (groupedPrefix L A ext i) D.2.2) :
    Instance L i (quotient L A ext i) (district D) := by
  obtain ⟨⟨⟨m,cs,xs⟩,p⟩,r,g⟩ := D
  obtain ⟨size,price,mass,limit,left,right,rest⟩ := scene
  change m = n at size
  subst m
  have all := raw_eq (p:=p) (xs:=xs) (cs:=cs) (r:=r) (g:=g) price limit left right
    rest read (grouped_ok valid)
  obtain ⟨l,perm,set⟩ := read_distinct _ _ all
  exact ⟨rfl,price,mass,limit,left,right,l,citySet,perm,fun K _ => citySet_ok K,set⟩

end Reservations.Paper.Cable.Market
#print axioms Reservations.Paper.Cable.Market.district_spec
