import CloudJointMateCart
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Computing all ordinary and supplemental labels of the selected cart -/
namespace Reservations.Paper.Cable.Mate
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Flex
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {h : ℝ} {i : Fin L.m} {J : Finset ℤ} {A : ∀ j, Board L j} {hh : h ∈ Set.Ioc 0 0.07204}
  {a : OldRows.Program} {s : OldRows.Sample} {Y : Forest}

theorem survey {D : Market.District} (scene : Market.Context L i D)
    (read : Records (Quotient.prior J A hh i) D.2.2) :
    Market.Instance L i (Quotient.classes J A hh i) (Market.district D) := by
  obtain ⟨⟨⟨m,cs,xs⟩,p⟩,r,g⟩ := D
  obtain ⟨size,price,mass,limit,left,right,rest⟩ := scene
  change m = n+1 at size
  subst m
  have all := Market.raw_eq (p:=p) (xs:=xs) (cs:=cs) (r:=r) (g:=g)
    price limit left right rest read prior_valid
  obtain ⟨l,perm,set⟩ := Market.read_distinct _ _ all
  exact ⟨rfl,price,mass,limit,left,right,l,Market.citySet,perm,fun K _ => Market.citySet_ok K,set⟩

theorem buy_spec (ok : OldRows.Good W a) (list : Listed J A hh Y)
    (hs : OldRows.At W (OldRows.code L) i s) :
    Market.MatchesSlot W ((cart J A hh W).take i) ((cart J A hh W).more i) (buy a Y s) := by
  have scene : Market.Context L i (district a Y s) :=
    ⟨ok.count,ok.cost,ok.mass,hs.price,hs.left,hs.right,hs.rest⟩
  exact (Market.surveyed W _ _ (survey scene (prior_spec ok list hs))).2

abbrev Order := OldRows.Sample × Market.Sale

structure Purchase (W : Realized L T) (C : Quotient.Cart J A hh W)
    (i : Fin L.m) (r : Order) : Prop where
  site : OldRows.At W (OldRows.code L) i r.1
  slot : Market.MatchesSlot W (C.take i) (C.more i) r.2

theorem all_spec (ok : OldRows.Good W a) (list : Listed J A hh Y) :
    ∃ f : Fin L.m → Order, all a Y = (List.finRange L.m).map f ∧
      ∀ i, Purchase W (cart J A hh W) i (f i) := by
  obtain ⟨g,eq,good⟩ := ok.table.listing.listing
  refine ⟨fun i => (g i,buy a Y (g i)),?_,fun i => ⟨good i,buy_spec ok list (good i)⟩⟩
  rw [all,eq,List.map_map]
  rfl

end
end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.buy_spec
#print axioms Reservations.Paper.Cable.Mate.all_spec
