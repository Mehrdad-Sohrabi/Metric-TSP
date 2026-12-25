import CloudJointReceipt
import CloudJointSurvey
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Selecting the unique heavy contact

Given the member, the final contact sets and the interval ceiling,
compute the mass of each contact using the LP vector. The largest
mass identifies the mathematical anchor. Each row also retains all
available labels for the eventual repair test. -/
namespace Reservations.Paper.Cable.Pins
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Quotient.Listing
open Flex Market
set_option maxHeartbeats 1100000
set_option maxRecDepth 8900

abbrev Details := Vectors × ℚ × City
abbrev Contact := Details × List City

def part (v : Vectors) (p : PaidRow) (e : Index) : ℚ :=
  if passing v p e then edgeEntry v.1 v.2.2 e.1 e.2 else 0

def mass (v : Vectors) (p : PaidRow) :=
  ((edgePairs v.1).map (part v p)).sum

def score (b : Details) (K : City) : Offer :=
  let p := (b.2.1,b.2.2,K)
  (mask b.1.1 K,mass b.1 p,priceList b.1 p)

def beats (w : Offer × Offer) :=
  decide (w.1.2.1 < w.2.2.1) ||
    (decide (w.1.2.1 = w.2.2.1) && higher (w.1.1,w.2.1))

def menu (q : Contact) := q.2.map (score q.1)
def heavy (q : Contact) : Offer := best beats (menu q) ([],0,[])
def marked (q : Contact) : Rows := (menu q).flatMap fun r => r.2.2.map Prod.snd
def winnerEdge (q : Contact) : Index := low (heavy q).2.2
def cities (q : Contact) : City := unmask (heavy q).1
def firstCity (q : Contact) : ℕ := (cities q).getD 0 0

noncomputable section
open Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {i : Fin L.m} {cs xs : List ℚ} {p : PaidRow}
  {U K : Piece n} {w : Contact}
  (price : edgeVec n cs = c)
  (limit : (p.1:ℝ) = L.topPrice i)
  (hu : Side U p.2.1) (hk : Side K p.2.2)
  (sep : Disjoint U K)

include price limit hu hk sep in
theorem mass_eq : mass (n,cs,xs) p =
    ∑ e ∈ L.contactEdges i U K, vector n xs e := by
  let f := fun e : Label n => if e ∈ L.contactEdges i U K then vector n xs e else 0
  have sub : L.contactEdges i U K ⊆ completeEdges (Fin n) := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ne : u ≠ v := by
        rintro rfl
        rcases mem_betweenEdges_pair.mp (mem_inter.mp he).1 with yes|yes <;>
          exact disjoint_left.mp sep yes.1 yes.2
      simpa [completeEdges] using ne
  have rep : (∑ e ∈ L.contactEdges i U K, vector n xs e) =
      ∑ e ∈ completeEdges (Fin n), f e := by
    unfold f
    rw [←sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub]
  unfold mass
  rw [rep,sum_completeEdges_eq_sum_fin_edgePairs n]
  conv_rhs => rw [←List.toFinset_finRange,List.sum_toFinset _ (List.nodup_finRange _)]
  conv_lhs => rw [←List.map_get_finRange (edgePairs n),List.map_map]
  refine congrArg List.sum (List.map_congr_left fun j _ => ?_)
  let e := (edgePairs n).get j
  have bounds := mem_edgePairs_prod.mp (List.get_mem (edgePairs n) j)
  let u : Fin n := ⟨e.1,bounds.1.trans bounds.2⟩
  let v : Fin n := ⟨e.2,bounds.2⟩
  change part (n,cs,xs) p (u.val,v.val) = f s(u,v)
  rw [part]
  exact if_congr (passing_iff (xs:=xs) price limit hu hk sep u v) rfl rfl

structure Raw (L : d.Schedules hx) (i : Fin L.m) (U : Piece n) (w : Contact) : Prop where
  n_eq : w.1.1.1 = n
  costs : edgeVec n w.1.1.2.1 = c
  lp : edgeVec n w.1.1.2.2 = x
  top : (w.1.2.1:ℝ) = L.topPrice i
  member : Side U w.1.2.2
  classes : Represents Side (L.finalContactsAt i U) w.2

structure Counts (L : d.Schedules hx) (i : Fin L.m) (U : Piece n) (cs : List ℚ)
    (K : Piece n) (r : Offer) : Prop where
  key : r.1 = bits K
  weight : (r.2.1:ℝ) = (L.site i).link U K
  labels : Represents (LabelCost (vector n cs)) (L.contactEdges i U K) r.2.2

variable (raw : Raw L i U w) (endAt : U ∈ (L.step i).ends)
include raw endAt

theorem scored :
    Represents (Counts L i U w.1.1.2.1) (L.finalContactsAt i U) (menu w) := by
  obtain ⟨⟨⟨m,cs,xs⟩,b,F⟩,A⟩ := w
  obtain ⟨size,costs,lp,top,member,classes⟩ := raw
  change m = n at size
  subst m
  have valid (K) (hK : K ∈ L.finalContactsAt i U) (Y) (ok : Side K Y) :
      Counts L i U cs K (score ((n,cs,xs),b,F) Y) := by
    have rest := (L.avail i).C_sub (mem_filter.mp (L.final_sub _ _ hK)).1
    have dis := end_separate endAt rest
    have hm := mass_eq (xs:=xs) (p:=(b,F,Y)) costs top member ok dis.2
    refine ⟨mask_eq ok,?_,prices_correct (p:=(b,F,Y)) costs top member ok dis.2⟩
    change (mass (n,cs,xs) (b,F,Y) : ℝ) = _
    rw [hm,Bands.Region.link,ite_eq_right dis.1,Rat.cast_sum]
    exact sum_congr rfl fun e _ => (vector_cast e).trans (congrFun lp e)
  constructor
  · intro r hr
    obtain ⟨Y,hY,rfl⟩ := List.mem_map.mp hr
    obtain ⟨K,hK,ok⟩ := classes.valid Y hY
    exact ⟨K,hK,valid K hK Y ok⟩
  intro K hK
  obtain ⟨Y,hY,ok⟩ := classes.complete K hK
  exact ⟨_,List.mem_map_of_mem hY,valid K hK Y ok⟩

end
end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.scored
