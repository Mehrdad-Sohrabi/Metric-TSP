import CloudSoftRecord
import CloudSoftWinner
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Exact correspondence between directions and feasible interval states -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {H : Labels q.final.card}
    {l : Label q.final.card → Label n} {b : q.HardChoice H J}
    {cs xs : List ℚ} {s : ℚ} {K F : Cells} {E : List Arc}
    {a u : Item} {W : Cell} {L : List Item}
local notation "v₀" => ((n,cs,xs),s)
local notation "t₀" => ((n,E),K)
local notation "M" => members n

structure Live (q : Region.Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (valid : Piece n → Prop) (V p t : Piece n) : Prop where
  interior : Interior R.graph (q.indexed H) J V p t
  tested : Residual.Testable R.graph (q.indexed H) J V p t
  ordinary : V ∈ q.ordinary
  exactCredit : q.prize H J V = q.testCredit V p
  ok : valid V

structure Roster (q : Region.Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) (valid : Piece n → Prop) (m : Polygon.Menu Item) : Prop where
  proper : m.Proper
  sound : ∀ a ∈ m.items, Live q H J valid (members n a.1) (members n a.2.1) (members n a.2.2)
  complete : ∀ V p t, Live q H J valid V p t →
    ∃ a ∈ m.items, members n a.1 = V ∧ members n a.2.1 = p ∧ members n a.2.2 = t
  slots : ∀ a ∈ m.items, ∀ u ∈ m.items, m.slot a = m.slot u ↔ members n a.1 = members n u.1
  edge : ∀ a ∈ m.items, ∀ u ∈ m.items, m.hard a u = true ↔ (q.indexed H).Adj (members n a.1) (members n u.1)

variable {valid : Piece n → Prop} {m : Polygon.Menu Item}

theorem Roster.decode (p : Roster q H J valid m) (tree : q.OnTree H J l)
    (feasible : m.Feasible L.toFinset) (nd : L.Nodup) :
    ∃ b : q.HardChoice H J, Printed b L ∧ ∀ V ∈ b.selected, valid V := by
  have sub (a : Item) (ha : a ∈ L) := feasible.items a (List.mem_toFinset.mpr ha)
  have uniq (a) (ha : a ∈ L) (u) (hu : u ∈ L) (same : M a.1 = M u.1) : a = u :=
    feasible.unique _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hu)
      ((p.slots _ (sub a ha) _ (sub u hu)).mpr same)
  let W := reads n (L.map Prod.fst)
  have hit (V) (hv : V ∈ W) : ∃ a ∈ L, M a.1 = V := by
    obtain ⟨w,hw,rfl⟩ := reads_iff.mp hv
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hw
    exact ⟨a,ha,rfl⟩
  choose! f hf using hit
  let pre := fun V => M (f V).2.1
  let post := fun V => M (f V).2.2
  have good (V) (hv : V ∈ W) : Live q H J valid V (pre V) (post V) := by
    have item := p.sound _ (sub _ (hf V hv).1)
    rw [(hf V hv).2] at item
    exact item
  have free : Sparse (q.indexed H) W := by
    intro V hv U hu edge
    obtain ⟨a,ha,rfl⟩ := (show ∃ a ∈ L, M a.1 = V from ⟨f V,hf V hv⟩)
    obtain ⟨u,hh,rfl⟩ := (show ∃ u ∈ L, M u.1 = U from ⟨f U,hf U hu⟩)
    exact feasible.free _ (List.mem_toFinset.mpr ha) _ (List.mem_toFinset.mpr hh)
      ((p.edge _ (sub a ha) _ (sub u hh)).mpr edge)
  let choice : q.HardChoice H J :=
    ⟨W,pre,post,⟨fun V hv => (good V hv).interior,fun V hv => (good V hv).tested⟩,free,
      fun V hv => (good V hv).ordinary,fun V hv => (good V hv).interior.matched tree.connect,
      fun V hv => (good V hv).exactCredit⟩
  have name (a : Item) (ha : a ∈ L) : a = f (M a.1) := by
    have hw : M a.1 ∈ W := inside (List.mem_map_of_mem ha)
    exact uniq _ ha _ (hf _ hw).1 (hf _ hw).2.symm
  exact ⟨choice,⟨List.Nodup.map_on uniq nd,rfl,
    fun a ha => congrArg (fun u : Item => M u.2.1) (name a ha),
    fun a ha => congrArg (fun u : Item => M u.2.2) (name a ha)⟩,fun V hv => (good V hv).ok⟩

theorem Roster.encode (p : Roster q H J valid m) (b : q.HardChoice H J)
    (ok : ∀ V ∈ b.selected, valid V) :
    ∃ L, Printed b L ∧ m.Feasible L.toFinset := by
  have hit (V) (hv : V ∈ b.selected) :=
    p.complete V (b.before V) (b.after V) ⟨b.system.interior _ hv,b.system.direction _ hv,
      b.ordinary _ hv,b.exactCredit _ hv,ok V hv⟩
  choose! f hf using hit
  let L := b.selected.toList.map f
  have data (a : Item) (ha : a ∈ L) :
      a ∈ m.items ∧ M a.1 ∈ b.selected ∧ a = f (M a.1) ∧
        M a.2.1 = b.before (M a.1) ∧ M a.2.2 = b.after (M a.1) := by
    obtain ⟨V,hv,rfl⟩ := List.mem_map.mp ha
    have h := hf V (mem_toList.mp hv)
    rw [h.2.1]
    exact ⟨h.1,mem_toList.mp hv,rfl,h.2.2⟩
  have names : L.map (fun a => M a.1) = b.selected.toList := by
    rw [show L = _ from rfl,List.map_map]
    exact List.map_congr_left (g:=id) (fun V hv => (hf V (mem_toList.mp hv)).2.1) |>.trans
      (List.map_id _)
  have selected : reads n (L.map Prod.fst) = b.selected := by
    rw [reads,List.map_map]
    change (L.map (fun a => M a.1)).toFinset = _
    rw [names,toList_toFinset]
  refine ⟨L,⟨names.symm ▸ b.selected.nodup_toList,selected,
    fun a ha => (data a ha).2.2.2.1,fun a ha => (data a ha).2.2.2.2⟩,
    fun a ha => (data _ (List.mem_toFinset.mp ha)).1,?_,?_⟩
  · intro a ha u hu eq
    have aa := data a (List.mem_toFinset.mp ha)
    have uu := data u (List.mem_toFinset.mp hu)
    exact aa.2.2.1.trans ((congrArg f ((p.slots _ aa.1 _ uu.1).mp eq)).trans uu.2.2.1.symm)
  intro a ha u hu edge
  have aa := data a (List.mem_toFinset.mp ha)
  have uu := data u (List.mem_toFinset.mp hu)
  exact b.free _ aa.2.1 _ uu.2.1 ((p.edge _ aa.1 _ uu.1).mp edge)

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.Roster.encode
#print axioms Reservations.Paper.Ribbon.Roster.decode
