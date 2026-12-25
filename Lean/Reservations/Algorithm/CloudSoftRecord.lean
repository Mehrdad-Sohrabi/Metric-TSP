import CloudKeepOrient
import CloudSoftList
import CloudJointParity
import Reservations.PathSoftMenu
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Translating printed directions to the permitted backup menus -/
namespace Reservations.Paper.Ribbon
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Paths.Graphic Bands Residual Region.Schedule SmallCut Flex Flex.Measure
open Paper.Basis Paper.Basis.ScanPrice
set_option maxHeartbeats 2350000
set_option maxRecDepth 10500

abbrev Item := Cell × Cell × Cell

def difference (x y : Cell) (i : ℕ) := !(x.contains i == y.contains i)
def tie (n : ℕ) (x y : Cell) :=
  sees (List.range n) fun i =>
    y.contains i && (!(x.contains i) && !(sees (List.range i) (difference x y)))

def target (v : Rate) (a : Item) (w : Cell) :=
  Measure.adjacent v (a.1,w) && !(equalCity v.1.1 w a.2.1)

def insidePath (v : Rate) (t : Trail) (a : Item) (w : Cell) :=
  !(sees t.2 fun x => target v a x && path t a.1 w x)

def owner (v : Rate) (t : Trail) (a u : Item) :=
  target v a u.1 && (insidePath v t a u.1 &&
    (!(insidePath v t u a.1) || tie v.1.1 a.1 u.1))

def omitted (v : Rate) (t : Trail) (L : List Item) (a : Item) :=
  (L.filter (owner v t a)).map Prod.fst

def useLabels (v : Rate) (K F : Cells) (a : Item) (off : Cells) :=
  K.filter fun w => target v a w && (!(listedIn v.1.1 F w) && !(listedIn v.1.1 off w))

def selectedLabels (v : Rate) (t : Trail) (F : Cells) (L : List Item) (a : Item) :=
  useLabels v t.2 F a (omitted v t L a)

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

structure Printed (b : q.HardChoice H J) (rows : List Item) : Prop where
  clean : (rows.map (fun a => members n a.1)).Nodup
  selected : reads n (rows.map Prod.fst) = b.selected
  before : ∀ a ∈ rows, members n a.2.1 = b.before (members n a.1)
  after : ∀ a ∈ rows, members n a.2.2 = b.after (members n a.1)

theorem Printed.mem (pr : Printed b L) (ha : a ∈ L) : M a.1 ∈ b.selected :=
  pr.selected ▸ inside (List.mem_map_of_mem ha)

theorem Printed.entry (pr : Printed b L) {V : Piece n} (hv : V ∈ b.selected) :
    ∃ a ∈ L, M a.1 = V := by
  obtain ⟨x,hx,rfl⟩ := reads_iff.mp (pr.selected.symm ▸ hv)
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
  exact ⟨a,ha,rfl⟩

theorem tie_iff (n : ℕ) (x y : Cell) :
    tie n x y = true ↔ Soft.TieBreaker.before (members n x) (members n y) := by
  change _ ↔ Soft.cityBefore _ _
  have diff (i : ℕ) : difference x y i = true ↔ ¬(i ∈ x ↔ i ∈ y) := by
    rw [difference,Bool.not_eq_true',← Bool.not_eq_true,beq_iff_eq,Bool.eq_iff_iff,List.contains_iff_mem,List.contains_iff_mem]
  simp only [tie,sees_iff,List.mem_range,Bool.and_eq_true,List.contains_iff_mem,
    Bool.not_eq_true',← Bool.not_eq_true,diff]
  constructor
  · rintro ⟨i,hi,iy,ix,ok⟩
    exact ⟨⟨i,hi⟩,mem_members.mpr iy,mt mem_members.mp ix,
      fun j lt => by rw [mem_members,mem_members]; exact by_contra fun bad => ok ⟨j.val,lt,bad⟩⟩
  rintro ⟨i,iy,ix,ok⟩
  refine ⟨i.val,i.isLt,mem_members.mp iy,mt mem_members.mpr ix,?_⟩
  rintro ⟨j,lt,bad⟩
  apply bad
  exact (mem_members (i:=⟨j,lt.trans i.isLt⟩)).symm.trans
    ((ok _ lt).trans mem_members)

theorem target_iff (h : Context R cs xs s) (hw : M W ∈ J)
    {f : Piece n → Piece n} (he : M a.2.1 = f (M a.1)) :
    target v₀ a W = true ↔ Soft.Target R.graph J f (M a.1) (M W) := by
  simp only [target,Bool.and_eq_true,h.adjacent_iff,Bool.not_eq_true',← Bool.not_eq_true,
    equalCity_iff,he,Soft.Target,hw,true_and,ne_eq]

theorem insidePath_iff (h : Context R cs xs s) (m : Lines n E K (q.indexed H) J)
    (ha : M a.1 ∈ J) (hw : M W ∈ J)
    {f : Piece n → Piece n} (he : M a.2.1 = f (M a.1)) :
    insidePath v₀ t₀ a W = true ↔
      Soft.Inward (q.indexed H) (Soft.Target R.graph J f) (M a.1) (M W) := by
  rw [insidePath,all_pass]
  simp only [Bool.and_eq_true]
  constructor
  · intro ok V ht D conn sa sw
    obtain ⟨v,hv,rfl⟩ := reads_iff.mp (m.read.symm ▸ ht.1)
    exact by_contra fun off => ok v hv ⟨(target_iff h ht.1 he).mpr ht,
      (path_iff m.presents m.read m.connected m.forest ha hw ht.2.1.ne).mpr (Soft.avoid conn sa sw off)⟩
  rintro ok v hv ⟨test,yes⟩
  have ht := (target_iff h (m.included hv) he).mp test
  have reach := (path_iff m.presents m.read m.connected m.forest ha hw ht.2.1.ne).mp yes
  obtain ⟨D,sub,sa,sw,conn⟩ := reachable_set
    (mem_erase.mpr ⟨ht.2.1.ne,mem_univ _⟩)
    (mem_erase.mpr ⟨Soft.avoid_other ht.2.1.ne reach,mem_univ _⟩) reach
  exact (mem_erase.mp (sub (ok _ ht D conn sa sw))).1 rfl


theorem Printed.owner_iff (pr : Printed b L) (h : Context R cs xs s)
    (m : Lines n E K (q.indexed H) J) (ha : a ∈ L) (hu : u ∈ L) :
    owner v₀ t₀ a u = true ↔ b.Own (M a.1) (M u.1) := by
  have ha' := b.member (pr.mem ha)
  have hu' := b.member (pr.mem hu)
  rw [owner,Bool.and_eq_true,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ← Bool.not_eq_true,target_iff h hu' (pr.before _ ha),insidePath_iff h m ha' hu' (pr.before _ ha),
    insidePath_iff h m hu' ha' (pr.before _ hu),tie_iff,HardChoice.Own,Soft.Own,
    and_iff_right (pr.mem hu)]

theorem Printed.omitted_eq (pr : Printed b L) (h : Context R cs xs s)
    (m : Lines n E K (q.indexed H) J) (ha : a ∈ L) :
    reads n (omitted v₀ t₀ L a) = b.forbidden (M a.1) := by
  ext V
  rw [reads_iff,HardChoice.forbidden,mem_filter]
  constructor
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    obtain ⟨hu,own⟩ := List.mem_filter.mp hu
    have owns := (pr.owner_iff h m ha hu).mp own
    exact ⟨mem_filter.mpr ⟨q.ordinary_final (b.ordinary _ (pr.mem hu)),owns.2.1.2.1⟩,owns⟩
  rintro ⟨_,owns⟩
  obtain ⟨u,hu,rfl⟩ := pr.entry owns.1
  exact ⟨u.1,List.mem_map_of_mem (List.mem_filter.mpr ⟨hu,(pr.owner_iff h m ha hu).mpr owns⟩),rfl⟩

theorem Printed.selectedLabels_eq (pr : Printed b L) (h : Context R cs xs s)
    (m : Lines n E K (q.indexed H) J) (tree : q.OnTree H J l)
    (ha : a ∈ L) (F : Cells) :
    reads n (selectedLabels v₀ t₀ F L a) = b.allowed (reads n F) (M a.1) := by
  ext V
  rw [reads_iff,HardChoice.allowed,mem_filter]
  simp only [selectedLabels,useLabels,List.mem_filter,Bool.and_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,listedIn_iff,← reads_iff,pr.omitted_eq h m ha]
  constructor
  · rintro ⟨w,⟨hw,tar,out,none⟩,rfl⟩
    have good := (target_iff h (m.included hw) (pr.before _ ha)).mp tar
    have hv : M w ∈ q.neighbors (M a.1) :=
      mem_filter.mpr ⟨q.blocks.sub _ tree.member good.1,good.2.1⟩
    exact ⟨hv,⟨good,fun own => none (mem_filter.mpr ⟨hv,own⟩)⟩,out⟩
  rintro ⟨_,⟨good,free⟩,out⟩
  obtain ⟨w,hw,rfl⟩ := reads_iff.mp (m.read.symm ▸ good.1)
  exact ⟨w,⟨hw,(target_iff h (m.included hw) (pr.before _ ha)).mpr good,out,
    fun hit => free (mem_filter.mp hit).2⟩,rfl⟩

end
end Reservations.Paper.Ribbon

#print axioms Reservations.Paper.Ribbon.Printed.selectedLabels_eq
