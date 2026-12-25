import CloudBlockFork
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All six coordinates range over the actual block. Connectivity
is tested after deleting the center, in the selected tree. -/
noncomputable section
namespace Reservations.Paper.Basis.Pendant
open Finset TSPGap Classical Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 3200000
set_option maxRecDepth 9400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {K F : Cells}
    {cs xs : List ℚ} {s : ℚ} {L : List Location} {E : List Arc}
    {T : Labels q.final.card} {U V X : Cell} {a : Shape}

local notation "h₀" => ((((n,cs,xs),s),F),L)
local notation "M" => members n

theorem branch_iff (hk : reads n K = J) (he : Ribbon.Presents n E (q.indexed T))
    (hv : M V ∈ J) (ne : M V ≠ M U) (X : Cell) :
    branch n E K U V X = true ↔ (remaining (q.indexed T) (J.erase (M U))).Reachable (M V) (M X) := by
  have h : M V ∈ reads n (avoids n U K) := by
    rw [avoided,hk]
    exact mem_erase.mpr ⟨ne,hv⟩
  rw [branch,listedIn_iff,← reads_iff,Ribbon.access_iff he h,avoided,hk]

theorem three_iff (h : Context R cs xs s) (hf : reads n F = q.final) (a : Shape) :
    three h₀ a = true ↔ q.neighbors (M a.1.1) = {M a.2.2.1,M a.2.2.2,M a.1.2} := by
  have eq : reads n (F.filter (fun b => adjacent ((n,cs,xs),s) (a.1.1,b))) =
      q.neighbors (M a.1.1) := by
    ext U
    rw [reads_iff,Region.Schedule.neighbors,mem_filter,←hf]
    constructor
    · rintro ⟨b,hb,rfl⟩
      obtain ⟨hb,hadj⟩ := List.mem_filter.mp hb
      exact ⟨reads_iff.mpr ⟨_,hb,rfl⟩,(h.adjacent_iff _).mp hadj⟩
    rintro ⟨mem,hadj⟩
    obtain ⟨b,hb,rfl⟩ := reads_iff.mp mem
    exact ⟨b,List.mem_filter.mpr ⟨hb,(h.adjacent_iff _).mpr hadj⟩,rfl⟩
  unfold three
  simp only [same_iff,eq]
  simp [reads]

theorem test_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hl : StepsFor q L) (hk : reads n K = J) (he : Ribbon.Presents n E (q.indexed T))
    (ha : a ∈ grid K) :
    test h₀ K E a = true ↔ q.Fork T J (M a.1.1) (M a.1.2) (M a.2.1.1)
      (M a.2.1.2) (M a.2.2.1) (M a.2.2.2) := by
  have mem (X : Cell) (hx : X ∈ K) : M X ∈ J := hk ▸ reads_iff.mpr ⟨X,hx,rfl⟩
  obtain ⟨⟨hu,hw⟩,⟨hv,hy⟩,_,_⟩ := (grid_mem a).mp ha
  simp only [test,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff,
    ordinary_test h hf hl,three_iff h hf]
  constructor
  · rintro ⟨ord,vu,yu,vw,yw,first,second,tip,apart,xw,zw,cells,b₁,b₂⟩
    exact ⟨mem_inter.mpr ⟨mem _ hu,ord⟩,mem _ hw,mem _ hv,mem _ hy,vu,yu,vw,yw,
      (he _ _).mp first,(he _ _).mp second,(he _ _).mp tip,apart,xw,zw,cells,(branch_iff hk he (mem _ hv) vu _).mp b₁,
      (branch_iff hk he (mem _ hy) yu _).mp b₂⟩
  intro f
  exact ⟨(mem_inter.mp f.center).2,f.vu,f.yu,f.vw,f.yw,(he _ _).mpr f.first,(he _ _).mpr f.second,(he _ _).mpr f.tip,f.apart,
    f.xw,f.zw,f.neighbors,(branch_iff hk he f.left f.vu _).mpr f.near,
    (branch_iff hk he f.right f.yu _).mpr f.far⟩

theorem all_forks (h : Context R cs xs s) (hf : reads n F = q.final)
    (hl : StepsFor q L) (hk : reads n K = J)
    {rows : List Row} (ht : Sections.Plan P J rows) :
    Forks P J (enumerated h₀ K rows) := by
  constructor
  · intro a ha
    obtain ⟨mem,ok⟩ := List.mem_filter.mp ha
    exact (test_iff h hf hl hk ht.presents mem).mp ok
  intro U W V Y X Z f
  have cell (b : Piece n) (hb : b ∈ J) : ∃ u ∈ K, M u = b := reads_iff.mp (hk.symm ▸ hb)
  have edge : q.portion P.tree J ⊆ q.blockEdges J := inter_subset_right
  obtain ⟨u,hu,rfl⟩ := cell U (mem_inter.mp f.center).1
  obtain ⟨w,hw,rfl⟩ := cell W f.leaf
  obtain ⟨v,hv,rfl⟩ := cell V f.left
  obtain ⟨y,hy,rfl⟩ := cell Y f.right
  obtain ⟨x,hx,rfl⟩ := cell X (q.indexed_local edge f.first).2
  obtain ⟨z,hz,rfl⟩ := cell Z (q.indexed_local edge f.second).2
  let a : Shape := ((u,w),(v,y),(x,z))
  have mem : a ∈ grid K := (grid_mem _).mpr ⟨⟨hu,hw⟩,⟨hv,hy⟩,hx,hz⟩
  exact ⟨a,List.mem_filter.mpr ⟨mem,(test_iff h hf hl hk ht.presents mem).mpr f⟩,
    rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem enumerated_spec {p : History} {ledger : Ledger} {σ : Equiv.Perm (Fin q.final.card)}
    (hi : Info S p ledger σ) (size : p.1.1.1.1 = n) (hk : reads n K = J)
    {rows : List Row} (ht : Sections.Plan P J rows) :
    Forks P J (enumerated p K rows) := by
  rcases p with ⟨⟨⟨⟨m,cs,xs⟩,s⟩,F⟩,L⟩
  change m = n at size
  subst m
  exact all_forks hi.status hi.final hi.locations hk ht

end Reservations.Paper.Basis.Pendant
#print axioms Reservations.Paper.Basis.Pendant.enumerated_spec
