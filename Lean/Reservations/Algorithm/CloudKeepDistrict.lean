import CloudKeepPartition
import CloudKeepMarketList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Compute the block of any selected edge with deletion reachability -/
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice
set_option maxHeartbeats 2200000
set_option maxRecDepth 8500

abbrev Graph := Rate × Cells
abbrev Test := Graph × Arc

def failsAt (t : Test) (Z : Cell) :=
  let n := t.1.1.1.1
  !(equalCity n t.2.1 Z) && (!(equalCity n t.2.2 Z) &&
    !(listedIn n (access t.1.1 (avoids n Z t.1.2) t.2.1) t.2.2))

def robust (t : Test) := !(sees t.1.2 (failsAt t))

def belongs (g : Graph) (a : Arc) (X : Cell) :=
  robust (g,a.1,X) && robust (g,a.2,X)

def district (g : Graph) (a : Arc) := distinctCells g.1.1.1 (g.2.filter (belongs g a))

def within (n : ℕ) (K : Cells) (r : Row) :=
  listedIn n K r.1.1.1 && listedIn n K r.1.1.2

def branches (n : ℕ) (K : Cells) (rows : List Row) := rows.filter (within n K)

def leads (g : Graph) (rows : List Row) (r : Row) :=
  decide (r = (branches g.1.1.1 (district g r.1.1) rows).headD r)

def delegates (g : Graph) (rows : List Row) := rows.filter (leads g rows)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {F K : Cells} {a : Arc} {X : Cell}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {J : Finset (Piece n)} {e : Label q.final.card}
    {r : Row}

local notation "v₀" => ((n,cs,xs),s)
local notation "g₀" => (v₀,F)

theorem robust_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hu : members n a.1 ∈ q.final) :
    robust (g₀,a) = true ↔ Robust q (members n a.1) (members n a.2) := by
  rw [robust,all_pass]
  simp only [failsAt,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,equalCity_iff]
  have eq (Z : Cell) (uz : members n a.1 ≠ members n Z) :
      listedIn n (access v₀ (avoids n Z F) a.1) a.2 = true ↔
      (remaining R.graph (q.final.erase (members n Z))).Reachable (members n a.1) (members n a.2) := by
    have mem : members n a.1 ∈ reads n (avoids n Z F) := by
      rw [avoided,hf]
      exact mem_erase.mpr ⟨uz,hu⟩
    rw [listedIn_iff,← reads_iff,h.access_iff mem,avoided,hf]
  constructor
  · intro pass z hz uz xz
    obtain ⟨Z,hZ,rfl⟩ := reads_iff.mp (hf.symm ▸ hz)
    exact (eq Z uz).mp (by_contra fun bad => pass Z hZ ⟨uz,xz,bad⟩)
  rintro ok Z hZ ⟨uz,xz,bad⟩
  exact bad ((eq Z uz).mpr (ok _ (hf ▸ reads_iff.mpr ⟨_,hZ,rfl⟩) uz xz))

theorem district_spec (h : Context R cs xs s) (hf : reads n F = q.final)
    (hj : J ∈ q.blocks.blocks) (hu : members n a.1 ∈ J) (hv : members n a.2 ∈ J)
    (hne : members n a.2 ≠ members n a.1) :
    ((district g₀ a).map (members n)).Nodup ∧ reads n (district g₀ a) = J := by
  have nd := distinct_spec n (F.filter (belongs g₀ a)) [] (by simp)
  have hb := q.blocks.sub _ hj
  have ok (X : Cell) : belongs g₀ a X = true ↔ members n X ∈ J := by
    rw [belongs,Bool.and_eq_true,robust_iff (a:=(a.1,X)) h hf (hb hu),robust_iff (a:=(a.2,X)) h hf (hb hv),
      block_iff hj hu hv hne]
  refine ⟨nd.1,?_⟩
  ext V
  simp only [reads,district,distinctCells,List.mem_toFinset,nd.2,List.map_nil,List.not_mem_nil,
    or_false,List.mem_map,List.mem_filter,ok]
  constructor
  · rintro ⟨U,⟨_,hit⟩,rfl⟩
    exact hit
  intro hit
  obtain ⟨U,hU,rfl⟩ := reads_iff.mp (hf.symm ▸ hb hit)
  exact ⟨U,⟨hU,hit⟩,rfl⟩

theorem within_iff (hr : RowFor P e r) (he : e ∈ P.tree) (hk : reads n K = J) :
    within n K r = true ↔ e ∈ q.blockEdges J := by
  obtain ⟨i,j,rfl,hu,hv⟩ := hr.ends
  rw [within,Bool.and_eq_true,listedIn_iff,listedIn_iff,← reads_iff,← reads_iff,hk,
    hu,hv,q.block_mem,and_iff_right (P.search.sub he)]

theorem location_spec (h : Context R cs xs s) (hf : reads n F = q.final)
    (hr : RowFor P e r) (hj : J ∈ q.blocks.blocks) (he : e ∈ q.blockEdges J) :
    ((district g₀ r.1.1).map (members n)).Nodup ∧ reads n (district g₀ r.1.1) = J := by
  obtain ⟨i,j,rfl,hu,hv⟩ := hr.ends
  obtain ⟨he,hi,hj'⟩ := q.block_mem.mp he
  exact district_spec h hf hj (hu.symm ▸ hi) (hv.symm ▸ hj') (by
    rw [hu,hv]
    exact (q.mem_F.mp he).ne.symm)

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.location_spec
