import CloudKeepReserve
import CloudJointParity
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Earliest-city pivots for the blocked tests

Parity uses the actual incoming multiset. Among all the blocked tests
in one final component we take the one with the least original city.
-/
namespace Reservations.Paper.Basis.Sections
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Exposure Bands Residual Region.Schedule SmallCut Flex Flex.Measure ScanPrice Cable
set_option maxHeartbeats 2300000
set_option maxRecDepth 9300

def earliest (n : ℕ) (X : Cell) := ((List.range n).filter X.contains).headD n

def blockedOwners (V : List Block) (es : Rows) : Cells :=
  ((V.flatMap fun b => b.2.2).map Prod.fst).filter fun U => Cable.odd U es

def precedes (v : Rate) (F : Cells) (U W : Cell) :=
  let n := v.1.1
  listedIn n (access v F U) W && decide (earliest n W < earliest n U)

def leaders (v : Rate) (F M : Cells) :=
  distinctCells v.1.1 (M.filter fun U => !(sees M (precedes v F U)))

def selectedEdits (g : Graph) (D : List Block) (es : Rows) :=
  leaders g.1 g.2 (blockedOwners D es)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {q : Region.Schedule R R.children} {S : q.PriceSeed} {B : q.BlockTrees}
    {P : PriceRun S B} {A : RegionalDirections B P.tree} {V : List Block}
    {cs xs : List ℚ} {s : ℚ} {F M : Cells} {U W : Cell} {X Y : Piece n}
    {G : Edges n} {es : Rows}

local notation "v₀" => ((n,cs,xs),s)

def leastResident (X : Piece n) : ℕ :=
  if h : X.Nonempty then (X.min' h).val else n

theorem earliest_eq (n : ℕ) (U : Cell) :
    earliest n U = leastResident (members n U) := by
  have spec (i : Fin n) :
      i.val ∈ (List.range n).filter U.contains ↔ i ∈ members n U := by
    simp [List.mem_filter,mem_members,i.isLt]
  by_cases h : (members n U).Nonempty
  · let i := (members n U).min' h
    have hit := (spec i).mpr (min'_mem _ h)
    have sorted : ((List.range n).filter U.contains).Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have lower (j) (hj : j ∈ (List.range n).filter U.contains) : i.val ≤ j := by
      have lt := List.mem_range.mp (List.mem_filter.mp hj).1
      exact (members n U).min'_le _ ((spec ⟨j,lt⟩).mp hj)
    rw [leastResident,dif_pos h,earliest]
    change _ = i.val
    generalize (List.range n).filter U.contains = l at sorted lower hit ⊢
    cases l with
    | nil => contradiction
    | cons a l =>
      have le := lower a (List.mem_cons_self ..)
      rw [List.headD_cons]
      rcases List.mem_cons.mp hit with e|e
      · exact e.symm
      exact (((List.pairwise_cons.mp sorted).1 _ e).le).antisymm le
  have empty : (List.range n).filter U.contains = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro j hj
    have lt := List.mem_range.mp (List.mem_filter.mp hj).1
    exact h ⟨⟨j,lt⟩,(spec _).mp hj⟩
  rw [leastResident,dif_neg h,earliest,empty,List.headD_nil]

theorem leastResident_inj (hx : X ∈ q.final) (hy : Y ∈ q.final)
    (he : leastResident X = leastResident Y) : X = Y := by
  have a := q.final_sub hx
  have b := q.final_sub hy
  have x := (R.mem_children.mp a).1.nonempty
  have y := (R.mem_children.mp b).1.nonempty
  rw [leastResident,dif_pos x,leastResident,dif_pos y] at he
  by_contra ne
  exact disjoint_left.mp (R.children_disjoint a b ne) (min'_mem X x)
    (show X.min' x ∈ Y from (Fin.ext he : X.min' x = Y.min' y).symm ▸ min'_mem Y y)

theorem blocked_spec (div : Division P A V) (copy : Copies G es) :
    reads n (blockedOwners V es) = A.blockedSites G := by
  obtain ⟨I,f,nd,eq,rfl,ok⟩ := div
  ext X
  rw [reads_iff,RegionalDirections.blockedSites,mem_biUnion]
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨hm,odd⟩ := List.mem_filter.mp hU
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    obtain ⟨b,hb,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨J,hj,rfl⟩ := List.mem_map.mp hb
    have hj' : J ∈ q.blocks.blocks := eq ▸ List.mem_toFinset.mpr hj
    obtain ⟨hc,hit⟩ := ((ok J hj').pairs _ _).mp ⟨p,hp,rfl,rfl⟩
    have ho := (A.blocks J hc).dirs.tests_sub _ hit
    obtain ⟨_,ord,_,t,_⟩ := q.options_mem.mp ho
    have side : Side (members n p.1) p.1 := fun i => mem_members.symm
    refine ⟨J,hj',?_⟩
    rw [RegionalDirections.blockedIn,dif_pos hc]
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨t.inside,ord⟩,
      Nat.not_even_iff_odd.mpr ((copy.odd_iff side).mp odd),_,hit⟩
  rintro ⟨J,hj,hit⟩
  rw [RegionalDirections.blockedIn] at hit
  split at hit
  next hc =>
    obtain ⟨_,odd,Y,hy⟩ := mem_filter.mp hit
    obtain ⟨p,hp,rfl,rfl⟩ := ((ok J hj).pairs _ _).mpr ⟨hc,hy⟩
    have mem : J ∈ I := List.mem_toFinset.mp (eq.symm ▸ hj)
    have side : Side (members n p.1) p.1 := fun i => mem_members.symm
    refine ⟨p.1,List.mem_filter.mpr ⟨?_,(copy.odd_iff side).mpr
      (Nat.not_even_iff_odd.mp odd)⟩,rfl⟩
    exact List.mem_map_of_mem (List.mem_flatMap.mpr ⟨f J,List.mem_map_of_mem mem,hp⟩)
  exact (notMem_empty _ hit).elim

def Canonical (A : RegionalDirections B P.tree) (G : Edges n) :=
  ∀ X ∈ A.edits G, ∀ Y ∈ A.blockedSites G, cluster R.graph q.final X = cluster R.graph q.final Y →
    leastResident X ≤ leastResident Y

theorem precedes_iff (h : Context R cs xs s) (hf : reads n F = q.final)
    (hu : members n U ∈ q.final) (hw : members n W ∈ q.final) :
    precedes v₀ F U W = true ↔
      cluster R.graph q.final (members n U) = cluster R.graph q.final (members n W) ∧
        leastResident (members n W) < leastResident (members n U) := by
  rw [precedes,Bool.and_eq_true,listedIn_iff,← reads_iff,h.access_iff (hf.symm ▸ hu),hf,
    decide_eq_true_eq,earliest_eq,earliest_eq]
  apply and_congr_left
  intro _
  refine ⟨fun r => cluster_eq (mem_cluster.mpr ⟨hw,r⟩),fun eq => ?_⟩
  exact (mem_cluster.mp (eq.symm ▸ cluster_self R.graph hw :
    members n W ∈ cluster R.graph q.final (members n U))).2

theorem edits_spec (div : Division P A V) (copy : Copies G es)
    (h : Context R cs xs s) (hf : reads n F = q.final) (order : Canonical A G) :
    ((selectedEdits (v₀,F) V es).map (members n)).Nodup ∧
      reads n (selectedEdits (v₀,F) V es) = A.edits G := by
  let M := blockedOwners V es
  have eq : reads n M = A.blockedSites G := blocked_spec div copy
  have blocked (U) (hu : U ∈ M) : members n U ∈ A.blockedSites G :=
    eq ▸ reads_iff.mpr ⟨U,hu,rfl⟩
  have final (U) (hu : U ∈ M) := q.ordinary_final (A.blocked_info G (blocked U hu)).1
  let K := M.filter fun U => !(sees M (precedes v₀ F U))
  have nd := distinct_spec n K [] (by simp)
  refine ⟨nd.1,?_⟩
  change reads n (distinctCells n K) = _
  ext X
  simp only [reads,distinctCells,List.mem_toFinset,nd.2,List.map_nil,List.not_mem_nil,
    or_false,List.mem_map]
  constructor
  · rintro ⟨U,hU,rfl⟩
    obtain ⟨hu,step⟩ := List.mem_filter.mp hU
    obtain ⟨Y,hy,same⟩ := A.covered G (blocked _ hu)
    obtain ⟨W,hw,rfl⟩ := reads_iff.mp (eq.symm ▸ A.edits_sub G hy)
    have lo := order _ hy _ (blocked _ hu) same.symm
    have hi := le_of_not_gt fun gt => (all_pass.mp step) _ hw
      ((precedes_iff h hf (final _ hu) (final _ hw)).mpr ⟨same,gt⟩)
    exact (leastResident_inj (final _ hu) (final _ hw) (hi.antisymm lo)).symm ▸ hy
  intro ed
  obtain ⟨U,hu,rfl⟩ := reads_iff.mp (eq.symm ▸ A.edits_sub G ed)
  refine ⟨U,List.mem_filter.mpr ⟨hu,all_pass.mpr ?_⟩,rfl⟩
  intro W hw before
  obtain ⟨same,gt⟩ := (precedes_iff h hf (final _ hu) (final _ hw)).mp before
  exact (not_lt_of_ge (order _ ed _ (blocked _ hw) same)) gt

end
end Reservations.Paper.Basis.Sections
#print axioms Reservations.Paper.Basis.Sections.edits_spec
