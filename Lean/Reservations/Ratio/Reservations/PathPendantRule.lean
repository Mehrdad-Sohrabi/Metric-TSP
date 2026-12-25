import Reservations.PathTwoOwners

/-!
# The pendant assignment rule (draft lines 2297, 2487–2492, 2527–2529)

The draft's rule, on an actual cyclic block `J` with heavy forest `H` and covering tree `T ⊇ H`:

* `K_J` consists of the covering-tree links outside the heavy forest (`kGraph`).
* The isolate trees are the components of the `K_J` links on the isolates (`isolateTrees`). A
  pendant tree has exactly one link to the vertices of the nontrivial heavy components, at its
  attachment vertex (`AttachedAt`).
* `P_u` consists of the isolates of the pendant trees attached at the ordinary vertex `u` or at a
  terminal leaf of the heavy forest adjacent to `u` (`LeafAt`, `pendantSet`).
* A candidate `i j` is tested with witness `j` if `j` is full (ordinary, both heavy edges present,
  no `K_J` link) and every chord of `j` enters the branch of `T_J - j` away from `i` (draft
  line 2297; `FullAt`, `TestedBy`, `Tested`).
* A main contact is the end, in a nontrivial heavy component, of a `K_J` link other than a pendant
  attachment (`MainContact`).
* An owner assignment `Owned u y`: the untested candidate `u y` (a heavy-forest edge) meets no main
  contact and is assigned to its ordinary end `u` through a pendant attachment at `u` or at the
  terminal leaf `y`.

Proved here:

* `pendantSet_sub`, `pendantSet_disjoint`: the sets `P_u` are disjoint sets of isolates.
* `Owned.chord`: every owner has a chord to `P_u` (draft line 2492), "either an attachment or, at a
  full owner, by failure of the test towards the attached leaf". An owner without a pendant tree of
  its own and without `K_J` links is full (`full_of_leaf`), and the branch of `T_J - u` containing
  the leaf consists of the leaf and its pendant trees (`branch_sub`).
* `Owned.bridge`: owners lie on bridge strings (with `owner_bridge`).
* Stops: an owner traces its single positive assignment once and stops at most once, so the stops
  are indexed by their owners. `owner_stops_le` bounds them by the number of isolates
  (`stops_le_isolates`), and in the special block (`u = a = 0`, `p = q = 2`) there is at most one
  owner (`special_owners_le_one`, with `two_owners`).
* `block_budget_rule`: `block_budget_stopsU1` with the stops of the rule, so its hypotheses `s ≤ p`
  and the special-block bound are discharged.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Paths.Graphic
open RecursiveTSP.Price.Exposure
set_option maxHeartbeats 2000000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H S T : Labels q.final.card} {J : Finset (Piece n)}
  {u v w y : Piece n} {C D : Finset (Piece n)}

/-- Indexed labels of the region graph give adjacencies of the region graph. -/
theorem indexed_graph_adj {B : Labels q.final.card} (hB : B ⊆ q.F)
    (he : (q.indexed B).Adj u v) : R.graph.Adj u v := by
  obtain ⟨i,j,rfl,rfl,h⟩ := he
  exact q.mem_F.mp (hB (edgeGraph_adj.mp h).1)

/-- An isolate carries no heavy-forest edge. -/
theorem isolate_no_heavy (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J))
    (hu : u ∈ q.isolates J) : ¬ (q.indexed H).Adj u v := by
  intro he
  obtain ⟨hT,hi⟩ := mem_filter.mp hu
  have hv := (q.basis_touches hh he).resolve_left (mem_sdiff.mp hT).2
  exact disjoint_left.mp hi (q.basis_core hj hh he) hv

/-- The links of the contracted tree `K_J`: covering-tree labels outside the heavy forest. -/
def kGraph (H T : Labels q.final.card) : SimpleGraph (Piece n) := q.indexed (T \ H)

/-- The isolate trees: the components of the `K_J` links on the isolates. -/
def isolateTrees (H T : Labels q.final.card) (J : Finset (Piece n)) : Finset (Finset (Piece n)) :=
  clusters (q.kGraph H T) (q.isolates J)

/-- The `K_J` links from an isolate tree to the vertices of the nontrivial heavy components. -/
def attachments (H T : Labels q.final.card) (J C : Finset (Piece n)) :
    Finset (Piece n × Piece n) :=
  directed (q.kGraph H T) C (J \ q.isolates J)

/-- The pendant tree `C` is attached at `v` by its single link to the nontrivial components. -/
def AttachedAt (H T : Labels q.final.card) (J C : Finset (Piece n)) (v : Piece n) : Prop :=
  C ∈ q.isolateTrees H T J ∧ (q.attachments H T J C).card = 1 ∧
    ∃ r ∈ C, (r,v) ∈ q.attachments H T J C

/-- `y` is a terminal leaf of the heavy forest whose only heavy neighbour is `u`. -/
def LeafAt (H : Labels q.final.card) (J : Finset (Piece n)) (y u : Piece n) : Prop :=
  y ∈ q.terminals J ∧ J.filter ((q.indexed H).Adj y) = {u}

/-- `P_u`: the isolates of the pendant trees attached at the ordinary vertex `u` or at a terminal
leaf of the heavy forest adjacent to `u`. -/
def pendantSet (H T : Labels q.final.card) (J : Finset (Piece n)) (u : Piece n) :
    Finset (Piece n) :=
  ((q.isolateTrees H T J).filter fun C => u ∈ q.ordinary ∧
    ∃ v, q.AttachedAt H T J C v ∧ (v = u ∨ q.LeafAt H J v u)).biUnion id

/-- `u` is full: ordinary, both heavy edges present and no `K_J` link at `u`. -/
def FullAt (H T : Labels q.final.card) (J : Finset (Piece n)) (u : Piece n) : Prop :=
  u ∈ q.ordinary ∧ (J.filter ((q.indexed H).Adj u)).card = 2 ∧ ∀ v, ¬ (q.kGraph H T).Adj u v

/-- The candidate `i j` is tested with witness `j` (draft line 2297): `j` is full and every chord
of `j` enters the branch of `T_J - j` away from `i`. -/
def TestedBy (H T : Labels q.final.card) (J : Finset (Piece n)) (i j : Piece n) : Prop :=
  q.FullAt H T J j ∧ ∀ w ∈ J, R.graph.Adj j w → ¬ (core R.graph J).Adj j w →
    w ∉ cluster (q.indexed T) (J.erase j) i

/-- The candidate `i j` is tested in either orientation. -/
def Tested (H T : Labels q.final.card) (J : Finset (Piece n)) (i j : Piece n) : Prop :=
  q.TestedBy H T J i j ∨ q.TestedBy H T J j i

/-- `v` is a main contact: the end, in a nontrivial heavy component, of a `K_J` link other than a
pendant attachment at `v`. -/
def MainContact (H T : Labels q.final.card) (J : Finset (Piece n)) (v : Piece n) : Prop :=
  v ∈ J \ q.isolates J ∧ ∃ w, (q.kGraph H T).Adj v w ∧
    ¬ (w ∈ q.isolates J ∧ ∃ C, q.AttachedAt H T J C v ∧ w ∈ C)

/-- An owner assignment (draft line 2492): the untested candidate `u y`, a heavy-forest edge
meeting no main contact, is assigned to its ordinary end `u` through a pendant attachment at `u`
or at the terminal leaf `y`. -/
structure Owned (H T : Labels q.final.card) (J : Finset (Piece n)) (u y : Piece n) : Prop where
  heavy : (q.indexed H).Adj u y
  ordinary : u ∈ q.ordinary
  untested : ¬ q.Tested H T J u y
  main : ¬ q.MainContact H T J u ∧ ¬ q.MainContact H T J y
  meets : (∃ C, q.AttachedAt H T J C u) ∨ q.LeafAt H J y u ∧ ∃ C, q.AttachedAt H T J C y

/-- A pendant tree has a unique attachment vertex. -/
theorem attached_unique (h₁ : q.AttachedAt H T J C v) (h₂ : q.AttachedAt H T J C w) :
    v = w := by
  obtain ⟨e,he⟩ := card_eq_one.mp h₁.2.1
  obtain ⟨r,-,hr⟩ := h₁.2.2
  obtain ⟨r',-,hr'⟩ := h₂.2.2
  rw [he] at hr hr'
  exact (Prod.mk.inj ((mem_singleton.mp hr).trans (mem_singleton.mp hr').symm)).2

theorem pendantSet_sub : q.pendantSet H T J u ⊆ q.isolates J := by
  intro r hr
  obtain ⟨C,hC,hrC⟩ := mem_biUnion.mp hr
  exact component_sub (mem_filter.mp hC).1 hrC

theorem pendantSet_ordinary (hr : w ∈ q.pendantSet H T J u) : u ∈ q.ordinary := by
  obtain ⟨C,hC,-⟩ := mem_biUnion.mp hr
  exact (mem_filter.mp hC).2.1

/-- The sets `P_u` are disjoint (draft line 2492). -/
theorem pendantSet_disjoint (huv : u ≠ v) :
    Disjoint (q.pendantSet H T J u) (q.pendantSet H T J v) := by
  refine disjoint_left.mpr fun r hr hr' => huv ?_
  obtain ⟨C,hC,hrC⟩ := mem_biUnion.mp hr
  obtain ⟨D,hD,hrD⟩ := mem_biUnion.mp hr'
  obtain ⟨hCt,huo,a,ha,hau⟩ := mem_filter.mp hC
  obtain ⟨hDt,hvo,b,hb,hbv⟩ := mem_filter.mp hD
  have hCD : C = D := by
    rw [component_eq hCt (show r ∈ C from hrC),component_eq hDt (show r ∈ D from hrD)]
  rw [← hCD] at hb
  have hab : a = b := q.attached_unique ha hb
  rw [← hab] at hbv
  rcases hau with hau|⟨hat,hau⟩ <;> rcases hbv with hbv|⟨hbt,hbv⟩
  · exact hau.symm.trans hbv
  · rw [hau] at hbt
    exact absurd huo (mem_sdiff.mp hbt).2
  · rw [hbv] at hat
    exact absurd hvo (mem_sdiff.mp hat).2
  · exact singleton_inj.mp (hau.symm.trans hbv)

/-- An ordinary vertex whose heavy neighbour `y` is a terminal leaf of the heavy forest has both
of its heavy edges present; without `K_J` links it is full. -/
theorem full_of_leaf (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (huJ : u ∈ J)
    (hu : u ∈ q.ordinary) (hleaf : q.LeafAt H J y u) (hk : ∀ v, ¬ (q.kGraph H T).Adj u v) :
    q.FullAt H T J u := by
  refine ⟨hu,?_,hk⟩
  have hJb := (mem_filter.mp hj).1
  have hsub : J.filter ((q.indexed H).Adj u) ⊆ usable R.graph J u := fun v hv =>
    q.basis_core hj hh (mem_filter.mp hv).2
  have hdeg := q.ordinary_degree hJb huJ hu
  have hle := card_le_card hsub
  have hyu : (q.indexed H).Adj y u := by
    have hm : u ∈ J.filter ((q.indexed H).Adj y) := by
      rw [hleaf.2]
      exact mem_singleton_self _
    exact (mem_filter.mp hm).2
  have hyJ : y ∈ J := (mem_sdiff.mp hleaf.1).1
  have hyN : y ∈ J.filter ((q.indexed H).Adj u) := mem_filter.mpr ⟨hyJ,hyu.symm⟩
  by_contra hne
  have hone : (J.filter ((q.indexed H).Adj u)).card ≤ 1 := by omega
  have h1 : J.filter ((q.indexed H).Adj u) = {y} :=
    eq_singleton_iff_unique_mem.mpr ⟨hyN,fun v hv => card_le_one.mp hone v hv y hyN⟩
  obtain ⟨z,hz,hzy⟩ : ∃ z ∈ usable R.graph J u, z ≠ y := by
    by_contra! hall
    have hs : usable R.graph J u ⊆ {y} := fun v hv => mem_singleton.mpr (hall v hv)
    have := card_le_card hs
    rw [card_singleton] at this
    omega
  have hr := q.basis_join hh hj huJ hu hz
  have key := propagate_reachable hr (fun v => v = u ∨ v = y) (.inl rfl) (by
    rintro a b ha ⟨hab,-,hbJ⟩
    rcases ha with ha|ha
    · right
      have hm : b ∈ J.filter ((q.indexed H).Adj u) := mem_filter.mpr ⟨hbJ,ha ▸ hab⟩
      rw [h1] at hm
      exact mem_singleton.mp hm
    · left
      have hm : b ∈ J.filter ((q.indexed H).Adj y) := mem_filter.mpr ⟨hbJ,ha ▸ hab⟩
      rw [hleaf.2] at hm
      exact mem_singleton.mp hm)
  rcases key with h|h
  · exact (mem_usable.mp hz).2.1.ne h.symm
  · exact hzy h

/-- The branch of `T_J - u` containing the terminal leaf `y` adjacent to `u` consists of `y` and
the pendant trees attached at `y`, when `y` is no main contact. -/
theorem branch_sub (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hleaf : q.LeafAt H J y u) (hmain : ¬ q.MainContact H T J y)
    (hw : w ∈ cluster (q.indexed T) (J.erase u) y) :
    w = y ∨ ∃ C, q.AttachedAt H T J C y ∧ w ∈ C := by
  have hyJ : y ∈ J := (mem_sdiff.mp hleaf.1).1
  have hyu : (q.indexed H).Adj y u := by
    have hm : u ∈ J.filter ((q.indexed H).Adj y) := by
      rw [hleaf.2]
      exact mem_singleton_self _
    exact (mem_filter.mp hm).2
  have hyi : y ∉ q.isolates J := fun hi => q.isolate_no_heavy hj hh hi hyu
  have hT' : q.indexed T = q.indexed (H ∪ (T \ H)) := by rw [union_sdiff_of_subset hHT]
  have hr := (mem_cluster.mp hw).2
  refine propagate_reachable hr (fun w => w = y ∨ ∃ C, q.AttachedAt H T J C y ∧ w ∈ C)
    (.inl rfl) ?_
  rintro a b ha ⟨hab,haJ,hbJ⟩
  rw [hT'] at hab
  have hbu : b ≠ u := (mem_erase.mp hbJ).1
  have hbJ' : b ∈ J := (mem_erase.mp hbJ).2
  rcases q.indexed_union hab with hH|hK
  · rcases ha with ha|⟨C,hC,haC⟩
    · have hm : b ∈ J.filter ((q.indexed H).Adj y) := mem_filter.mpr ⟨hbJ',ha ▸ hH⟩
      rw [hleaf.2] at hm
      exact absurd (mem_singleton.mp hm) hbu
    · exact absurd hH (q.isolate_no_heavy hj hh (component_sub hC.1 haC))
  · rcases ha with ha|⟨C,hC,haC⟩
    · by_contra hb
      apply hmain
      refine ⟨mem_sdiff.mpr ⟨hyJ,hyi⟩,b,ha ▸ hK,fun ⟨_,C,hC,hbC⟩ => hb (.inr ⟨C,hC,hbC⟩)⟩
    · by_cases hbi : b ∈ q.isolates J
      · exact .inr ⟨C,hC,component_adj hC.1 haC hbi hK⟩
      · left
        have hmem : (a,b) ∈ q.attachments H T J C :=
          directed_mem.mpr ⟨haC,mem_sdiff.mpr ⟨hbJ',hbi⟩,hK⟩
        obtain ⟨r,-,hry⟩ := hC.2.2
        obtain ⟨e,he⟩ := card_eq_one.mp hC.2.1
        rw [he] at hmem hry
        exact (Prod.mk.inj ((mem_singleton.mp hmem).trans (mem_singleton.mp hry).symm)).2

/-- Every owner has a chord to `P_u` (draft line 2492): either the attachment of a pendant tree at
`u`, or, at a full owner, the chord witnessing failure of the test towards the attached leaf. -/
theorem Owned.chord (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hTJ : T ⊆ q.blockEdges J) (ho : q.Owned H T J u y) :
    ∃ r ∈ q.pendantSet H T J u, R.graph.Adj u r ∧ ¬ (core R.graph J).Adj u r := by
  have hKF : T \ H ⊆ q.F := sdiff_subset.trans (hTJ.trans (q.block_sub J))
  have hyu : u ∈ usable R.graph J y := q.basis_core hj hh ho.heavy.symm
  have huJ : u ∈ J := (mem_usable.mp hyu).1
  have hui : u ∉ q.isolates J := fun hi => (mem_sdiff.mp (mem_filter.mp hi).1).2 ho.ordinary
  have caseA : ∀ C, q.AttachedAt H T J C u →
      ∃ r ∈ q.pendantSet H T J u, R.graph.Adj u r ∧ ¬ (core R.graph J).Adj u r := by
    intro C hC
    obtain ⟨r,hrC,hru⟩ := hC.2.2
    obtain ⟨-,-,hK⟩ := directed_mem.mp hru
    have hri : r ∈ q.isolates J := component_sub hC.1 hrC
    refine ⟨r,mem_biUnion.mpr ⟨C,mem_filter.mpr ⟨hC.1,ho.ordinary,u,hC,.inl rfl⟩,hrC⟩,
      (q.indexed_graph_adj hKF hK).symm,fun h => ?_⟩
    exact q.isolate_core_adj (mem_filter.mp hri).2 huJ ho.ordinary h.symm
  rcases ho.meets with ⟨C,hC⟩|⟨hleaf,-⟩
  · exact caseA C hC
  by_cases hk : ∃ v, (q.kGraph H T).Adj u v
  · obtain ⟨v,hv⟩ := hk
    by_contra hno
    apply ho.main.1
    refine ⟨mem_sdiff.mpr ⟨huJ,hui⟩,v,hv,?_⟩
    rintro ⟨-,C,hC,-⟩
    exact hno (caseA C hC)
  push Not at hk
  have hfull := q.full_of_leaf hj hh huJ ho.ordinary hleaf hk
  have hnt : ¬ q.TestedBy H T J y u := fun h => ho.untested (.inr h)
  unfold TestedBy at hnt
  push Not at hnt
  obtain ⟨w,hwJ,hadj,hncore,hw⟩ := hnt hfull
  rcases q.branch_sub hj hh hHT hleaf ho.main.2 hw with h|⟨D,hD,hwD⟩
  · rw [h] at hncore
    exact absurd ⟨(mem_usable.mp (q.basis_core hj hh ho.heavy)).2.1,
      (mem_usable.mp (q.basis_core hj hh ho.heavy)).2.2⟩ hncore
  · exact ⟨w,mem_biUnion.mpr ⟨D,mem_filter.mpr ⟨hD.1,ho.ordinary,y,hD,.inr hleaf⟩,hwD⟩,
      hadj,hncore⟩

/-- Owners lie on bridge strings (draft line 2492). -/
theorem Owned.bridge (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hTJ : T ⊆ q.blockEdges J) (ho : q.Owned H T J u y) : ¬ q.Survives J u := by
  obtain ⟨r,hr,hadj,-⟩ := Owned.chord q hj hh hHT hTJ ho
  exact q.owner_bridge hj q.pendantSet_sub (mem_usable.mp (q.basis_core hj hh ho.heavy.symm)).1
    ho.ordinary ⟨r,hr,hadj⟩

/-- Every owner's set `P_u` is nonempty. -/
theorem Owned.nonempty (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hTJ : T ⊆ q.blockEdges J) (ho : q.Owned H T J u y) : (q.pendantSet H T J u).Nonempty := by
  obtain ⟨r,hr,-⟩ := Owned.chord q hj hh hHT hTJ ho
  exact ⟨r,hr⟩

/-- Stops of the rule. An owner traces its single positive assignment once and stops at most once
(draft line 2528), so the stops are a set of owners. They number at most the isolates. -/
theorem owner_stops_le (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hTJ : T ⊆ q.blockEdges J) (St : Finset (Piece n)) (hown : ∀ u ∈ St, ∃ y, q.Owned H T J u y) :
    St.card ≤ (q.isolates J).card :=
  Paths.Price.stops_le_isolates St id (Set.injOn_id _) (q.pendantSet H T J) (q.isolates J)
    (fun _ _ => q.pendantSet_sub)
    (fun u hu => by
      obtain ⟨y,hy⟩ := hown u hu
      exact Owned.nonempty q hj hh hHT hTJ hy)
    (fun _ _ _ _ hne => q.pendantSet_disjoint hne)

/-- In the special block (every terminal marked, `a = 0`, `p = q = 2`) there is at most one
owner, so at most one stop. -/
theorem special_owners_le_one (hj : J ∈ q.cyclic) (hh : Forest H (q.heavyPool J)) (hHT : H ⊆ T)
    (hTJ : T ⊆ q.blockEdges J) (hall : q.terminals J ⊆ q.marked J) (ha : q.spare H J = 0)
    (hp : (q.isolates J).card = 2) (hq : (q.heavyClasses H J).card = 2)
    (St : Finset (Piece n)) (hown : ∀ u ∈ St, ∃ y, q.Owned H T J u y) : St.card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  by_contra hne
  obtain ⟨y₁,h₁⟩ := hown u hu
  obtain ⟨y₂,h₂⟩ := hown v hv
  obtain ⟨X,hX,hXa,-⟩ := Owned.chord q hj hh hHT hTJ h₁
  obtain ⟨Y,hY,hYa,-⟩ := Owned.chord q hj hh hHT hTJ h₂
  have hXY : X ≠ Y := fun h => disjoint_left.mp (q.pendantSet_disjoint hne) hX (h ▸ hY)
  exact q.two_owners hj hall ha hp hq (q.pendantSet_sub hX) (q.pendantSet_sub hY) hXY
    (mem_usable.mp (q.basis_core hj hh h₁.heavy.symm)).1 h₁.ordinary hXa
    (mem_usable.mp (q.basis_core hj hh h₂.heavy.symm)).1 h₂.ordinary hYa hne

namespace Orientation
variable {q} (o : q.Orientation H J) (a : q.Assignments J S)

include o a in
/-- `block_budget_stopsU1` with the stops of the pendant rule. The stops are charged at distinct
owners, so there are at most `p` of them (`owner_stops_le`), and in the special block there is at
most one owner (`special_owners_le_one`). Only the main-stop count `s ≤ i(q-1)` remains a
hypothesis. -/
theorem block_budget_rule (hx : x ∈ subtourLP n) (hq : q.Full) (hj : J ∈ q.cyclic)
    (hh : Forest H (q.heavyPool J))
    (hT : Covers T (q.blockEdges J) H q.cap)
    (g : Paths.Graphic.Setting (q.blockEdges J) H S (q.directEdges H J))
    (debt : Vec q.final.card) (hs : ∀ e ∈ S, debt e ≤ q.cap e)
    (hc : ∀ e ∈ S, debt e ≤ Paths.Price.cap)
    (hk : 1 ≤ (q.heavyClasses H J).card) (ht : 3 ≤ (q.terminals J).card) (b : Bool)
    (size : ∀ t : ℝ, b = true → 8 ≤ (q.terminals J).card + (q.uncounted J t).card)
    (bridge : ∀ t : ℝ, (q.uncounted J t).card = 1 → (q.uncountedHeavy J t).card = 0 →
      (q.terminals J).card ≤ 5 →
      ¬(q.spare H J = 2 ∧ (q.countedIsolates J t).card = 0 ∧ (q.heavyClasses H J).card = 1) →
      1 ≤ (unabsorbed (q.indexed (H ∪ S)) J (q.uncounted J t)).card)
    (St : Finset (Piece n)) (hown : ∀ u ∈ St, ∃ y, q.Owned H T J u y)
    (hsi : (St.card:ℤ) ≤
      Paths.Price.stopNum (q.isolates J).card*(((q.heavyClasses H J).card:ℤ)-1)) :
    (((T \ H).card:ℝ) - ∑ e ∈ T \ H, q.cap e) +
      (1.25*(∑ U ∈ q.marked J, q.height J U) + ∑ e ∈ S, debt e) +
      (2*(Paths.Price.L:ℝ)*(q.spare H J:ℝ) + 4*(Paths.Price.L:ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        ((Paths.Price.L:ℝ)-Paths.Price.eps)*((q.isolates J).card:ℝ) +
        (Paths.Price.eps:ℝ)*((St.card:ℤ):ℝ) +
        (((if b then Paths.Price.cs else 0 : ℚ)):ℝ)*(((q.heavyClasses H J).card:ℝ)-1) +
        (Paths.Price.ae:ℝ)*(q.spare H J:ℝ)) ≤
    (Column.R:ℝ)*((q.terminals J).card - 2) + q.directBudget J +
      (Column.ell:ℝ)*(Paths.Rank.blockNeedU (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (((q.terminals J \ q.marked J) \ q.isolates J).card)
          (q.spare H J) b -
        (2.004*(q.spare H J:ℝ) + (2 - (Paths.Rank.price (q.isolates J).card b:ℝ)/1000)*
          (((q.heavyClasses H J).card:ℝ)-1)) -
        0.152*(Paths.Rank.stops (q.isolates J).card (q.heavyClasses H J).card
          ((q.terminals J \ q.marked J).card) (q.spare H J):ℝ)) := by
  have hTJ : T ⊆ q.blockEdges J := hT.sub
  have hHT : H ⊆ T := hT.keeps
  refine o.block_budget_stopsU1 a hx hq hj hh hT g debt hs hc hk ht b size bridge (St.card:ℤ)
    (by positivity) (by exact_mod_cast q.owner_stops_le hj hh hHT hTJ St hown) hsi ?_
  intro hu ha hp hq'
  have hall : q.terminals J ⊆ q.marked J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hu)
  have h1 := q.special_owners_le_one hj hh hHT hTJ hall ha (by exact_mod_cast hp)
    (by exact_mod_cast hq') St hown
  exact_mod_cast h1

end Orientation
end Reservations.Bands.Region.Schedule
