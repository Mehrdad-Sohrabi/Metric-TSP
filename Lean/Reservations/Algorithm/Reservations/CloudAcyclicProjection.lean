import Reservations.CloudCycleSubspine
import Reservations.CloudCycleProjection
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At an active site, suppose the opposite anchor can reach a
vertex of the tree joining the proposed member's final contacts.
Every final contact of the opposite member is then already in its
anchor component. Otherwise the putatively missed contact would
separate two portions of a tree that joins it internally. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 600000
set_option maxRecDepth 3600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z K : Piece (n+1)}
  {A : Finset (Fin L.m)} {T H G : Labels (n+1)}
  {u v y w : Fin (n+1)} {e : Label (n+1)}
  {ext : Fin L.m → Label (n+1)} {F : Finset (Piece (n+1))}

private theorem avoid_tips
    (sub : T ∩ L.lowPrefix (Route.top L i) ⊆ G)
    (hit : ∀ X ∈ F, X ⊆ K)
    (boundary : ∀ a ∈ K, ∀ b ∉ K, (edgeGraph G).Adj a b → a ∈ Z)
    (joined : ∀ a ∈ Z, ∀ b ∈ Z,
      (edgeGraph ((T ∩ L.lowPrefix (Route.top L i)) ∩ insideEdges K)).Reachable a b)
    (he : e ∈ subspine L T i F) (hw : w ∈ e) : w ∈ K := by
  obtain ⟨_,X,hX,Y,hY,x,hx,y,hy,path,cut⟩ := mem_filter.mp he
  by_contra bad
  apply cut
  apply (connected_side (fun a ha b hb adj => boundary a ha b hb (edgeGraph_mono sub adj))
    joined x (hit X hX hx) y (hit Y hY hy) path).mono
  apply edgeGraph_mono
  intro f hf
  obtain ⟨hf,inside⟩ := mem_inter.mp hf
  refine mem_erase.mpr ⟨?_,(mem_inter.mp hf).1⟩
  intro eq
  subst f
  exact bad ((mem_insideEdges.mp inside).2 _ hw)

private theorem deleted_convex (hT : Bands.Greedy L.priorityKey T)
    (cell : d.Cell (L.site i).level Z) (sub : T ∩ L.lowPrefix (Route.top L i) ⊆ G)
    (ny : y ∉ Z) (hit : ∀ X ∈ F, X ⊆ (spanAt (G ∩ insideEdges Zᶜ) y)ᶜ)
    (he : e ∈ subspine L T i F) (hw : w ∈ e) :
    w ∉ spanAt (G ∩ insideEdges Zᶜ) y := by
  let M := spanAt (G ∩ insideEdges Zᶜ) y
  have outside (a) (ha : a ∈ M) : a ∉ Z := by
    refine Bands.propagate_reachable (spanAt_mem.mp ha) (fun b => b ∉ Z) ny ?_
    intro b c _ bc
    exact mem_compl.mp ((mem_insideEdges.mp (mem_inter.mp (edgeGraph_adj.mp bc).1).2).2 _
      (Sym2.mem_mk_right _ _))
  apply mem_compl.mp
  apply avoid_tips (Z:=Z) sub hit _ _ he hw
  · intro a ha b hb edge
    have hin : b ∈ M := of_not_not (fun h => hb (mem_compl.mpr h))
    by_contra na
    apply mem_compl.mp ha
    apply spanAt_mem.mpr
    apply (spanAt_mem.mp hin).trans
    obtain ⟨mem,ne⟩ := edgeGraph_adj.mp edge.symm
    apply SimpleGraph.Adj.reachable
    refine edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨mem,mem_insideEdges.mpr ⟨?_,?_⟩⟩,ne⟩
    · rwa [Sym2.mk_isDiag_iff]
    intro v hv
    apply mem_compl.mpr
    rcases Sym2.mem_iff.mp hv with rfl|rfl
    · exact outside _ hin
    exact na
  intro a ha b hb
  have ann := cell.reach ha hb
  rw [←hT.prefix_reach _ (L.band_down _)] at ann
  have cl : PrefixClosed (T ∩ d.F (L.site i).level) Z :=
    fun _ h _ r => cell.absorb h (r.mono (edgeGraph_mono inter_subset_right))
  refine (closed_tree cl ha ann).mono (edgeGraph_mono ?_)
  intro f hf
  obtain ⟨hf,inside⟩ := mem_inter.mp hf
  obtain ⟨tree,low⟩ := mem_inter.mp hf
  obtain ⟨nd,atZ⟩ := mem_insideEdges.mp inside
  exact mem_inter.mpr ⟨mem_inter.mpr ⟨tree,L.lower_prefix ((top_band L i).active rfl) low⟩,
    mem_insideEdges.mpr ⟨nd,fun v hv => mem_compl.mpr (fun h => outside _ h (atZ v hv))⟩⟩

private theorem meet_deleted (hT : Bands.Greedy L.priorityKey T)
    (cell : d.Cell (L.site i).level Z) (sub : H ⊆ G)
    (tree : T ∩ L.lowPrefix (Route.top L i) ⊆ G)
    (none : ∀ z ∈ Z, ¬(edgeGraph H).Reachable y z)
    (he : e ∈ subspine L T i F) (hw : w ∈ e) (path : (edgeGraph H).Reachable y w) :
    ∃ X ∈ F, ∃ x ∈ X, (edgeGraph (G ∩ insideEdges Zᶜ)).Reachable y x := by
  by_contra! bad
  have ny : y ∉ Z := fun h => none y h (.refl _)
  have hit : ∀ X ∈ F, X ⊆ (spanAt (G ∩ insideEdges Zᶜ) y)ᶜ :=
    fun X hX x hx => mem_compl.mpr (fun h => bad X hX x hx (spanAt_mem.mp h))
  apply deleted_convex hT cell tree ny hit he hw
  apply spanAt_mem.mpr
  refine (closed_tree (spanAt_closed H y) (spanAt_mem.mpr (.refl _)) path).mono (edgeGraph_mono ?_)
  intro f hf
  obtain ⟨hf,inside⟩ := mem_inter.mp hf
  obtain ⟨nd,atF⟩ := mem_insideEdges.mp inside
  exact mem_inter.mpr ⟨sub hf,mem_insideEdges.mpr ⟨nd,fun v hv => mem_compl.mpr (fun h =>
    none v h (spanAt_mem.mp (atF v hv)))⟩⟩


private theorem opposite_essential (far : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (uv : L.Ends i U V)
    (Y : L.Anchor i V (anchorMass L i))
    (hz : Z ∈ L.finalContactsAt i V) (hX : X ∈ L.finalContactsAt i U) (nx : X ≠ Z) :
    ¬(graph L i Z).Reachable Y.A X := by
  have z := (L.localPlan _).after _ (L.in_plan i) (mem_filter.mp hz).2
  have a : X ∈ (L.step i).rest.erase Z := mem_erase.mpr
    ⟨nx,(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp hX).2⟩
  have u : U ∈ ((L.step i).live.erase V).erase Z := by
    refine mem_erase.mpr ⟨(end_separate uv.mem.1 z).1,mem_erase.mpr ⟨?_,L.ends_live uv.mem.1⟩⟩
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact (L.avail i).adj.ne
    exact (L.avail i).adj.ne.symm
  have first : (remaining (L.site i).graph (((L.step i).live.erase V).erase Z)).Adj U X :=
    ⟨(mem_filter.mp (mem_filter.mp hX).1).2,u,avoid Z uv.mem.2 a⟩
  have must : Bypass.MustVisit L i V U Y.A := by
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact Bypass.right far full Y
    exact Bypass.left far full Y
  intro path
  exact must Z (L.final_sub _ _ hz)
    (first.reachable.trans (path.symm.mono (remaining_mono _ (avoid Z uv.mem.2))))

/-- The alternate test when the opposite anchor already meets a proposed
path. This only needs a lower-tree inclusion and an upper bound on the
cables in use. -/
theorem opposite_contacts (hT : Bands.Greedy L.priorityKey T) (far : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (uv : L.Ends i U V)
    (Y : L.Anchor i V (anchorMass L i))
    (lower : T ∩ d.F (L.site i).level ⊆ H)
    (upper : H ⊆ L.lowPrefix (Route.top L i) ∪ L.cables A ext (L.site i).level)
    (lt : ∀ j ∈ A, j < i) (ends : ∀ j ∈ A, EndsAt L j (ext j))
    (meets : ∃ y ∈ Y.A, ∃ e ∈ subspine L T i (L.finalContactsAt i U), ∃ w ∈ e,
       (edgeGraph H).Reachable y w) :
    ∀ Z ∈ L.finalContactsAt i V, ∀ z ∈ Z, ∀ y ∈ Y.A, (edgeGraph H).Reachable y z := by
  intro Z hz z hZ a ha
  obtain ⟨y,hy,e,he,w,hw,path⟩ := meets
  have zc : Z ∈ contacts L i := by
    rcases uv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact mem_union_right _ hz
    exact mem_union_left _ hz
  have inside {X : Piece (n+1)} (hf : X ∈ (L.localPlan (L.site i)).final)
      {u v : Fin (n+1)} (hu : u ∈ X) (hv : v ∈ X) : (edgeGraph H).Reachable u v := by
    apply SimpleGraph.Reachable.mono (edgeGraph_mono lower)
    rw [hT.prefix_reach _ (L.band_down _)]
    exact (final_cell hf).1.reach hu hv
  have ya := (mem_filter.mp Y.final).2
  have yz := inside ya ha hy
  by_contra bad
  have none : ∀ v ∈ Z, ¬(edgeGraph H).Reachable y v :=
    fun v hv h => bad (yz.trans (h.trans (inside (stays zc) hv hZ)))
  have ny : Y.A ≠ Z := fun eq => none y (eq ▸ hy) (.refl _)
  obtain ⟨X,hX,x,hx,r⟩ := meet_deleted hT (final_cell (stays zc)).1 upper
    (fun _ h => mem_union_left _ (mem_inter.mp h).2) none he hw path
  have outside : x ∉ Z := by
    refine Bands.propagate_reachable r (fun b => b ∉ Z) (fun h => none _ h (.refl _)) ?_
    intro b c _ bc
    exact mem_compl.mp ((mem_insideEdges.mp (mem_inter.mp (edgeGraph_adj.mp bc).1).2).2 _
      (Sym2.mem_mk_right _ _))
  have nx : X ≠ Z := fun eq => outside (eq ▸ hx)
  exact opposite_essential far full uv Y hz hX nx
    (lift_avoid (fun _ h => h) lt ends zc hy hx ya ny (mem_filter.mp hX).2 nx r)

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.opposite_contacts
