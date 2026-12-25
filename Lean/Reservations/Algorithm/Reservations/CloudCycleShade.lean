import Reservations.CloudCycleSpine
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The early-class separator sees each earlier spine in just one branch. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

theorem traced_avoid (hT : Bands.Greedy L.priorityKey T) (hz : Z ∈ contacts L i)
    (lt : j < i) (site : L.site i = L.site j) (hu : u ∈ traced L T j)
    (nz : spanAt (L.lowPrefix (Early.base L i)) u ≠ part L (Early.base L i) Z) :
    vertex d (L.site i).level u ∈ (L.localPlan (L.site i)).final ∧
    (graph L i Z).Reachable (L.U j) (vertex d (L.site i).level u) := by
  let key := spanAt (L.lowPrefix (Early.base L i))
  let g := vertex d (L.site i).level
  let z := part L (Early.base L i) Z
  let K : Piece (n+1) := univ.filter fun a => key a = z ∨
    (g a ∈ (L.localPlan (L.site i)).final ∧ (graph L i Z).Reachable (L.U j) (g a))
  have away (a) (h : g a = Z) : key a = z := by
    unfold z
    rw [←h]
    exact (part_eq (Early.base_band L i) (i:=i) rfl (vertex_cell d _ a) (own_vertex d _ a)).symm
  suffices sub : traced L T j ⊆ K from ((mem_filter.mp (sub hu)).2.resolve_left nz)
  refine traced_side hT (z:=z) ?_ ?_ ?_
  · intro U hU a ha
    have fin : U ∈ (L.localPlan (L.site i)).final := by rw [site];exact stays hU
    have eq : g a = U := vertex_eq (final_cell fin).1 ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_cases e : U = Z
    · exact .inl (away _ (eq.trans e))
    rw [eq]
    exact .inr ⟨fin,earlier hz lt site hU e⟩
  · intro a e
    rw [Early.base,←site] at e
    exact mem_filter.mpr ⟨mem_univ _,.inl e⟩
  intro a ha b hb edge
  rw [Route.top,←site] at edge
  rw [Early.base,←site]
  by_contra bad
  obtain ⟨fa,path⟩ := (mem_filter.mp ha).2.resolve_left bad
  apply hb
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_cases e : g b = Z
  · exact .inl (away _ e)
  have fb : g b ∈ (L.localPlan (L.site i)).final := by
    have sub := Discount.Cutoff.final (top_band L i) (i:=i) rfl fa rfl
    apply sub
    rw [part_eq (top_band L i) (i:=i) rfl (vertex_cell d _ a) (own_vertex d _ a)]
    exact mem_image_of_mem _ (spanAt_mem.mpr edge.reachable)
  refine .inr ⟨fb,path.trans ?_⟩
  by_cases eq : g a = g b
  · rw [eq]
  have left := (L.localPlan _).after _ (L.in_plan i) fa
  have right := (L.localPlan _).after _ (L.in_plan i) fb
  have adj : (graph L i Z).Adj (g a) (g b) := by
    refine ⟨⟨eq,s(a,b),mem_inter.mpr ⟨?_,?_⟩⟩,mem_erase.mpr ⟨mt (away _) bad,left⟩,
      mem_erase.mpr ⟨e,right⟩⟩
    · exact mem_betweenEdges_pair.mpr (.inl ⟨own_vertex _ _ _,own_vertex _ _ _⟩)
    exact (mem_filter.mp (edgeGraph_adj.mp edge).1).1
  exact adj.reachable

theorem spine_shade (hT : Bands.Greedy L.priorityKey T) (full : ∀ R, (L.localPlan R).Full)
    (far : farClass L i) (reg : ∀ j ∈ S, L.site j = R) (hi : i ∈ S)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (third : Bypass.Third L i (Early.base L i) X.A Y.A) :
    let key := part L (Early.base L i)
    let city := spanAt (L.lowPrefix (Early.base L i))
    ∃ z, ∃ f : Piece (n+1) → Prop, key X.A ≠ z ∧ key Y.A ≠ z ∧ f (key X.A) ∧ ¬f (key Y.A) ∧
      ∀ j ∈ S, j < i → ∀ a ∈ (traced L T j).image city, a ≠ z →
        ∀ b ∈ (traced L T j).image city, b ≠ z → (f a ↔ f b) := by
  let key := part L (Early.base L i)
  have glue : Connected L i key := prefix_connected (Early.base_band L i)
  obtain ⟨Z,hz,nx,ny⟩ := third
  let shade := fun k => ∃ U ∈ (L.localPlan (L.site i)).final, key U = k ∧
    (graph L i Z).Reachable X.A U
  have detect (A) (a : A ∈ (L.localPlan (L.site i)).final) (ne : key A ≠ key Z) :
      shade (key A) ↔ (graph L i Z).Reachable X.A A := by
    refine ⟨?_,fun h => ⟨A,a,rfl,h⟩⟩
    rintro ⟨B,b,eq,path⟩
    exact path.trans (glue B b A a eq Z (fun same => ne (eq.symm.trans same)))
  refine ⟨key Z,shade,nx.symm,ny.symm,⟨X.A,(mem_filter.mp X.final).2,rfl,.refl _⟩,?_,?_⟩
  · intro h
    exact sever far (full _) X Y hz (fun e => nx.symm (congrArg key e))
      (fun e => ny.symm (congrArg key e)) ((detect Y.A (mem_filter.mp Y.final).2 ny.symm).mp h).symm
  intro j hj lt a ha na b hb nb
  obtain ⟨u,hu,rfl⟩ := mem_image.mp ha
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hb
  have eq := (reg i hi).trans (reg j hj).symm
  obtain ⟨fu,p⟩ := traced_avoid hT hz lt eq hu na
  obtain ⟨fv,q⟩ := traced_avoid hT hz lt eq hv nb
  have wu := part_eq (Early.base_band L i) (i:=i) rfl (vertex_cell d _ u) (own_vertex d _ u)
  have wv := part_eq (Early.base_band L i) (i:=i) rfl (vertex_cell d _ v) (own_vertex d _ v)
  have du := detect _ fu (fun e => na (wu.symm.trans e))
  have dv := detect _ fv (fun e => nb (wv.symm.trans e))
  rw [←wu,←wv,du,dv]
  exact ⟨fun h => h.trans (p.symm.trans q),fun h => h.trans (q.symm.trans p)⟩

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.spine_shade
