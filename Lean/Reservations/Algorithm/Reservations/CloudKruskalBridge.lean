import Reservations.CloudCycleCuts
import Reservations.CloudKruskalBridgeCuts
import Reservations.CloudKruskalCableOrder
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A non-final contact separates the two anchors above all tree edges of the band. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route Bands.Schedules.Realized
set_option maxHeartbeats 2400000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V X Y Z : Piece (n+1)}
  {A S : Finset (Fin L.m)} {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {e : Label (n+1)}

variable {ext : Fin L.m → Label (n+1)}

private theorem bridge_region {τ : ℝ} (w : Band d (L.site i).level τ)
    (r : (edgeGraph (L.lowPrefix τ)).Reachable u v) (ha : u ∈ (L.site i).P) :
    v ∈ (L.site i).P := by
  refine (L.site i).upper.absorb ha (r.mono (edgeGraph_mono ?_))
  intro f hf
  obtain ⟨a,b⟩ := mem_filter.mp (mem_filter.mp hf).1
  exact mem_filter.mpr ⟨a,b.trans_le w.2⟩


private theorem bridge_path (off : Z ∉ (L.localPlan (L.site i)).final)
    (_hU : U ∈ (L.localPlan (L.site i)).final) (hV : V ∈ (L.localPlan (L.site i)).final)
    (same : finalKey L (L.site i) U = finalKey L (L.site i) V) :
    (graph L i Z).Reachable U V := by
  have hit : V ∈ finalKey L (L.site i) U := same.symm ▸ cluster_self _ hV
  have sub : (L.localPlan (L.site i)).final ⊆ (L.step i).rest.erase Z :=
    fun W hW => mem_erase.mpr ⟨fun e => off (e ▸ hW),(L.localPlan _).after _ (L.in_plan i) hW⟩
  exact (mem_cluster.mp hit).2.mono (remaining_mono _ sub)

private theorem bridge_joined (hT : Bands.Greedy L.priorityKey T)
    {U V : Piece (n+1)} (hU : U ∈ (L.localPlan (L.site i)).final)
    (hV : V ∈ (L.localPlan (L.site i)).final)
    (same : cluster (L.site i).graph (L.localPlan (L.site i)).final U =
      cluster (L.site i).graph (L.localPlan (L.site i)).final V) :
    part L (Route.top L i) U = part L (Route.top L i) V := by
  obtain ⟨u,hu⟩ := (final_cell hU).1.nonempty
  obtain ⟨v,hv⟩ := (final_cell hV).1.nonempty
  rw [part_eq (top_band L i) (i:=i) rfl (final_cell hU).1 hu,
      part_eq (top_band L i) (i:=i) rfl (final_cell hV).1 hv]
  exact span_eq_iff.mpr (Triangle.final_prefix rfl hU hV hu hv same)

theorem bridge_own_right (hT : Bands.Greedy L.priorityKey T) (far : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (two : ¬Exceptional L i (finalKey L (L.site i)))
    (miss : ¬L.contactsAt i (L.U i) ⊆ (L.localPlan (L.site i)).final) :
    Bypass.Own L i (Route.top L i) (L.V i) Y.A := by
  obtain ⟨Z,hz,off⟩ := not_subset.mp miss
  intro C hC
  apply bridge_joined hT (mem_filter.mp hC).2 (mem_filter.mp Y.final).2
  by_contra ne
  refine two ⟨X,Y,C,mem_union_right _ hC,?_,Ne.symm ne⟩
  intro same
  exact cut_off (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
    (L.avail i).adj.ne.symm X (Bypass.left far full X) hz off hC
    (bridge_path off (mem_filter.mp X.final).2 (mem_filter.mp hC).2 same)

theorem bridge_own_left (hT : Bands.Greedy L.priorityKey T) (far : farClass L i)
    (full : (L.localPlan (L.site i)).Full) (X : L.Anchor i (L.U i) (anchorMass L i))
    (Y : L.Anchor i (L.V i) (anchorMass L i))
    (two : ¬Exceptional L i (finalKey L (L.site i)))
    (miss : ¬L.contactsAt i (L.V i) ⊆ (L.localPlan (L.site i)).final) :
    Bypass.Own L i (Route.top L i) (L.U i) X.A := by
  obtain ⟨Z,hz,off⟩ := not_subset.mp miss
  intro C hC
  apply bridge_joined hT (mem_filter.mp hC).2 (mem_filter.mp X.final).2
  by_contra ne
  refine two ⟨X,Y,C,mem_union_left _ hC,Ne.symm ne,?_⟩
  intro same
  exact cut_off (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (L.avail i).adj.ne Y (Bypass.right far full Y) hz off hC
    (bridge_path off (mem_filter.mp Y.final).2 (mem_filter.mp hC).2 same)

theorem bridge_order (full : ∀ R, (L.localPlan R).Full)
    (_hT : Bands.Greedy L.priorityKey T) (far : ∀ i ∈ A, farClass L i)
    (miss : ∀ i ∈ A, ¬Stayed L i) (ends : ∀ i ∈ A, EndsAt L i (ext i)) :
    CableOrder L T A ext 0.07204 (fun j _ => T ∩ L.lowPrefix (d.s (j+1))) := by
  refine ⟨fun j _ => inter_subset_inter Subset.rfl (Early.prefix_mono L
      (Windows.inside_band d j (le_refl (0.07204:ℝ))).le),
    fun _ _ => Subset.rfl,fun _ _ _ _ => le_refl _,?_⟩
  intro i hi
  have sep := far i hi
  obtain ⟨Z,hz,off⟩ := not_subset.mp (miss i hi)
  obtain ⟨X,Y,u,hu,v,hv,edge⟩ := ends i hi
  let H := L.lowPrefix (Route.top L i)
  let f := fun a => a ∈ (L.site i).P ∧
    ∃ D ∈ (L.localPlan (L.site i)).final, part L (Route.top L i) D = spanAt H a ∧
      (graph L i Z).Reachable X.A D
  have w := top_band L i
  have detect {C} (hC : C ∈ (L.localPlan (L.site i)).final) (a) (ha : a ∈ C) :
      f a ↔ (graph L i Z).Reachable X.A C := by
    have eq : part L (Route.top L i) C = spanAt H a :=
      part_eq w (i:=i) rfl (final_cell hC).1 ha
    refine ⟨?_,fun p => ⟨(final_cell hC).2 ha,C,hC,eq,p⟩⟩
    rintro ⟨_,D,hD,same,path⟩
    exact path.trans (bridge_path off hD hC (prefix_key w hD hC (same.trans eq.symm)))
  refine ⟨f,⟨u,v,edge,(detect (mem_filter.mp X.final).2 u hu).mpr (.refl _),?_⟩,?_,?_⟩
  · intro hv'
    exact sever_raw sep (full _) X Y hz (fun eq => off (eq ▸ (mem_filter.mp X.final).2))
      (fun eq => off (eq ▸ (mem_filter.mp Y.final).2))
      ((detect (mem_filter.mp Y.final).2 v hv).mp hv').symm
  · intro a b hab
    by_cases ne : a = b
    · exact ne ▸ Iff.rfl
    have p : (edgeGraph H).Reachable a b :=
      (edgeGraph_adj.mpr ⟨(mem_inter.mp hab).2,ne⟩).reachable
    dsimp only [f]
    rw [span_eq_iff.mpr p]
    exact and_congr_left' ⟨bridge_region w p,bridge_region w p.symm⟩
  intro j hj lt same a b eq
  obtain ⟨C,D,s,hs,t,ht,e⟩ := ends j hj
  have stab : f s ↔ f t := by
    have finC := (mem_filter.mp C.final).2
    have finD := (mem_filter.mp D.final).2
    by_cases site : L.site i = L.site j
    · rw [←site] at finC finD
      have p := across off lt site (mem_union_left _ C.final) (mem_union_right _ D.final)
      rw [detect finC s hs,detect finD t ht]
      exact ⟨fun h => h.trans p, fun h => h.trans p.symm⟩
    have dis := Bands.Region.disjoint same (Ne.symm site)
    exact iff_of_false (fun h => disjoint_left.mp dis ((final_cell finC).2 hs) h.1)
      (fun h => disjoint_left.mp dis ((final_cell finD).2 ht) h.1)
  rw [e] at eq
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact stab
  exact stab.symm

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.bridge_order
#print axioms Reservations.Manuscript.Sparse.Triangle.bridge_own_left
#print axioms Reservations.Manuscript.Sparse.Triangle.bridge_own_right
