import Reservations.CloudJointTriples
import Reservations.SpokeAdvanceBypassPieces
import Reservations.PairResidual
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! §12.5. Delete the mandatory contact rather than contracting triangles.
The proof applies to the final components and to any intermediate
partition whose classes are connected by final paths. -/
noncomputable section
namespace Reservations.Manuscript.Sparse.Triangle
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1100000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V Y Z : Piece (n+1)}
  {α : Type} [DecidableEq α] {key : Piece (n+1) → α} {S : Finset (Fin L.m)}

def contacts (L : d.Schedules hx) (i : Fin L.m) :=
  L.finalContactsAt i (L.U i) ∪ L.finalContactsAt i (L.V i)

theorem stays (hz : Z ∈ contacts L i) : Z ∈ (L.localPlan (L.site i)).final := by
  rcases mem_union.mp hz with h|h <;> exact (mem_filter.mp h).2

def graph (L : d.Schedules hx) (i : Fin L.m) (Z : Piece (n+1)) :=
  remaining (L.site i).graph ((L.step i).rest.erase Z)

theorem avoid (Z : Piece (n+1)) (hu : U ∈ (L.step i).ends) :
    (L.step i).rest.erase Z ⊆ ((L.step i).live.erase U).erase Z := by
  intro V hV
  obtain ⟨n,v⟩ := mem_erase.mp hV
  exact mem_erase.mpr ⟨n,mem_erase.mpr ⟨(end_separate hu v).1.symm,(L.step i).rest_sub v⟩⟩

theorem sever (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (hz : Z ∈ contacts L i) (nx : X.A ≠ Z) (ny : Y.A ≠ Z) :
    ¬ (graph L i Z).Reachable Y.A X.A := by
  intro path
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have z := (L.localPlan _).after _ (L.in_plan i) (stays hz)
  rcases mem_union.mp hz with hc|hc
  · let G := ((L.step i).live.erase (L.U i)).erase Z
    have v : L.V i ∈ G := mem_erase.mpr ⟨(end_separate hv z).1,mem_erase.mpr
      ⟨(L.avail i).adj.ne.symm,(L.avail i).right⟩⟩
    have y : Y.A ∈ (L.step i).rest.erase Z := mem_erase.mpr
      ⟨ny,(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp Y.final).2⟩
    have first : (remaining (L.site i).graph G).Adj (L.V i) Y.A :=
      ⟨(mem_filter.mp (mem_filter.mp Y.final).1).2,v,avoid Z hu y⟩
    exact Bypass.left far full X Z (L.final_sub _ _ hc)
      (first.reachable.trans (path.mono (remaining_mono _ (avoid Z hu))))
  let G := ((L.step i).live.erase (L.V i)).erase Z
  have u : L.U i ∈ G := mem_erase.mpr ⟨(end_separate hu z).1,mem_erase.mpr
    ⟨(L.avail i).adj.ne,(L.avail i).left⟩⟩
  have a : X.A ∈ (L.step i).rest.erase Z := mem_erase.mpr
    ⟨nx,(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp X.final).2⟩
  have first : (remaining (L.site i).graph G).Adj (L.U i) X.A :=
    ⟨(mem_filter.mp (mem_filter.mp X.final).1).2,u,avoid Z hv a⟩
  exact Bypass.right far full Y Z (L.final_sub _ _ hc)
    (first.reachable.trans (path.symm.mono (remaining_mono _ (avoid Z hv))))

theorem earlier (hz : Z ∈ contacts L i) (lt : j < i) (region : L.site i = L.site j)
    (hu : U ∈ contacts L j) (nu : U ≠ Z) :
    (graph L i Z).Reachable (L.U j) U := by
  have bz : (L.step j).live ⊆ (L.step i).rest := by
    rcases L.decided_of_lt lt with a|⟨_,ne⟩|⟨_,z⟩
    · rw [region] at a
      exact (lt_irrefl _ a).elim
    · exact (ne region).elim
    exact z
  have step {A} (a : A ∈ (L.step j).ends) : A ∈ (L.step i).rest.erase Z :=
    mem_erase.mpr ⟨fun eq => final_away (stays hz) j (eq ▸ a),
      bz (Bands.Region.Step.ends_sub (L.avail j) a)⟩
  have u := step (show L.U j ∈ (L.step j).ends from mem_insert_self ..)
  have v := step (show L.V j ∈ (L.step j).ends from mem_insert_of_mem (mem_singleton_self _))
  have a : U ∈ (L.step i).rest.erase Z :=
    mem_erase.mpr ⟨nu,bz ((L.step j).rest_sub ((L.localPlan _).after _ (L.in_plan j) (stays hu)))⟩
  rcases mem_union.mp hu with hx|hy
  · have e : (graph L i Z).Adj (L.U j) U := by
      refine ⟨?_,u,a⟩
      rw [region]
      exact (mem_filter.mp (mem_filter.mp hx).1).2
    exact e.reachable
  have e : (graph L i Z).Adj (L.V j) U := by
    refine ⟨?_,v,a⟩
    rw [region]
    exact (mem_filter.mp (mem_filter.mp hy).1).2
  have r : (graph L i Z).Adj (L.U j) (L.V j) := by
    refine ⟨?_,u,v⟩
    rw [region]
    exact (L.avail j).adj
  exact r.reachable.trans e.reachable

def Connected (L : d.Schedules hx) (i : Fin L.m) (key : Piece (n+1) → α) : Prop :=
  ∀ U ∈ (L.localPlan (L.site i)).final, ∀ V ∈ (L.localPlan (L.site i)).final,
    key U = key V → ∀ Z, key U ≠ key Z → (graph L i Z).Reachable U V

def Exceptional (L : d.Schedules hx) (i : Fin L.m) (key : Piece (n+1) → α) : Prop :=
  ∃ (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i)),
    ∃ Z ∈ contacts L i, key X.A ≠ key Z ∧ key Y.A ≠ key Z

theorem colors (full : ∀ R, (L.localPlan R).Full)
    (reg : ∀ i ∈ S, L.site i = R) (far : ∀ i ∈ S, farClass L i)
    (glue : ∀ i ∈ S, Connected L i key) (third : ∀ i ∈ S, Exceptional L i key) :
    Divides S (fun i => (contacts L i).image key) := by
  intro i hi
  obtain ⟨X,Y,Z,hz,nx,ny⟩ := third i hi
  let shade := fun k => ∃ U ∈ (L.localPlan (L.site i)).final, key U = k ∧
    (graph L i Z).Reachable Y.A U
  have detect (A) (a : A ∈ (L.localPlan (L.site i)).final) (ne : key A ≠ key Z) :
      shade (key A) ↔ (graph L i Z).Reachable Y.A A := by
    refine ⟨?_,fun h => ⟨A,a,rfl,h⟩⟩
    rintro ⟨B,b,eq,path⟩
    exact path.trans (glue i hi B b A a eq Z (fun same => ne (eq.symm.trans same)))
  refine ⟨key Z,mem_image_of_mem _ hz,shade,⟨key Y.A,mem_image_of_mem _
    (mem_union_right _ Y.final),ny,Y.A,(mem_filter.mp Y.final).2,rfl,.refl _⟩,
    ⟨key X.A,mem_image_of_mem _ (mem_union_left _ X.final),nx,?_⟩,?_⟩
  · intro h
    exact sever (far i hi) (full _) X Y hz (fun e => nx (congrArg key e))
      (fun e => ny (congrArg key e)) ((detect X.A (mem_filter.mp X.final).2 nx).mp h)
  intro j hj lt a ha na b hb nb
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
  have eq := (reg i hi).trans (reg j hj).symm
  have F {C} (h : C ∈ contacts L j) : C ∈ (L.localPlan (L.site i)).final := by
    rw [eq]
    exact stays h
  have p := earlier hz lt eq hA (fun e => na (congrArg key e))
  have q := earlier hz lt eq hB (fun e => nb (congrArg key e))
  rw [detect A (F hA) na,detect B (F hB) nb]
  exact ⟨fun h => h.trans (p.symm.trans q),fun h => h.trans (q.symm.trans p)⟩

def finalKey (L : d.Schedules hx) (R : d.Region) :=
  cluster R.graph (L.localPlan R).final

theorem final_connected (L : d.Schedules hx) (i : Fin L.m) :
    Connected L i (finalKey L (L.site i)) := by
  intro U hU V hV same Z outside
  let F := (L.localPlan (L.site i)).final
  let G := (L.site i).graph
  change cluster G F U = cluster G F V at same
  have hv : V ∈ cluster G F U := same.symm ▸ cluster_self _ hV
  have avoid (A) (ha : A ∈ cluster G F U) : A ∈ (L.step i).rest.erase Z := by
    refine mem_erase.mpr ⟨?_,(L.localPlan _).after _ (L.in_plan i) (mem_cluster.mp ha).1⟩
    rintro rfl
    exact outside (cluster_eq ha)
  have out := Bands.propagate_reachable (mem_cluster.mp hv).2
    (fun A => A ∈ cluster G F U ∧ (graph L i Z).Reachable U A)
    ⟨cluster_self _ hU,.refl _⟩
  refine (out ?_).2
  intro A B ready run
  have hb := mem_cluster.mpr ⟨run.2.2,(mem_cluster.mp ready.1).2.trans run.reachable⟩
  have step : (graph L i Z).Adj A B := ⟨run.1,avoid _ ready.1,avoid _ hb⟩
  exact ⟨hb,ready.2.trans step.reachable⟩

theorem final_count (full : ∀ R, (L.localPlan R).Full)
    (reg : ∀ i ∈ S, L.site i = R) (far : ∀ i ∈ S, farClass L i)
    (third : ∀ i ∈ S, Exceptional L i (finalKey L R)) (ne : S.Nonempty) :
    S.card + 2 ≤ (L.localPlan R).pieces.card := by
  have glue : ∀ i ∈ S, Connected L i (finalKey L R) := by
    intro i hi
    rw [← reg i hi]
    exact final_connected L i
  refine exceptional_count (colors full reg far glue third) ?_ ne
  intro i hi k hk
  obtain ⟨U,hu,rfl⟩ := mem_image.mp hk
  have h := stays hu
  rw [reg i hi] at h
  exact mem_image_of_mem _ h

end Reservations.Manuscript.Sparse.Triangle
#print axioms Reservations.Manuscript.Sparse.Triangle.colors
#print axioms Reservations.Manuscript.Sparse.Triangle.final_count
