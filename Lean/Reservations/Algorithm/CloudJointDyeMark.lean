import CloudJointDyeKey
import CloudJointDyes
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # The computed name lists admit a global family of marked cuts -/
noncomputable section
namespace Reservations.Paper.Cable.Coloring
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
open Route Manuscript.Sparse Manuscript.Sparse.Triangle Manuscript.Sparse.Shore
set_option maxHeartbeats 1950000
set_option maxRecDepth 9100
variable {n : ℕ} {c x' : Vec (n+1)} {d : Bands c x'} {hx : x' ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i j : Fin L.m} {U V : Piece (n+1)} {S : Finset (Fin L.m)}
  {T : Labels (n+1)} {W : Realized L T} {pay : Fin L.m → ℝ}
  {u v : Fin (n+1)} {code : ℤ ↪ ℕ} {a : Fin L.m → Entry} {t : Entry}

structure EntryAt (L : d.Schedules hx) (T : Labels (n+1)) (code : ℤ ↪ ℕ)
    (i : Fin L.m) (t : Entry) : Prop where
  rank : t.1 = i.val
  left : ∀ X : L.Anchor i (L.U i) (anchorMass L i),
    t.2.1 = token L code i (part L (Early.base L i) X.A)
  right : ∀ Y : L.Anchor i (L.V i) (anchorMass L i),
    t.2.2.1 = token L code i (part L (Early.base L i) Y.A)
  traced : t.2.2.2.toFinset = allNames L T code i

theorem marked_row (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (P : Reservations.Manuscript.Sparse.Prices W pay) (sub : S ⊆ distant L pay univ)
    (hi : i ∈ S) (entry : EntryAt L T code i t) :
    t.2.1 ∈ allNames L T code i ∧ t.2.2.1 ∈ allNames L T code i ∧
    ∃ z, ∃ f : Key → Prop, t.2.1 ≠ z ∧ t.2.2.1 ≠ z ∧ f t.2.1 ∧ ¬f t.2.2.1 ∧
      ∀ j ∈ S, j < i → ∀ a ∈ allNames L T code j, a ≠ z →
        ∀ b ∈ allNames L T code j, b ≠ z → (f a ↔ f b) := by
  let A := S.filter fun j => L.site j = L.site i
  have reg (j) (hj : j ∈ A) := (mem_filter.mp hj).2
  have h := sub hi
  obtain ⟨fragment,X,Y,_⟩ := mem_filter.mp h
  have far := (P.pending _ (rows_pos (R:=L.site i) (mem_filter.mpr ⟨h,rfl⟩))).2.2.1
  obtain ⟨z,f,nx,ny,lit,dark,mono⟩ := spine_shade hT full far reg
    (mem_filter.mpr ⟨hi,rfl⟩) X Y (obstruction hc hT full P fragment X Y).2
  let g := fun k => ∃ u ∈ (L.site i).P, names L code i u = k ∧ f (localColor L i u)
  have same (u) (hu : u ∈ (L.site i).P) :
      g (names L code i u) ↔ f (localColor L i u) := by
    refine ⟨?_,fun h => ⟨u,hu,rfl,h⟩⟩
    rintro ⟨v,hv,e,hv'⟩
    rwa [←(identical hv hu e).2]
  have center {K} (hk : K ∈ contacts L i) :
      ∃ w ∈ traced L T i, part L (Early.base L i) K = localColor L i w := by
    have a := CutTree.tip_mem (stays hk)
    exact ⟨_,traced_contact hk a,
      part_eq (Early.base_band L i) (i:=i) rfl (final_cell (stays hk)).1 a⟩
  obtain ⟨r,mr,er⟩ := center (mem_union_left _ X.final)
  obtain ⟨s,ms,es⟩ := center (mem_union_right _ Y.final)
  rw [entry.left X,entry.right Y,er,es]
  refine ⟨mem_image_of_mem _ mr,mem_image_of_mem _ ms,token L code i z,g,
    fun e => nx (er.trans (identify (code:=code) e)),
    fun e => ny (es.trans (identify (code:=code) e)),?_,?_,?_⟩
  · exact (same _ (traced_region mr)).mpr (er ▸ lit)
  · intro q
    apply dark
    rw [es]
    exact (same _ (traced_region ms)).mp q
  intro j hj lt x hx nx' y hy ny'
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  by_cases eq : L.site j = L.site i
  · have loc : j ∈ A := mem_filter.mpr ⟨hj,eq⟩
    have ru := traced_region hu
    have rv := traced_region hv
    rw [eq] at ru rv
    obtain ⟨tk,ct⟩ := token_const (code:=code) (congrArg Bands.Region.level eq)
    have nm (u) : names L code j u = names L code i u := by rw [names,names,tk,ct]
    rw [nm,nm,same _ ru,same _ rv]
    rw [nm] at nx' ny'
    exact mono j loc lt _ (mem_image_of_mem _ hu)
      (fun e => nx' (congrArg (token L code i) e)) _ (mem_image_of_mem _ hv)
      (fun e => ny' (congrArg (token L code i) e))
  have no (w) (hw : w ∈ traced L T j) : ¬g (names L code j w) := by
    rintro ⟨u,hu,e,_⟩
    exact eq (identical (traced_region hw) hu e.symm).1
  exact iff_of_false (no _ hu) (no _ hv)

theorem table_marked (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (full : ∀ R, (L.localPlan R).Full)
    (P : Reservations.Manuscript.Sparse.Prices W pay) (sub : S ⊆ distant L pay univ)
    (data : ∀ i ∈ S, EntryAt L T code i (a i)) :
    MarkedCuts S (fun i => (a i).2.2.2.toFinset)
      (fun i => (a i).2.1) (fun i => (a i).2.2.1) := by
  intro i hi
  obtain ⟨l,r,z,f,nx,ny,lit,dark,mono⟩ := marked_row hc hT full P sub hi (data i hi)
  dsimp only
  rw [(data i hi).traced]
  refine ⟨l,r,z,f,nx,ny,lit,dark,?_⟩
  intro j hj
  rw [(data j hj).traced]
  exact mono j hj

theorem free_paths (data : ∀ i ∈ S, EntryAt L T code i (a i))
    (h : FreeCuts S (fun i => (a i).2.2.2.toFinset)
      (fun i => (a i).2.1) (fun i => (a i).2.2.1)) : PathCuts L T S := by
  intro i hi
  obtain ⟨f,p,q,mono⟩ := h i hi
  refine ⟨fun A => f (token L code i A),?_,?_⟩
  · intro X Y
    dsimp only
    rw [←(data i hi).left X,←(data i hi).right Y]
    exact ⟨p,q⟩
  intro j hj lt eq u hu v hv
  obtain ⟨tk,ct⟩ := token_const (code:=code) (congrArg Bands.Region.level eq)
  change f (token L code i (localColor L i u)) ↔ f (token L code i (localColor L i v))
  rw [tk,ct]
  have mem (w) (hw : w ∈ traced L T j) : names L code j w ∈ (a j).2.2.2.toFinset := by
    rw [(data j hj).traced]
    exact mem_image_of_mem _ hw
  exact mono j hj lt _ (mem _ hu) _ (mem _ hv)

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.table_marked
#print axioms Reservations.Paper.Cable.Coloring.free_paths
