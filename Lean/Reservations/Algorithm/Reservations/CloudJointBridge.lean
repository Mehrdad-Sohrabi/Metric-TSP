import Reservations.CloudJointTriangles
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The non-final contacts separate entire classes of the final
partition. At an earlier pair we can always route its final contacts
within its original principal class if a member of that pair was the
separating child. This gives a second way to spend the increase fees. -/
noncomputable section
namespace Reservations.Manuscript.Sparse
open Finset Classical
section
variable {ι α : Type} [LinearOrder ι] [DecidableEq α]
  {S : Finset ι} {V : Finset α} {parts : ι → Finset α}

def Opens (S : Finset ι) (parts : ι → Finset α) (i : ι) : Prop :=
  ∃ f : α → Prop, (∃ a ∈ parts i, f a) ∧ (∃ b ∈ parts i, ¬f b) ∧
    ∀ j ∈ S, j < i → ∀ a ∈ parts j, ∀ b ∈ parts j, (f a ↔ f b)

theorem opens_count (sub : ∀ i ∈ S, parts i ⊆ V) :
    (S.filter (Opens S parts)).card ≤ V.card - 1 := by
  let K := S.filter (Opens S parts)
  let lift := fun i => insert none ((parts i).image some)
  have h : Divides K lift := by
    intro i hi
    obtain ⟨f,⟨a,ha,yes⟩,⟨b,hb,no⟩,prior⟩ := (mem_filter.mp hi).2
    refine ⟨none,mem_insert_self ..,(fun x => Option.elim x False f),
      ⟨some a,mem_insert_of_mem (mem_image_of_mem some ha),by simp,yes⟩,
      ⟨some b,mem_insert_of_mem (mem_image_of_mem some hb),by simp,no⟩,?_⟩
    intro j hj lt x hx nx y hy ny
    obtain ⟨u,hu,rfl⟩ := mem_image.mp ((mem_insert.mp hx).resolve_left nx)
    obtain ⟨v,hv,rfl⟩ := mem_image.mp ((mem_insert.mp hy).resolve_left ny)
    exact prior j (mem_filter.mp hj).1 lt u hu v hv
  have incl : ∀ i ∈ K, lift i ⊆ insert none (V.image some) :=
    fun i hi => insert_subset_insert none (image_mono some (sub i (mem_filter.mp hi).1))
  change K.card ≤ _
  rcases K.eq_empty_or_nonempty with emp|ne
  · simp [emp]
  have n := exceptional_count h incl ne
  rw [card_insert_of_notMem (by simp),card_image_of_injective _ (show Function.Injective (@some α) from fun _ _ h => Option.some.inj h)] at n
  omega

end

namespace Triangle
open TSPGap RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Assembly Discount.Cutoff Bands.Residual RecursiveTSP.Price.Exposure
set_option maxHeartbeats 1500000
set_option maxRecDepth 9600
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {R : d.Region} {i j : Fin L.m} {U V Y Z : Piece (n+1)}
  {S : Finset (Fin L.m)}

def raw (L : d.Schedules hx) (i : Fin L.m) :=
  L.contactsAt i (L.U i) ∪ L.contactsAt i (L.V i)

def Stayed (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  raw L i ⊆ (L.localPlan (L.site i)).final

def classes (L : d.Schedules hx) (R : d.Region) (i : Fin L.m) :=
  (contacts L i).image (finalKey L R)

def Repeated (L : d.Schedules hx) (R : d.Region) (S : Finset (Fin L.m)) :=
  S.filter fun i => ¬Opens S (classes L R) i

theorem sever_raw (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i)) (Y : L.Anchor i (L.V i) (anchorMass L i))
    (hz : Z ∈ raw L i) (nx : X.A ≠ Z) (ny : Y.A ≠ Z) :
    ¬ (graph L i Z).Reachable Y.A X.A := by
  intro path
  have hu : L.U i ∈ (L.step i).ends := mem_insert_self ..
  have hv : L.V i ∈ (L.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  have z : Z ∈ (L.step i).rest := by
    rcases mem_union.mp hz with h|h <;> exact (L.avail i).C_sub (mem_filter.mp h).1
  rcases mem_union.mp hz with hc|hc
  · let G := ((L.step i).live.erase (L.U i)).erase Z
    have v : L.V i ∈ G := mem_erase.mpr ⟨(end_separate hv z).1,mem_erase.mpr
      ⟨(L.avail i).adj.ne.symm,(L.avail i).right⟩⟩
    have y : Y.A ∈ (L.step i).rest.erase Z := mem_erase.mpr
      ⟨ny,(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp Y.final).2⟩
    have first : (remaining (L.site i).graph G).Adj (L.V i) Y.A :=
      ⟨(mem_filter.mp (mem_filter.mp Y.final).1).2,v,avoid Z hu y⟩
    exact Bypass.left far full X Z hc
      (first.reachable.trans (path.mono (remaining_mono _ (avoid Z hu))))
  let G := ((L.step i).live.erase (L.V i)).erase Z
  have u : L.U i ∈ G := mem_erase.mpr ⟨(end_separate hu z).1,mem_erase.mpr
    ⟨(L.avail i).adj.ne,(L.avail i).left⟩⟩
  have a : X.A ∈ (L.step i).rest.erase Z := mem_erase.mpr
    ⟨nx,(L.localPlan _).after _ (L.in_plan i) (mem_filter.mp X.final).2⟩
  have first : (remaining (L.site i).graph G).Adj (L.U i) X.A :=
    ⟨(mem_filter.mp (mem_filter.mp X.final).1).2,u,avoid Z hv a⟩
  exact Bypass.right far full Y Z hc
    (first.reachable.trans (path.symm.mono (remaining_mono _ (avoid Z hv))))

theorem earlier_off (hz : Z ∉ (L.step j).ends) (lt : j < i) (region : L.site i = L.site j)
    (hu : U ∈ contacts L j) (nu : U ≠ Z) :
    (graph L i Z).Reachable (L.U j) U := by
  have bz : (L.step j).live ⊆ (L.step i).rest := by
    rcases L.decided_of_lt lt with a|⟨_,ne⟩|⟨_,z⟩
    · rw [region] at a
      exact (lt_irrefl _ a).elim
    · exact (ne region).elim
    exact z
  have step {A} (a : A ∈ (L.step j).ends) : A ∈ (L.step i).rest.erase Z :=
    mem_erase.mpr ⟨fun eq => hz (eq ▸ a),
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

theorem across (hz : Z ∉ (L.localPlan (L.site i)).final) (lt : j < i)
    (region : L.site i = L.site j) (hu : U ∈ contacts L j) (hv : V ∈ contacts L j) :
    (graph L i Z).Reachable U V := by
  rw [region] at hz
  by_cases off : Z ∉ (L.step j).ends
  · exact (earlier_off off lt region hu (fun e => hz (e ▸ stays hu))).symm.trans
      (earlier_off off lt region hv (fun e => hz (e ▸ stays hv)))
  have bz : (L.step j).live ⊆ (L.step i).rest := by
    rcases L.decided_of_lt lt with a|⟨_,ne⟩|⟨_,z⟩
    · rw [region] at a
      exact (lt_irrefl _ a).elim
    · exact (ne region).elim
    exact z
  have sub : (L.step j).rest ⊆ (L.step i).rest.erase Z := by
    intro D hD
    exact mem_erase.mpr ⟨(end_separate (not_not.mp off) hD).1.symm,bz ((L.step j).rest_sub hD)⟩
  have hC {D} (hD : D ∈ contacts L j) : D ∈ (L.step j).C := by
    rcases mem_union.mp hD with h|h <;> exact (mem_filter.mp (mem_filter.mp h).1).1
  have mem : V ∈ cluster (L.site j).graph (L.step j).rest U := by
    rw [← Bands.Region.Step.cluster_at (L.avail j).principal (hC hu)]
    exact hC hv
  unfold graph
  rw [region]
  exact (mem_cluster.mp mem).2.mono (remaining_mono _ sub)

theorem repeated_stayed (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (reg : ∀ j ∈ S, L.site j = R) (hi : i ∈ Repeated L R S) : Stayed L i := by
  obtain ⟨mem,closed⟩ := mem_filter.mp hi
  intro Z hz
  by_contra off
  apply closed
  let X : L.Anchor i (L.U i) (anchorMass L i) := chooseAnchor far full (mem_insert_self ..)
  let Y : L.Anchor i (L.V i) (anchorMass L i) :=
    chooseAnchor far full (mem_insert_of_mem (mem_singleton_self _))
  let f := fun Q : Finset (Piece (n+1)) => ∃ A ∈ Q, (graph L i Z).Reachable Y.A A
  have eq := reg i mem
  have detect {A} (hA : A ∈ (L.localPlan (L.site i)).final) :
      f (finalKey L R A) ↔ (graph L i Z).Reachable Y.A A := by
    rw [← eq]
    refine ⟨?_,fun h => ⟨A,cluster_self _ hA,h⟩⟩
    rintro ⟨B,hB,path⟩
    have sub : (L.localPlan (L.site i)).final ⊆ (L.step i).rest.erase Z :=
      fun D hD => mem_erase.mpr ⟨fun e => off (e ▸ hD),(L.localPlan _).after _ (L.in_plan i) hD⟩
    exact path.trans ((mem_cluster.mp hB).2.symm.mono (remaining_mono _ sub))
  have hx := (mem_filter.mp X.final).2
  have hy := (mem_filter.mp Y.final).2
  refine ⟨f,⟨_,mem_image_of_mem (finalKey L R) (mem_union_right _ Y.final),
      (detect hy).mpr (.refl _)⟩,
    ⟨_,mem_image_of_mem (finalKey L R) (mem_union_left _ X.final),fun h =>
      sever_raw far full X Y hz (fun e => off (e ▸ hx)) (fun e => off (e ▸ hy)) ((detect hx).mp h)⟩,?_⟩
  intro j hj lt a ha b hb
  obtain ⟨A,hA,rfl⟩ := mem_image.mp ha
  obtain ⟨B,hB,rfl⟩ := mem_image.mp hb
  have r := eq.trans (reg j hj).symm
  have st {D} (h : D ∈ contacts L j) : D ∈ (L.localPlan (L.site i)).final := by
    rw [r]
    exact stays h
  have path := across off lt r hA hB
  rw [detect (st hA),detect (st hB)]
  exact ⟨fun h => h.trans path,fun h => h.trans path.symm⟩

end Triangle
end Reservations.Manuscript.Sparse
#print axioms Reservations.Manuscript.Sparse.Triangle.repeated_stayed
