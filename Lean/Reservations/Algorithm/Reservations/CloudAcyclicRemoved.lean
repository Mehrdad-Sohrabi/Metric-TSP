import Reservations.CloudAcyclicOutside
import Reservations.SiteHeadBoundary
import Reservations.SiteSideMiss
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Charging directions that go to a removed member uses only the part
of the cut not already used by final contacts. -/
noncomputable section
namespace Reservations.Laminar.HeadSite
open TSPGap Finset Classical RecursiveTSP Grid Bands
set_option maxHeartbeats 1600000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} (C : ChildTrees d)
  {hx : x ∈ subtourLP n} (L : d.Schedules hx)

theorem removed_contact {R : d.Region} {U : Piece n} (hu : U ∈ R.children) :
    atChild C (fun _ V => V ∈ L.removals) U +
      (∑ A ∈ (L.localPlan R).final, R.link U A) ≤ cutSum x U := by
  let q := L.localPlan R
  let E := fun e : ↥(C.tree R) => C.adj R e
  let opp := fun e => if (E e).U = U then (E e).V else (E e).U
  let T := univ.filter fun e => U ∈ (E e).endpoints ∧ opp e ∈ L.removals
  have spec (e) (he : e ∈ T) :
      ((E e).U = U ∧ (E e).V = opp e) ∨ ((E e).V = U ∧ (E e).U = opp e) := by
    have hh := (mem_filter.mp he).2.1
    by_cases h : (E e).U = U
    · exact .inl ⟨h,by simp [opp,h]⟩
    exact .inr ⟨(mem_singleton.mp ((mem_insert.mp hh).resolve_left (Ne.symm h))).symm,
      by simp [opp,h]⟩
  have ends (e) (he : e ∈ T) : (E e).endpoints = {U,opp e} := by
    unfold Adjacency.endpoints
    rcases spec e he with h|h
    · rw [h.1,h.2]
    rw [h.1,h.2,pair_comm]
  have inj : Set.InjOn opp T := by
    intro e he f hf heq
    have eq : (E e).endpoints = (E f).endpoints := by rw [ends e he,ends f hf,heq]
    exact eq_of_heq (Sigma.mk.inj (C.adj_inj eq)).2
  have sub : T.image opp ⊆ R.children \ q.final := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := mem_image.mp hv
    have hm : opp e ∈ R.children := by
      rcases spec e he with h|h
      · rw [← h.2]; exact (E e).right
      rw [← h.2]; exact (E e).left
    exact mem_sdiff.mpr ⟨hm,fun hf => (L.final_iff_not_removed hm).mp hf (mem_filter.mp he).2.2⟩
  have a : atChild C (fun _ V => V ∈ L.removals) U ≤ ∑ A ∈ R.children \ q.final, R.link U A := by
    rw [at_child C _ hu]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => R.link_nn hx _ _))
    rw [sum_image inj]
    have off (e) (_ : e ∈ univ) (hn : e ∉ T) :
        edgeCredit U (E e) (fun V => V ∈ L.removals) = 0 := by
      have uu : ¬((E e).U = U ∧ (E e).V ∈ L.removals) := by
        rintro ⟨h,u⟩
        exact hn (mem_filter.mpr ⟨mem_univ _,mem_insert.mpr (.inl h.symm),by simpa [opp,h]⟩)
      have vv : ¬((E e).V = U ∧ (E e).U ∈ L.removals) := by
        rintro ⟨h,u⟩
        have ne : (E e).U ≠ U := by rw [← h]; exact (E e).adjacent.ne
        exact hn (mem_filter.mpr ⟨mem_univ _,mem_insert_of_mem (mem_singleton.mpr h.symm),
          by simpa [opp,ne]⟩)
      rw [edgeCredit,ite_eq_right uu,ite_eq_right vv,zero_add]
    rw [← sum_subset (subset_univ T) off]
    refine sum_le_sum fun e he => ?_
    have v := (mem_filter.mp he).2.2
    have lim : volume (E e) ≤ R.link (E e).U (E e).V := min_le_right .. 
    have ne := (E e).adjacent.ne
    rw [edgeCredit]
    rcases spec e he with h|h
    · rw [ite_eq_left ⟨h.1,h.2.symm ▸ v⟩,ite_eq_right (fun h' => ne (h.1.trans h'.1.symm)),
        add_zero,← h.1,← h.2]
      exact lim
    rw [ite_eq_left (show (E e).V = U ∧ (E e).U ∈ L.removals from ⟨h.1,h.2.symm ▸ v⟩),
      ite_eq_right (fun h' => ne (h'.1.trans h.1.symm)),zero_add,← h.1,← h.2,R.link_symm]
    exact lim
  have eq := R.split hu
  rw [← sum_sdiff q.final_sub] at eq
  linarith only [a,eq,R.outer_nn hx U,R.up_nn hx hu]

end Reservations.Laminar.HeadSite

namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid
set_option maxHeartbeats 1800000

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {s : Step n}

def noSide (R : Region d) (s : Step n) (A : Piece n) : Prop :=
  ∀ B ∈ s.rest, R.graph.Adj A B → B ∈ s.C

theorem restricted (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    {A : Piece n} (ha : A ∈ s.ends) (miss : noSide R s A) :
    (∑ B ∈ s.rest, R.link A B) ≤ pairSum x A (s.C.biUnion id) := by
  refine le_trans ?_ (q.principal_links hx hs ha)
  exact (sum_subset (q.selected _ hs).toAvailable.C_sub (fun B hb hn =>
    R.link_zero (fun he => hn (miss _ hb he)))).symm.le

theorem missing_mate (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (sec : s.increase R ≠ 0) (miss : noSide R s s.V) :
    mateDifference x s + (s.trial x).b ≤ q.deficit s - q.allocated s := by
  have sel := q.selected s hs
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have ha := q.allocation_with_final hx hs
  unfold future load at ha
  rw [sum_add_distrib] at ha
  rw [deficit,ite_eq_right sec,mateDifference]
  linarith only [ha,(sel.site_terms hx).2.2,q.room hx hs hu,
    R.outer_nn hx s.U,q.prior_nn hx s s.U,q.restricted hx hs hv miss]

theorem mate_credit (hx : x ∈ subtourLP n) (hs : s ∈ q.steps)
    (sec : s.increase R ≠ 0)
    {u : ℝ} (hu : u ≤ cutSum x s.U - pairSum x s.U s.V -
      ∑ A ∈ s.rest, R.link s.U A) :
    cutSum x s.V - (∑ A ∈ q.final, R.link s.V A) ≤
      pairSum x s.U s.V + q.deficit s - u := by
  have ht := sum_le_sum_of_subset_of_nonneg (f := R.link s.U)
    (q.after _ hs) (fun _ _ _ => R.link_nn hx _ _)
  rw [deficit,ite_eq_right sec,finalMass]
  unfold load
  rw [sum_add_distrib]
  linarith only [ht,hu,((q.selected _ hs).site_terms hx).2.2]

end Reservations.Bands.Region.Schedule

namespace Reservations.Assembly
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Grid Bands.Schedules Laminar
open Bands.Region.Schedule
set_option maxHeartbeats 1600000
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : D.Schedules hx) (C : ChildTrees D)

def removedVolume (i : Fin L.m) :=
  HeadSite.atChild C (fun _ V => V ∈ L.removals) (L.V i)

theorem removedVolume_le (i : Fin L.m) (sec : (L.step i).increase (L.site i) ≠ 0) :
    removedVolume L C i ≤ (L.trial i).x + (L.localPlan (L.site i)).deficit (L.step i) := by
  let s := L.step i
  let q := L.localPlan (L.site i)
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  have a : 0 ≤ cutSum x s.U - pairSum x s.U s.V - ∑ A ∈ s.rest, (L.site i).link s.U A := by
    linarith only [q.room hx (L.in_plan i) hu,(L.site i).outer_nn hx s.U,q.prior_nn hx s s.U]
  have b := q.mate_credit hx (L.in_plan i) sec a
  rw [sub_zero] at b
  have m := HeadSite.removed_contact C L (L.removal_parent i hv)
  exact le_trans (le_sub_iff_add_le.mpr m) b

theorem removedVolume_one (i : Fin L.m) (sec : (L.step i).increase (L.site i) ≠ 0)
    (miss : MissesSide (L.site i) (L.step i)) {g : ℝ} (hvol : g ≤ removedVolume L C i)
    (hcap : g ≤ mateDifference x (L.step i) - (L.trial i).z) :
    g ≤ (L.trial i).x + (L.localPlan (L.site i)).deficit (L.step i) - (L.trial i).b := by
  let s := L.step i
  let q := L.localPlan (L.site i)
  have hu : s.U ∈ s.ends := mem_insert_self _ _
  have hv : s.V ∈ s.ends := mem_insert_of_mem (mem_singleton_self _)
  obtain ⟨A,hA,hm⟩ := miss
  rcases mem_insert.mp hA with h|h
  · subst A
    have hq := q.restricted hx (L.in_plan i) hu hm
    have a : (s.trial x).b ≤ cutSum x s.U - pairSum x s.U s.V - ∑ A ∈ s.rest, (L.site i).link s.U A :=
      sub_le_sub_left hq _
    have b := q.mate_credit hx (L.in_plan i) sec a
    have m := HeadSite.removed_contact C L (L.removal_parent i hv)
    exact hvol.trans ((le_sub_iff_add_le.mpr m).trans b)
  rw [mem_singleton.mp h] at hm
  have a := q.missing_mate hx (L.in_plan i) sec hm
  have b := (q.bounded hx (L.in_plan i)).1
  have z0 := Incidence.paperPolicy.nonneg.trans (L.valid i).2.2.2
  have x0 : 0 ≤ (L.trial i).x := pairSum_nonneg hx.1 _ _
  dsimp only [q] at a b
  unfold Bands.Schedules.trial at hcap z0 x0 ⊢
  linarith only [a,b,hcap,z0,x0]

end Reservations.Assembly
#print axioms Reservations.Assembly.removedVolume_one
