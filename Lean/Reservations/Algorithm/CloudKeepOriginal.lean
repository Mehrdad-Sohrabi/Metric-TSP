import CloudKeepCredit
import CloudKeepPortions
import CloudFlexOriginal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Constructing the original links and the bidirectional support table -/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar Laminar.HeadTripod RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SmallCut HeadSite HeadSite.Access MetricTSP
set_option maxHeartbeats 950000
set_option maxRecDepth 6500

def paidLinks (v : Vectors) (P : List PaidRow) : List Link := P.map (materialize v)

def amountsOf (J : List Link) : Volumes := (oriented J).map fun v => (v.1,originalMass v)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d}
    {cs xs : List ℚ} {P : List PaidRow} {J : List Link}

def DescribesPaid (C : ChildTrees d) (P : List PaidRow) : Prop :=
  ∃ (I : List (LinkId C)) (f : LinkId C → PaidRow), I.Nodup ∧ I.toFinset = univ ∧
    P = I.map f ∧ ∀ j, Faces (paidAdj C j) (f j)

theorem DescribesPaid.originals (h : DescribesPaid C P)
    (hc : edgeVec n cs = c) (hx : edgeVec n xs = x) :
    OriginalsEither C (paidLinks (n,cs,xs) P) := by
  obtain ⟨I,f,hi,ha,rfl,hf⟩ := h
  rw [paidLinks,List.map_map]
  refine ⟨I,_,hi,ha,rfl,?_⟩
  intro j
  have hm := materialize_spec (hf j) hc hx
  rcases (hf j).2 with ⟨u,v⟩ | ⟨v,u⟩
  · exact Or.inl ⟨u,v,hm⟩
  · exact Or.inr ⟨u,v,hm⟩

theorem Originals.volumes (h : Originals C J) : ListsVolumes C (amountsOf J) := by
  obtain ⟨I,f,hi,hall,rfl,hf⟩ := h
  have hi' : (I ×ˢ [false,true]).Nodup := hi.product (by simp)
  have ha : (I ×ˢ [false,true]).toFinset = univ := by
    ext ⟨j,b⟩
    have h : j ∈ I := List.mem_toFinset.mp (by rw [hall]; exact mem_univ _)
    cases b <;> simp [h]
  rw [amountsOf,oriented_map,List.map_map]
  refine ⟨_,_,hi',ha,rfl,?_⟩
  rintro ⟨j,b⟩
  cases b
  · exact ⟨(hf j).left,(hf j).right,(hf j).volume⟩
  · exact ⟨(hf j).right,(hf j).left,(hf j).volume⟩

theorem OriginalsEither.volumes (h : OriginalsEither C J) : ListsVolumes C (amountsOf J) := by
  obtain ⟨J',hc,he⟩ := h.direct
  obtain ⟨I,f,hi,hfull,e,hf⟩ := hc.volumes
  have hp : Relation.Comp (· = List.map f ·) List.Perm (amountsOf J) I := by
    rw [List.eq_map_comp_perm]
    change (amountsOf J).Perm (I.map f)
    rw [← e]
    exact he.map (fun v => (v.1,originalMass v))
  obtain ⟨I',e',hp⟩ := hp
  refine ⟨I',f,hp.nodup_iff.mpr hi,?_,e',hf⟩
  ext i
  rw [List.mem_toFinset,hp.mem_iff,← List.mem_toFinset,hfull]

end
end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.DescribesPaid.originals
#print axioms Reservations.Paper.Flex.OriginalsEither.volumes
