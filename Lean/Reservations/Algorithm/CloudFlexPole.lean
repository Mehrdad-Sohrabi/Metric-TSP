import CloudFlexTree
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Selecting the first edge from either pole

At two poles, retain precisely the oriented edges that start at one
pole and separate it from the other pole. At any other pole count,
the special pole test is disabled, so every orientation can be used.
-/
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SimpleGraph SmallCut
set_option maxHeartbeats 1000000

def equalCity (n : ℕ) (U V : Cell) := contained n U V && contained n V U

def selected (n : ℕ) (H : Tree) (L : Cells) (t : Split) :=
  L.length != 2 ||
    (!((L.filter (equalCity n (H.1.getD t.1.1 []))).isEmpty) &&
     !((L.filter fun q => contained n q t.2.2).isEmpty))

def options (n : ℕ) (H : Tree) (L : Cells) :=
  (cuts H).filter (selected n H L)

def bundle (n : ℕ) (H : Tree) (L : Cells) (X : List Signal) : List Data :=
  (options n H L).map fun t => (X,cuts H,t)

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {C : ChildTrees d} {R : d.Region}
    {H : Tree} {L : Cells} {B : Finset (Fin R.children.card)} {t : Split}

structure Poles (R : d.Region) (B : Finset (Fin R.children.card)) (L : Cells) : Prop where
  count : L.length = B.card
  listed : ∀ q ∈ L, ∃ i ∈ B, members n q = R.kid i
  complete : ∀ i ∈ B, ∃ q ∈ L, members n q = R.kid i

def OnPath (C : ChildTrees d) (R : d.Region) (B : Finset (Fin R.children.card))
    (a b : Fin R.children.card) : Prop :=
  B.card = 2 → ∃ w, a ≠ w ∧ B = {a,w} ∧
    ((edgeGraph (C.tree R)).deleteEdges {s(a,b)}).Reachable b w

lemma equalCity_iff (n : ℕ) (U V : Cell) :
    equalCity n U V = true ↔ members n U = members n V := by
  rw [equalCity,Bool.and_eq_true,contained_iff,contained_iff]
  exact ⟨fun h => Subset.antisymm h.1 h.2,fun h => ⟨h.le,h.ge⟩⟩

lemma opposite_iff (C : ChildTrees d) (R : d.Region) (a b w : Fin R.children.card) :
    R.kid w ⊆ regionSide C R b a ↔
      ((edgeGraph (C.tree R)).deleteEdges {s(a,b)}).Reachable b w := by
  rw [regionSide,← deleteEdges_swap (C.tree R) a b,← mem_splitSide]
  constructor
  · intro h
    obtain ⟨v,hv⟩ := (R.mem_children.mp (R.kid_mem w)).1.nonempty
    obtain ⟨i,hi,hvi⟩ := mem_biUnion.mp (h hv)
    by_cases e : i = w
    · exact e ▸ hi
    exact (disjoint_left.mp (HeadTripod.child_separation R i w e) hvi hv).elim
  exact fun h v hv => mem_biUnion.mpr ⟨w,h,hv⟩

theorem selected_iff (h : TreeFor C R H) (hp : Poles R B L)
    {a b : Fin R.children.card} {he : s(a,b) ∈ C.tree R} {hne : a ≠ b}
    (ht : CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ t) :
    selected n H L t = true ↔ OnPath C R B a b := by
  have h1 : t.1.1 = a.val := congrArg Prod.fst ht.indices
  have h2 : members n t.2.2 = regionSide C R b a := ht.right
  have someEntry (f : Cell → Bool) :
      (!(L.filter f).isEmpty) = true ↔ ∃ q ∈ L, f q = true := by
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
    simp
  simp only [selected,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,hp.count,
    someEntry,equalCity_iff,contained_iff,h1,h.labels,h2,OnPath]
  constructor
  · rintro (hnot | ⟨⟨p,hp',hs⟩,⟨q,hq',ht⟩⟩) hc
    · exact (hnot hc).elim
    obtain ⟨i,hi,hi'⟩ := hp.listed p hp'
    have ha : a ∈ B := (R.kid_inj (hs.trans hi')).symm ▸ hi
    obtain ⟨w,hw,hw'⟩ := hp.listed q hq'
    rw [hw'] at ht
    have hn : a ≠ w := by
      rintro rfl
      obtain ⟨v,hv⟩ := (R.mem_children.mp (R.kid_mem a)).1.nonempty
      have hl : v ∈ regionSide C R a b :=
        mem_biUnion.mpr ⟨a,self_mem_splitSide _ _ _,hv⟩
      exact disjoint_left.mp (regionSide_disjoint C R he hne) hl (ht hv)
    have hcard : B = {a,w} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · exact insert_subset ha (singleton_subset_iff.mpr hw)
      · simp [hc,hn]
    exact ⟨w,hn,hcard,(opposite_iff C R a b w).mp ht⟩
  · intro hpath
    by_cases hc : B.card = 2
    · obtain ⟨w,_,heq,hreach⟩ := hpath hc
      obtain ⟨p,hp',hs⟩ := hp.complete a (by simp [heq])
      obtain ⟨q,hq',ht⟩ := hp.complete w (by simp [heq])
      exact .inr ⟨⟨p,hp',hs.symm⟩,q,hq',ht.symm ▸ (opposite_iff C R a b w).mpr hreach⟩
    · exact .inl hc

theorem options_spec (h : TreeFor C R H) (hp : Poles R B L) :
    (∀ t ∈ options n H L,
      ∃ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
        CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ t ∧ OnPath C R B a b) ∧
    (∀ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
      OnPath C R B a b → ∃ t ∈ options n H L, CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ t) := by
  constructor
  · intro t ht
    obtain ⟨hmem,hs⟩ := List.mem_filter.mp ht
    obtain ⟨⟨R',eq,a,b,he,hne⟩,hc⟩ := (cuts_spec h).1 t hmem
    have e : R' = R := Bands.Region.P_injective eq
    subst R'
    exact ⟨a,b,he,hne,hc,(selected_iff h hp hc).mp hs⟩
  · intro a b he hne hsel
    obtain ⟨u,hu,hu'⟩ := (cuts_spec h).2 ⟨R,rfl,a,b,he,hne⟩
    exact ⟨u,List.mem_filter.mpr ⟨hu,(selected_iff h hp hu').mpr hsel⟩,hu'⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.options_spec
