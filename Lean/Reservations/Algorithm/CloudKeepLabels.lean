import CloudFlexPole
import Reservations.CloudCyclePolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Child indices may be in any order

The tree search uses the order of labels in the input. The equivalence σ
is only a mathematical witness relating that order to the arbitrary
finite enumeration of R.kid. Neither σ nor its inverse is computed by
the machine. -/
noncomputable section
namespace Reservations.Paper.Flex
open Finset TSPGap Laminar RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open SimpleGraph SmallCut
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {n m : ℕ} {c x : Vec n} {d : Bands c x}
    {C : ChildTrees d} {R : d.Region} {H : Tree} {L : Cells}
    {σ : Equiv.Perm (Fin R.children.card)}

structure Numbered (C : ChildTrees d) (R : d.Region) (H : Tree)
    (σ : Equiv.Perm (Fin R.children.card)) : Prop where
  size : H.1.length = R.children.card
  labels : ∀ i : Fin R.children.card, members n (H.1.getD i.val []) = R.kid (σ i)
  listed : ∀ p ∈ H.2, ∃ i j : Fin R.children.card,
    p = (i.val,j.val) ∧ s(σ i,σ j) ∈ C.tree R ∧ σ i ≠ σ j
  complete : ∀ i j, s(σ i,σ j) ∈ C.tree R → σ i ≠ σ j → (i.val,j.val) ∈ H.2

def remap (σ : Equiv.Perm (Fin m)) (i : ℕ) :=
  if h : i < m then (σ ⟨i,h⟩).val else i

def renumber (f : ℕ → ℕ) (t : Split) : Split := ((f t.1.1,f t.1.2),t.2)

def renumberAll (f : ℕ → ℕ) (Y : Data) : Data :=
  (Y.1,Y.2.1.map (renumber f),renumber f Y.2.2)

theorem Numbered.mem_iff (h : Numbered C R H σ) (i j : Fin R.children.card) :
    (i.val,j.val) ∈ H.2 ↔ s(σ i,σ j) ∈ C.tree R ∧ σ i ≠ σ j := by
  constructor
  · intro he
    obtain ⟨u,v,eq,hu⟩ := h.listed _ he
    have hu' : i = u := Fin.ext (Prod.mk.inj eq).1
    have hv' : j = v := Fin.ext (Prod.mk.inj eq).2
    exact hu'.symm ▸ hv'.symm ▸ hu
  exact fun he => h.complete i j he.1 he.2

theorem Numbered.reaches (h : Numbered C R H σ)
    (a b j : Fin R.children.card) :
    j.val ∈ layer H (a.val,b.val) a.val H.1.length ↔
      ((edgeGraph (C.tree R)).deleteEdges {s(σ a,σ b)}).Reachable (σ a) (σ j) := by
  let G := (edgeGraph (C.tree R)).deleteEdges {s(σ a,σ b)}
  have adj (i j : Fin R.children.card) :
      adjacent H.2 (a.val,b.val) i.val j.val = true ↔ (G.comap σ).Adj i j := by
    change _ ↔ G.Adj (σ i) (σ j)
    simp only [G,adjacent,Bool.and_eq_true,List.contains_iff_mem,h.mem_iff,bne_iff_ne,
      deleteEdges_adj,edgeGraph_adj,Set.mem_singleton_iff,Sym2.eq_iff,
      ne_eq,Prod.mk.injEq,Equiv.apply_eq_iff_eq,Fin.ext_iff,not_or]
    tauto
  exact (reached h.size adj a j).trans
    (Iso.reachable_iff (φ:=Iso.comap σ G) (u:=a) (v:=j)).symm

theorem Numbered.half_eq (h : Numbered C R H σ) (a b : Fin R.children.card) :
    members n (half H (a.val,b.val)) = regionSide C R (σ a) (σ b) := by
  ext v
  rw [mem_members,half,List.mem_flatten,regionSide,mem_biUnion]
  constructor
  · rintro ⟨A,ha,hv⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    let j : Fin R.children.card := ⟨i,layer_bound h.size (r:=a) hi⟩
    refine ⟨σ j,(mem_splitSide _).mpr ((h.reaches a b j).mp hi),?_⟩
    rw [← h.labels,mem_members]
    exact hv
  rintro ⟨j,hj,hv⟩
  obtain ⟨i,rfl⟩ := σ.surjective j
  rw [← h.labels,mem_members] at hv
  exact ⟨_,List.mem_map.mpr ⟨i.val,(h.reaches a b i).mpr ((mem_splitSide _).mp hj),rfl⟩,hv⟩

theorem Numbered.cut_for (h : Numbered C R H σ) (a b : Fin R.children.card)
    (he : s(σ a,σ b) ∈ C.tree R) (ne : σ a ≠ σ b) :
    CutFor C (A:=R.P) ⟨R,rfl,σ a,σ b,he,ne⟩
      (renumber (remap σ) (cut H (a.val,b.val))) :=
  ⟨by simp [renumber,remap,cut,a.isLt,b.isLt],h.half_eq a b,h.half_eq b a⟩

theorem Numbered.cuts_for (h : Numbered C R H σ) :
    Cuts C R.P ((cuts H).map (renumber (remap σ))) := by
  constructor
  · intro t ht
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hu
    obtain ⟨a,b,rfl,he,ne⟩ := h.listed p hp
    exact ⟨_,h.cut_for a b he ne⟩
  rintro ⟨P,hp,u,v,he,ne⟩
  have e := Bands.Region.P_injective hp
  subst P
  obtain ⟨a,rfl⟩ := σ.surjective u
  obtain ⟨b,rfl⟩ := σ.surjective v
  exact ⟨_,List.mem_map.mpr ⟨_,List.mem_map.mpr ⟨_,h.complete a b he ne,rfl⟩,rfl⟩,
    h.cut_for a b he ne⟩

variable {B : Finset (Fin R.children.card)}

theorem Numbered.selected_iff (h : Numbered C R H σ) (hp : Poles R B L)
    (a b : Fin R.children.card) (he : s(σ a,σ b) ∈ C.tree R) (ne : σ a ≠ σ b) :
    selected n H L (cut H (a.val,b.val)) = true ↔ OnPath C R B (σ a) (σ b) := by
  have someEntry (f : Cell → Bool) :
      (!(L.filter f).isEmpty) = true ↔ ∃ q ∈ L, f q = true := by
    simp only [Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,List.filter_eq_nil_iff]
    simp
  have flip : members n (cut H (a.val,b.val)).2.2 = regionSide C R (σ b) (σ a) :=
    h.half_eq b a
  have start : members n (H.1.getD (cut H (a.val,b.val)).1.1 []) = R.kid (σ a) := h.labels a
  simp only [selected,Bool.or_eq_true,Bool.and_eq_true,bne_iff_ne,hp.count,
    someEntry,equalCity_iff,contained_iff,start,flip,OnPath]
  constructor
  · rintro (hnot | ⟨⟨p,hp',hs⟩,⟨q,hq',ht⟩⟩) hc
    · exact (hnot hc).elim
    obtain ⟨i,hi,hi'⟩ := hp.listed p hp'
    have ha : σ a ∈ B := (R.kid_inj (hs.trans hi')).symm ▸ hi
    obtain ⟨w,hw,hw'⟩ := hp.listed q hq'
    rw [hw'] at ht
    have hn : σ a ≠ w := by
      rintro rfl
      obtain ⟨v,hv⟩ := (R.mem_children.mp (R.kid_mem (σ a))).1.nonempty
      have hl : v ∈ regionSide C R (σ a) (σ b) :=
        mem_biUnion.mpr ⟨σ a,self_mem_splitSide _ _ _,hv⟩
      exact disjoint_left.mp (regionSide_disjoint C R he ne) hl (ht hv)
    have hcard : B = {σ a,w} := by
      apply (eq_of_subset_of_card_le _ _).symm
      · exact insert_subset ha (singleton_subset_iff.mpr hw)
      · simp [hc,hn]
    exact ⟨w,hn,hcard,(opposite_iff C R (σ a) (σ b) w).mp ht⟩
  intro hpath
  by_cases hc : B.card = 2
  · obtain ⟨w,_,heq,hreach⟩ := hpath hc
    obtain ⟨p,hp',hs⟩ := hp.complete (σ a) (by simp [heq])
    obtain ⟨q,hq',ht⟩ := hp.complete w (by simp [heq])
    exact .inr ⟨⟨p,hp',hs.symm⟩,q,hq',ht.symm ▸
      (opposite_iff C R (σ a) (σ b) w).mpr hreach⟩
  exact .inl hc

theorem Numbered.options_spec (h : Numbered C R H σ) (hp : Poles R B L) :
    (∀ t ∈ options n H L,
      ∃ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
        CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ (renumber (remap σ) t) ∧ OnPath C R B a b) ∧
    (∀ (a b : Fin R.children.card) (he : s(a,b) ∈ C.tree R) (hne : a ≠ b),
      OnPath C R B a b →
        ∃ t ∈ options n H L, CutFor C (A:=R.P) ⟨R,rfl,a,b,he,hne⟩ (renumber (remap σ) t)) := by
  constructor
  · intro t ht
    obtain ⟨hmem,hs⟩ := List.mem_filter.mp ht
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp hmem
    obtain ⟨a,b,rfl,he,ne⟩ := h.listed p hp'
    exact ⟨σ a,σ b,he,ne,h.cut_for a b he ne,(h.selected_iff hp a b he ne).mp hs⟩
  intro u v he ne path
  obtain ⟨a,rfl⟩ := σ.surjective u
  obtain ⟨b,rfl⟩ := σ.surjective v
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,h.complete a b he ne,rfl⟩,
    (h.selected_iff hp a b he ne).mpr path⟩,h.cut_for a b he ne⟩

end Reservations.Paper.Flex
#print axioms Reservations.Paper.Flex.Numbered.options_spec
