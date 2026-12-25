import Reservations.PathSoftOwner
import Reservations.PathMixedMenus

/-! # Releasing successors under only the hard-edge constraints -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}
  {e : Label q.final.card} {z : q.EditJump H J U}

structure HardChoice (q : Schedule R R.children) (H : Labels q.final.card)
    (J : Finset (Piece n)) where
  selected : Finset (Piece n)
  before : Piece n → Piece n
  after : Piece n → Piece n
  system : Candidates R.graph (q.indexed H) J selected before after
  free : Sparse (q.indexed H) selected
  ordinary : ∀ U ∈ selected, U ∈ q.ordinary
  next : ∀ U ∈ selected, (q.indexed H).Adj U (after U)
  exactCredit : ∀ U ∈ selected, q.prize H J U = q.testCredit U (before U)

theorem hard_choice (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) {F : Finset (Piece n)} (sub : F ⊆ J)
    (pos : ∀ V ∈ F, 0 < q.prize H J V) (sp : Sparse (q.indexed H) F) :
    ∃ b : q.HardChoice H J, b.selected = F := by
  have ex : ∀ U ∈ F, ∃ p t, U ∈ q.ordinary ∧
      Interior R.graph (q.indexed H) J U p t ∧ Testable R.graph (q.indexed H) J U p t ∧
      q.prize H J U = q.testCredit U p := by
    intro U hu
    obtain ⟨V,hv,hc⟩ := q.positive_prize hx (mem_filter.mp hj).1 (pos U hu)
    obtain ⟨_,ho,X,ha,ht⟩ := q.options_mem.mp hv
    exact ⟨V,X,ho,ha,ht,hc⟩
  choose! p t hp using ex
  let sys : Candidates R.graph (q.indexed H) J F p t :=
    ⟨fun _ hu => (hp _ hu).2.1,fun _ hu => (hp _ hu).2.2.1⟩
  exact ⟨⟨F,p,t,sys,sp,fun _ hu => (hp _ hu).1,fun _ hu =>
    (sys.interior _ hu).matched tree.connect,fun _ hu => (hp _ hu).2.2.2⟩,rfl⟩

namespace HardChoice
variable (a : q.HardChoice H J)

theorem member (hu : U ∈ a.selected) : U ∈ J := a.system.sub hu

theorem not_selected (hu : U ∈ a.selected) : a.after U ∉ a.selected :=
  fun h => a.free _ hu _ h (a.next _ hu)

def Own := Soft.Own R.graph (q.indexed H) J a.selected a.before
def Admit := Soft.Admit R.graph (q.indexed H) J a.selected a.before

def allowed (F : Finset (Piece n)) (U : Piece n) :=
  (q.neighbors U).filter fun V => a.Admit U V ∧ V ∉ F

theorem alignment (hj : J ∈ q.cyclic) (tree : q.OnTree H J l) :
    Soft.Aligned (q.indexed H) a.selected a.Admit :=
  Soft.alignment (mem_filter.mp hj).2 (q.indexed_le tree.sub) tree.connect
    (q.indexed_forest tree.forest.acyclic) a.system a.free

theorem owns_once (tree : q.OnTree H J l) (hu : U ∈ a.selected)
    (hv : a.Own U V) (hw : a.Own U W) : V = W :=
  Soft.once tree.connect (a.member hu) hv hw

theorem admits_next (tree : q.OnTree H J l) (hu : U ∈ a.selected)
    {F : Finset (Piece n)} (hn : a.after U ∉ F) : a.after U ∈ a.allowed F U := by
  have h := Soft.next tree.connect a.system a.free hu
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨q.blocks.sub J tree.member h.1.1,h.1.2.1⟩,h,hn⟩

structure Release (a : q.HardChoice H J) where
  take : Piece n → Label q.final.card
  link : ∀ U ∈ a.selected, take U ∈ H ∧ Sym2.map q.U (take U) = s(U,a.after U)

theorem release (h : q.OnTree H J l) : Nonempty a.Release := by
  have hp : ∀ U ∈ a.selected, ∃ e ∈ H, Sym2.map q.U e = s(U,a.after U) :=
    fun U hu => OnTree.realizes ((a.system.interior _ hu).matched h.connect)
  obtain ⟨V,hV⟩ := q.blocks.nonempty h.member
  obtain ⟨i,_⟩ := q.U_onto (q.blocks.sub J h.member hV)
  have : Nonempty (Label q.final.card) := ⟨s(i,i)⟩
  choose! t ht using hp
  exact ⟨t,ht⟩

namespace Release
variable {a} (z : a.Release)

def left := H \ a.selected.image z.take

theorem kept : z.left ⊆ H := sdiff_subset

theorem gone : a.selected.image z.take ⊆ H := by
  intro e he
  obtain ⟨U,hu,rfl⟩ := mem_image.mp he
  exact (z.link _ hu).1

theorem inj : Set.InjOn z.take a.selected := by
  intro U hu V hv eq
  have h : s(U,a.after U) = s(V,a.after V) :=
    (z.link _ hu).2.symm.trans ((congrArg (Sym2.map q.U) eq).trans (z.link _ hv).2)
  rcases Sym2.eq_iff.mp h with h|h
  · exact h.1
  exact (a.not_selected hv (h.1 ▸ hu)).elim

theorem sum_split (f : Label q.final.card → ℝ) :
    (∑ e ∈ H, f e) = (∑ e ∈ z.left, f e) + ∑ U ∈ a.selected, f (z.take U) := by
  rw [← sum_image z.inj]
  exact (sum_sdiff z.gone).symm

theorem keep (he : e ∈ H) (eq : Sym2.map q.U e = s(U,V))
    (hu : U ∈ a.selected → a.after U ≠ V) (hv : V ∈ a.selected → a.after V ≠ U) :
    e ∈ z.left := by
  refine mem_sdiff.mpr ⟨he,?_⟩
  intro h
  obtain ⟨W,hw,rfl⟩ := mem_image.mp h
  rcases Sym2.eq_iff.mp ((z.link _ hw).2.symm.trans eq) with ⟨rfl,h⟩|⟨rfl,h⟩
  · exact hu hw h
  exact hv hw h

theorem on_held_edge (hu : U ∈ a.selected) (he : e ∈ z.left)
    (hm : U ∈ Sym2.map q.U e) (tree : q.OnTree H J l) :
    Sym2.map q.U e = s(U,a.before U) := by
  have he' := z.kept he
  have hpair : ∃ V ∈ J, (q.indexed H).Adj U V ∧ Sym2.map q.U e = s(U,V) := by
    obtain ⟨V,hv,W,hw,adj,eq,_⟩ := tree.occurrence he'
    rw [eq,Sym2.mem_iff] at hm
    rcases hm with rfl|rfl
    · exact ⟨W,hw,adj,eq⟩
    exact ⟨V,hv,adj.symm,eq.trans Sym2.eq_swap⟩
  obtain ⟨V,hv,hadj,heq⟩ := hpair
  rcases (a.system.interior _ hu).limited _ hv hadj with h|h
  · rw [heq,h]
  rw [h] at heq
  have eq := Sym2.map.injective q.U_inj ((z.link _ hu).2.trans heq.symm)
  exact ((mem_sdiff.mp he).2 (mem_image.mpr ⟨U,hu,eq⟩)).elim

theorem unique_held (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    ∃! e, e ∈ z.left ∧ l e ∈ cutEdges U := by
  have interior := a.system.interior U hu
  have hum := q.final_sub (q.blocks.sub _ tree.member interior.inside)
  obtain ⟨e,he,eq⟩ := OnTree.realizes (interior.flip.matched tree.connect)
  have free : a.before U ∉ a.selected := fun h => a.free _ hu _ h (interior.flip.matched tree.connect)
  have hz := z.keep he eq (fun _ => interior.different.symm) (fun h => (free h).elim)
  refine ⟨e,⟨hz,(tree.touches he hum).mpr (by rw [eq]; simp)⟩,?_⟩
  rintro t ⟨ht,hle⟩
  have hm := (tree.touches (z.kept ht) hum).mp hle
  exact Sym2.map.injective q.U_inj ((z.on_held_edge hu ht hm tree).trans eq.symm)

theorem crossings_one (tree : q.OnTree H J l) (hu : U ∈ a.selected) :
    crossings U (copies z.left l) = 1 := by
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.card_map]
  change (z.left.filter (fun e => l e ∈ cutEdges U)).card = 1
  obtain ⟨e,he,uniq⟩ := z.unique_held tree hu
  refine card_eq_one.mpr ⟨e,?_⟩
  ext t
  rw [mem_filter,mem_singleton]
  exact ⟨uniq _,fun h => h ▸ he⟩

end Release
end HardChoice

end Reservations.Bands.Region.Schedule

#print axioms Reservations.Bands.Region.Schedule.HardChoice.Release.crossings_one
