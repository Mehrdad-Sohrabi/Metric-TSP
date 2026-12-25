import Reservations.PathTrimmed
import Reservations.PathBypassWitness

/-! # Section 6.3, physical menus after one bypass and simultaneous sparse releases -/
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

structure Mixed (z : q.EditJump H J U) (G : Edges n) (p t : Piece n) where
  ok : Piece n → Prop
  b : q.BlockChoice H J ok
  r : b.Release
  positive : ∀ V ∈ b.selected, 0 < z.gain G p t V
  value : (∑ V ∈ J, z.gain G p t V) ≤ 3*∑ V ∈ b.selected, z.gain G p t V

theorem EditJump.choose_mixed (z : q.EditJump H J U) (hx : x ∈ subtourLP n)
    (hj : J ∈ q.cyclic) (tree : q.OnTree H J l) (G : Edges n) (p t : Piece n) :
    Nonempty (Mixed z G p t) := by
  obtain ⟨ok,b,h,v⟩ := q.weighted_choice hx hj tree (z.gain G p t)
    fun _ _ h => (z.gain_info hx h).2.2.1
  obtain ⟨r⟩ := b.release tree
  exact ⟨ok,b,r,h,v⟩

namespace Mixed
variable (D : Mixed z G p t)

def left := q.restEdges D.r.left U

def menu (l : Label q.final.card → Label n) (V : Piece n) : Rule n :=
  ⟨V,offers V (((q.neighbors V).erase (D.b.before V)).erase U),l (D.r.take V)⟩

def kit (l : Label q.final.card → Label n) (e : Label q.final.card) : Kit n :=
  (copies D.left l + {z.jump.link}, (Bypass.rule q U (l e)) ::ₘ D.b.selected.val.map (D.menu l))

theorem rule_mem {r} : r ∈ (D.kit l e).2 ↔
    r = Bypass.rule q U (l e) ∨ ∃ V ∈ D.b.selected, D.menu l V = r := by
  simp only [kit,Multiset.mem_cons,Multiset.mem_map,mem_val]

theorem held : D.left ⊆ q.restEdges H U := by
  intro e he
  exact q.rest_mem.mpr ⟨D.r.kept (q.rest_mem.mp he).1,(q.rest_mem.mp he).2⟩

theorem edge_sub {i} (hi : i ∈ (D.kit l e).1) : i ∈ (z.jump.toBypass.kit l e).1 := by
  rcases Multiset.mem_add.mp hi with h|h
  · obtain ⟨e',he',rfl⟩ := mem_copies.mp h
    exact Multiset.mem_add.mpr (.inl (mem_copies.mpr ⟨_,D.held he',rfl⟩))
  exact Multiset.mem_add.mpr (.inr h)

theorem off (hx : x ∈ subtourLP n) (odd : Odd (crossings U G)) (hv : V ∈ D.b.selected) :
    V ≠ U ∧ V ≠ p ∧ V ≠ t ∧ V ≠ z.route.a ∧ V ≠ z.route.b := by
  obtain ⟨hm,he,_⟩ := z.gain_info hx (D.positive _ hv)
  simp only [EditJump.mask,mem_insert,mem_singleton,not_or] at hm
  exact ⟨fun h => Nat.not_even_iff_odd.mpr odd (h ▸ he),hm⟩

variable (hx : x ∈ subtourLP n) (tree : q.OnTree H J l)
  (a : Interior R.graph (q.indexed H) J U p t) (odd : Odd (crossings U G))
include tree a

theorem quiet : crossings U (copies D.left l) = 0 := by
  apply Route.quiet
  intro i hi
  obtain ⟨e,h,rfl⟩ := mem_copies.mp hi
  exact mt (tree.touches (D.r.kept (q.rest_mem.mp h).1)
    (q.final_sub (q.blocks.sub _ tree.member a.inside))).mp (q.rest_mem.mp h).2

include hx odd

theorem take_mem (hv : V ∈ D.b.selected) : D.r.take V ∈ q.restEdges H U := by
  obtain ⟨h,hp,ht,_⟩ := D.off hx odd hv
  obtain ⟨he,hm⟩ := D.r.link _ hv
  exact q.rest_mem.mpr ⟨he,tree.avoids a h hp ht he (by rw [hm]; simp)⟩

theorem backup (hv : V ∈ D.b.selected) : (D.menu l V).backup ∈ (D.menu l V).menu := by
  have h := D.b.system.interior V hv
  have ha : D.b.after V ∈ J := (mem_erase.mp h.right.1).2
  have hm : D.b.after V ∈ q.neighbors V := mem_filter.mpr ⟨q.blocks.sub _ tree.member ha,h.right.2⟩
  obtain ⟨he,eq⟩ := D.r.link _ hv
  have hn : D.b.after V ≠ U := by
    intro hn
    exact (q.rest_mem.mp (D.take_mem hx tree a odd hv)).2 (by rw [eq,hn]; simp)
  exact mem_offers.mpr ⟨_,mem_erase.mpr ⟨hn,mem_erase.mpr ⟨h.different.symm,hm⟩⟩,
    tree.label_pair he eq⟩

theorem split (f : Label q.final.card → ℝ) :
    (∑ e ∈ q.restEdges H U, f e) =
    (∑ e ∈ D.left, f e) + ∑ V ∈ D.b.selected, f (D.r.take V) := by
  have eq : D.left = q.restEdges H U \ D.b.selected.image D.r.take := by
    ext e
    rw [left,q.rest_mem,BlockChoice.Release.left,mem_sdiff,mem_sdiff,q.rest_mem]
    tauto
  have sub : D.b.selected.image D.r.take ⊆ q.restEdges H U := by
    intro i hi
    obtain ⟨V,hv,rfl⟩ := mem_image.mp hi
    exact D.take_mem hx tree a odd hv
  rw [eq,← sum_image D.r.inj]
  exact (sum_sdiff sub).symm

theorem unchanged (hv : V ∈ D.b.selected) :
    crossings V (copies D.left l + {z.jump.link}) = 1 := by
  obtain ⟨h,hp,ht,ha,hb⟩ := D.off hx odd hv
  have hsub (K) (hk : K ∈ J) := q.final_sub (q.blocks.sub _ tree.member hk)
  have hy := hsub _ (D.b.member hv)
  have hz : z.jump.link ∉ cutEdges V :=
    absent (R.children_disjoint hy (hsub _ (mem_erase.mp z.route.left).2) ha)
      (R.children_disjoint hy (hsub _ (mem_erase.mp z.route.right).2) hb) z.pair
  have heq : D.left.filter (fun e => l e ∈ cutEdges V) =
      D.r.left.filter (fun e => l e ∈ cutEdges V) := by
    ext i
    rw [mem_filter,mem_filter,left,q.rest_mem]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h' => ⟨⟨h'.1,?_⟩,h'.2⟩⟩
    exact tree.avoids a h hp ht (D.r.kept h'.1) ((tree.touches (D.r.kept h'.1) hy).mp h'.2)
  rw [crossed,Route.quiet (G:={z.jump.link}) (by simpa using hz),add_zero,
    ← D.r.crossings_one tree hv]
  unfold crossings copies
  rw [Multiset.filter_map,Multiset.filter_map,Multiset.card_map,Multiset.card_map]
  exact congrArg Finset.card heq

end Mixed
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Mixed.unchanged
