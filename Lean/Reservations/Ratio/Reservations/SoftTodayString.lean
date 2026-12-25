import Reservations.SoftTodayRank
import Reservations.PathTodayPolesBypass

/-!
# Two ordinary strings with the same terminal pair

A string has two distinct ends. A parallel pair supplies a path between
these ends even after removing an interior point from each string, via
any third terminal. This property controls all chords at these interiors.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {p r u v y z : Piece n}

structure Arm (q : Schedule R R.children) (J A : Finset (Piece n)) (p r : Piece n) : Prop where
  rel : q.relevant J
  string : A ∈ q.strings J
  left : p ∈ q.terminals J
  right : r ∈ q.terminals J
  ne : p ≠ r
  start : ∃ u ∈ A, (core R.graph J).Adj u p
  finish : ∃ v ∈ A, (core R.graph J).Adj v r

theorem arm_of_end (hj : q.relevant J) (ha : A ∈ q.strings J) (hp : p ∈ q.terminals J)
    (hu : u ∈ A) (up : (core R.graph J).Adj u p) :
    ∃ r, q.Arm J A p r := by
  have h : (u,p) ∈ q.ends J A := directed_mem.mpr ⟨hu,hp,up⟩
  obtain ⟨a,b,ne,eq⟩ := q.string_ends hj.1 (q.relevant_two hj) ha
  have ha' := directed_mem.mp (show a ∈ q.ends J A by rw [eq];simp)
  have hb' := directed_mem.mp (show b ∈ q.ends J A by rw [eq];simp)
  rw [eq,mem_insert,mem_singleton] at h
  rcases h with h|h
  · subst a
    exact ⟨b.2,hj,ha,hp,hb'.2.1,ne,⟨u,hu,up⟩,b.1,hb'.1,hb'.2.2⟩
  subst b
  exact ⟨a.2,hj,ha,hp,ha'.2.1,ne.symm,⟨u,hu,up⟩,a.1,ha'.1,ha'.2.2⟩

namespace Arm
variable (a : q.Arm J A p r)
include a

theorem flip : q.Arm J A r p :=
  ⟨a.rel,a.string,a.right,a.left,a.ne.symm,a.finish,a.start⟩

theorem sub : A ⊆ J := (component_sub a.string).trans inter_subset_left
theorem ordinary : A ⊆ q.ordinary := (component_sub a.string).trans inter_subset_right
theorem outside (hz : z ∈ q.terminals J) : z ∉ A := fun h => (mem_sdiff.mp hz).2 (a.ordinary h)
theorem ends (hu : u ∈ A) (hv : v ∈ A)
    (up : (core R.graph J).Adj u p) (vr : (core R.graph J).Adj v r) :
    q.ends J A = {(u,p),(v,r)} := by
  obtain ⟨y,z,h,eq⟩ := q.string_ends a.rel.1 (q.relevant_two a.rel) a.string
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (directed_mem.mpr ⟨hu,a.left,up⟩)
      (singleton_subset_iff.mpr (directed_mem.mpr ⟨hv,a.right,vr⟩))
  rw [eq,card_pair (fun e => h (congrArg Prod.snd e)),card_pair
    (fun e => a.ne (congrArg Prod.snd e))]

theorem unique_left (hu : u ∈ A) (hv : v ∈ A)
    (up : (core R.graph J).Adj u p) (vp : (core R.graph J).Adj v p) : v = u := by
  obtain ⟨w,hw,wr⟩ := a.finish
  have h : (v,p) ∈ q.ends J A := directed_mem.mpr ⟨hv,a.left,vp⟩
  rw [a.ends hu hw up wr,mem_insert,mem_singleton] at h
  exact congrArg Prod.fst (h.resolve_right fun e => a.ne (congrArg Prod.snd e))

theorem boundary (hu : u ∈ A) (hz : z ∈ J) (uz : (core R.graph J).Adj u z)
    (hn : z ∉ A) : z = p ∨ z = r := by
  obtain ⟨v,hv,vp⟩ := a.start
  obtain ⟨w,hw,wr⟩ := a.finish
  have h : (u,z) ∈ q.ends J A := by
    rw [q.ends_eq a.string]
    exact directed_mem.mpr ⟨hu,mem_sdiff.mpr ⟨hz,hn⟩,uz⟩
  rw [a.ends hv hw vp wr,mem_insert,mem_singleton] at h
  exact h.imp (congrArg Prod.snd) (congrArg Prod.snd)

theorem far (b : q.Arm J B p r) (ne : A ≠ B) (hu : u ∈ A) : u ∉ B := by
  intro h
  exact ne ((component_eq a.string hu).trans (component_eq b.string h).symm)

theorem along {L : Finset (Piece n)} (small : A ⊆ L) (hp : p ∈ L) (hr : r ∈ L) :
    (remaining R.graph L).Reachable p r := by
  obtain ⟨v,hv,vp⟩ := a.start
  obtain ⟨w,hw,wr⟩ := a.finish
  have h := (component_connected a.string v hv w hw).mono
    ((remaining_le core_le _).trans (remaining_mono _ small))
  exact (Adj.reachable (show (remaining R.graph L).Adj p v from
    ⟨vp.1.symm,hp,small hv⟩)).trans (h.trans (Adj.reachable
      (show (remaining R.graph L).Adj w r from ⟨wr.1,small hw,hr⟩)))

theorem avoid_pair (b : q.Arm J B p r) (hu : u ∈ A) (hv : v ∈ B)
    (hz : z ∈ q.terminals J) (zr : z ≠ r) :
    (remaining R.graph ((J.erase u).erase v)).Reachable p z := by
  let L := (J.erase u).erase v
  have lift (i) (hi : i ∈ J) (ha : i ∉ A) (hb : i ∉ B) : i ∈ L :=
    mem_erase.mpr ⟨fun eq => hb (eq.symm ▸ hv),mem_erase.mpr ⟨fun eq => ha (eq.symm ▸ hu),hi⟩⟩
  have con := (mem_filter.mp a.rel.1).2.core_biconnected.erase r (mem_sdiff.mp a.right).1
    p (mem_erase.mpr ⟨a.ne,(mem_sdiff.mp a.left).1⟩)
    z (mem_erase.mpr ⟨zr,(mem_sdiff.mp hz).1⟩)
  refine propagate_reachable con (fun i => i ∉ A → i ∉ B → (remaining R.graph L).Reachable p i)
    (fun _ _ => .refl _) ?_ (a.outside hz) (b.outside hz)
  intro i j h e ja jb
  by_cases jp : j = p
  · exact jp ▸ Reachable.refl _
  have jr := (mem_erase.mp e.2.2).1
  have jj := (mem_erase.mp e.2.2).2
  have ia : i ∉ A := fun hi => jp ((a.boundary hi jj e.1 ja).resolve_right jr)
  have ib : i ∉ B := fun hi => jp ((b.boundary hi jj e.1 jb).resolve_right jr)
  exact (h ia ib).trans (Adj.reachable (show (remaining R.graph L).Adj i j from
    ⟨e.1.1,lift _ (mem_erase.mp e.2.1).2 ia ib,lift _ jj ja jb⟩))

theorem bypass (b : q.Arm J B p r) (ne : A ≠ B) (three : 3 ≤ (q.terminals J).card)
    (hu : u ∈ A) (hv : v ∉ A ∪ {p,r}) :
    (remaining R.graph ((J.erase u).erase v)).Reachable p r := by
  by_cases h : v ∈ B
  · obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (q.terminals J \ {p,r}).card by
      have h₁ := card_sdiff_add_card_inter (q.terminals J) {p,r}
      have h₂ := card_le_card (show q.terminals J ∩ {p,r} ⊆ ({p,r} : Finset _) from
        inter_subset_right)
      rw [card_pair a.ne] at h₂
      omega)
    obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
    simp only [mem_insert,mem_singleton,not_or] at hz'
    exact (a.avoid_pair b hu h hz hz'.2).trans (a.flip.avoid_pair b.flip hu h hz hz'.1).symm
  have lift (i) (hi : i ∈ q.terminals J) (hh : i ∈ ({p,r} : Finset _)) :
      i ∈ (J.erase u).erase v := mem_erase.mpr
    ⟨fun eq => hv (eq ▸ mem_union_right A hh),mem_erase.mpr
      ⟨fun eq => a.outside hi (eq.symm ▸ hu),(mem_sdiff.mp hi).1⟩⟩
  refine b.along ?_ (lift _ a.left (by simp)) (lift _ a.right (by simp))
  exact fun _ hi => mem_erase.mpr ⟨fun eq => h (eq ▸ hi),
    mem_erase.mpr ⟨fun eq => a.far b ne hu (eq ▸ hi),b.sub hi⟩⟩

end Arm
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.Arm.bypass
