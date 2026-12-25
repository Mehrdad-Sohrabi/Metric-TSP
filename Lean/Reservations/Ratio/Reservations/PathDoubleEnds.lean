import Reservations.PathParallelRefund

/-!
# Section 6.7, the two ordinary strings

There is precisely one omission. Every grouped link is incident
to the opposite terminal and so is eligible for replacement by that
same omission. In particular the ordinary owners are all distinct.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.OrientedBlock
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Global
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)} {H T : Labels q.final.card}
  {e : Label q.final.card} {U : Piece n}

structure Single (b : q.OrientedBlock J H T) where
  hj : q.relevant J
  ht : (q.terminals J).card = 2
  h : q.First H J
  t : Forest T (q.blockEdges J)
  keeps : H ⊆ T
  saturated : b.dirs.Saturated
  grouped : b.group = b.dirs.untested
  p : Label q.final.card
  omitted : q.heavyPool J \ H = {p}
  o : Piece n
  v : Piece n
  ho : o ∈ J ∩ q.ordinary
  hv : v ∈ q.terminals J
  edge : v ∈ usable R.graph J o
  actual : Sym2.map q.U p = s(o,v)

theorem single_exists (b : q.OrientedBlock J H T) (hj : q.relevant J)
    (ht : (q.terminals J).card = 2) (hs : (q.strings J).card = 2)
    (h : q.First H J) (t : Forest T (q.blockEdges J)) (keeps : H ⊆ T)
    (hd : b.dirs.Saturated) (hg : b.group = b.dirs.untested) : Nonempty b.Single := by
  have he := q.rank_excess hj h.1 t keeps
  have hk := q.completion_rank hj.1 hj.2.1 h.1 t keeps
  have hc := q.cycles_eq hj h.1
  have hm : (q.heavyPool J \ H).card = 1 := by
    rw [card_sdiff_of_subset h.1.sub]
    omega
  obtain ⟨p,hp⟩ := card_eq_one.mp hm
  have hp' : p ∈ q.heavyPool J \ H := by rw [hp];simp
  obtain ⟨o,v,ho,hv,ha,_⟩ := q.good_end hj.1 (mem_sdiff.mp hp').1 T
  obtain ⟨i,hi,hT⟩ := q.omitted_terminal hj h hp'
  have heq : q.U i = v := by
    have hi' : q.U i ∈ Sym2.map q.U p := by
      clear hp' hp
      induction p using Sym2.ind with
      | _ a c =>
        rcases Sym2.mem_iff.mp hi with rfl|rfl <;> simp
    rw [ha] at hi'
    exact (Sym2.mem_iff.mp hi').resolve_left (fun eq =>
      (mem_sdiff.mp hT).2 (eq.symm ▸ (mem_inter.mp ho).2))
  exact ⟨hj,ht,h,t,keeps,hd,hg,p,hp,o,v,ho,heq ▸ hT,hv,ha⟩

namespace Single
variable {b : q.OrientedBlock J H T} (s : b.Single)

theorem off : s.p ∈ q.heavyPool J \ H := by rw [s.omitted];simp

theorem unique (hp : e ∈ q.heavyPool J \ H) : e = s.p :=
  mem_singleton.mp (s.omitted ▸ hp)

include s in
theorem slots : q.skipSlots H J = 1 := by
  rw [skipSlots,ite_eq_left s.ht.ge,q.skipped_eq_omitted s.hj.1 s.h.1,poolOmitted,
    s.omitted,card_singleton,Nat.cast_one]

include s in
theorem capacity : b.groupEdges.card ≤ 2 := by
  have h := b.slots
  rw [b.dirs.count_groups,s.slots,mul_one] at h
  change (b.dirs.groupLinks b.group).card ≤ 2
  exact_mod_cast h

theorem opposite (he : e ∈ b.groupEdges) :
    b.dirs.peer e ∈ q.terminals J ∧ b.dirs.peer e ≠ s.v ∧
    e ∉ q.insideLinks J ∧ ¬Paths.Search.joined (H.erase e) s.p := by
  obtain ⟨he,ha⟩ := mem_filter.mp he
  have hn := (mem_sdiff.mp (mem_inter.mp ha).1).2
  obtain ⟨i,hi,ht,p,hp,hp',hr⟩ := q.two_failure s.hj s.ht s.h.1 s.t s.keeps
    (mem_sdiff.mpr ⟨he,fun h => hn (s.saturated e he h)⟩)
  have hi' := (b.dirs.endpoint hi he).resolve_left (fun eq =>
    (mem_sdiff.mp ht).2 (eq.symm ▸ (mem_inter.mp (b.dirs.ordinary e he)).2))
  have eq := s.unique hp
  subst p
  refine ⟨hi' ▸ ht,?_,fun h => (mem_sdiff.mp ht).2 ((mem_filter.mp h).2 _ hi),hr⟩
  intro h
  have hm : q.U i ∈ Sym2.map q.U s.p := by rw [s.actual,hi',h];simp
  have him (f : Label q.final.card) (hh : q.U i ∈ Sym2.map q.U f) : i ∈ f := by
    induction f using Sym2.ind with
    | _ a c =>
      change q.U i ∈ s(q.U a,q.U c) at hh
      exact Sym2.mem_iff.mpr ((Sym2.mem_iff.mp hh).imp (fun h => q.U_inj h) (fun h => q.U_inj h))
  exact hp' (him _ hm)

include s in
theorem distinct : Set.InjOn b.dirs.owner b.groupEdges := by
  intro e he g hg h
  obtain ⟨he',he'',_⟩ := s.opposite he
  obtain ⟨hg',hg'',_⟩ := s.opposite hg
  have eq := q.two_other s.ht s.hv he' hg' he'' hg''
  apply Sym2.map.injective q.U_inj
  rw [b.dirs.actual e (mem_filter.mp he).1,b.dirs.actual g (mem_filter.mp hg).1,h,eq]

end Single

def groupLoss (b : q.OrientedBlock J H T) :=
  ∑ e ∈ b.groupEdges, q.loss (b.dirs.owner e)

theorem Single.group_bound {b : q.OrientedBlock J H T} (s : b.Single) (hx : x ∈ subtourLP n) :
    b.groupLoss ≤ q.hardLoss J := by
  rw [q.hard_eq s.hj,blockLosses,groupLoss,← sum_image s.distinct]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ hu _ => q.loss_nn hx
    (q.ordinary_final (mem_inter.mp hu).2))
  exact image_subset_iff.mpr fun e he => b.dirs.ordinary e (mem_filter.mp he).1

end Reservations.Bands.Region.Schedule.OrientedBlock
#print axioms Reservations.Bands.Region.Schedule.OrientedBlock.Single.group_bound
