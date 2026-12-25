import Reservations.SoftTodayString
import Reservations.PathSoftExchanges

/-!
# Parallel interiors are confined

A bypass after deleting a candidate chord's ends forces the chord to
land on the same string. This excludes a direct core edge parallel to a
string when a third terminal is present.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.Arm
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)}
  {p r u v y z : Piece n} {H : Labels q.final.card}
  (a : q.Arm J A p r)
include a

theorem confined_of_reach (hu : u ∈ A) (hv : v ∈ J) (uv : R.graph.Adj u v)
    (reach : v ∉ A ∪ {p,r} → (remaining R.graph ((J.erase u).erase v)).Reachable p r) :
    v ∈ A ∪ {p,r} := by
  have hj := a.rel.1
  have hc := (mem_filter.mp hj).2
  by_contra hn
  have mark (i) (hi : i ∈ J) (adj : (core R.graph J).Adj u i) :
      i ∈ A ∪ {p,r} := by
    by_cases h : i ∈ A
    · exact mem_union_left _ h
    exact mem_union_right _ (by simpa using a.boundary hu hi adj h)
  let M := remaining R.graph ((J.erase u).erase v)
  have avoid (i) (hi : i ∈ A ∪ {p,r}) (h : i ∈ J.erase u) :
      i ∈ (J.erase u).erase v := mem_erase.mpr ⟨fun eq => hn (eq ▸ hi),h⟩
  have pp : p ∈ J.erase u := mem_erase.mpr
    ⟨fun e => a.outside a.left (e.symm ▸ hu),(mem_sdiff.mp a.left).1⟩
  have conn (i) (hi : i ∈ usable R.graph J u) : M.Reachable p i := by
    obtain ⟨ij,iu⟩ := mem_usable.mp hi
    have hr := hc.core_biconnected.erase u (a.sub hu) p pp
      i (mem_erase.mpr ⟨iu.1.ne.symm,ij⟩)
    refine propagate_reachable hr (fun z => z ∈ A ∪ {p,r} → M.Reachable p z)
      (fun _ => .refl _) ?_ (mark i ij iu)
    intro x y h e hy
    rcases mem_union.mp hy with ha|ht
    · have hx : x ∈ A ∪ {p,r} := by
        by_cases hx : x ∈ A
        · exact mem_union_left _ hx
        exact mem_union_right _ (by simpa using a.boundary ha (mem_erase.mp e.2.1).2 e.1.symm hx)
      exact (h hx).trans (Adj.reachable (show M.Adj x y from
        ⟨e.1.1,avoid _ hx e.2.1,avoid _ hy e.2.2⟩))
    rcases mem_insert.mp ht with h|h
    · exact h ▸ Reachable.refl _
    exact (mem_singleton.mp h).symm ▸ reach hn
  obtain ⟨i,j,_,eq⟩ := card_eq_two.mp
    (q.ordinary_degree (mem_filter.mp hj).1 (a.sub hu) (a.ordinary hu))
  apply chord_separates hc (a.sub hu) eq hv uv (fun h => hn (mark _ hv (mem_usable.mp h).2))
  exact (conn i (by rw [eq];simp)).symm.trans (conn j (by rw [eq];simp))

theorem no_direct (three : 3 ≤ (q.terminals J).card) : r ∉ usable R.graph J p := by
  intro he
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (q.terminals J \ {p,r}).card by
    have h₁ := card_sdiff_add_card_inter (q.terminals J) {p,r}
    have h₂ := card_le_card (show q.terminals J ∩ {p,r} ⊆ ({p,r} : Finset _) from
      inter_subset_right)
    rw [card_pair a.ne] at h₂
    omega)
  obtain ⟨hz,hz'⟩ := mem_sdiff.mp hz
  simp only [mem_insert,mem_singleton,not_or] at hz'
  obtain ⟨u,hu⟩ := component_nonempty a.string
  have xj : u ∈ (J.erase p).erase r := mem_erase.mpr
    ⟨fun e => a.outside a.right (e ▸ hu),mem_erase.mpr
      ⟨fun e => a.outside a.left (e ▸ hu),a.sub hu⟩⟩
  have hr := (mem_usable.mp he).2.2 _ xj z (mem_erase.mpr
    ⟨hz'.2,mem_erase.mpr ⟨hz'.1,(mem_sdiff.mp hz).1⟩⟩)
  refine a.outside hz (propagate_reachable hr (· ∈ A) hu ?_)
  intro i j hi h
  have jj := (mem_erase.mp (mem_erase.mp h.2.2).2).2
  have hj := a.confined_of_reach hi jj h.1 (by
    intro hn
    have hpj : p ∈ (J.erase i).erase j := mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp h.2.2).2).1.symm,mem_erase.mpr
        ⟨(mem_erase.mp (mem_erase.mp h.2.1).2).1.symm,(mem_sdiff.mp a.left).1⟩⟩
    have hrj : r ∈ (J.erase i).erase j := mem_erase.mpr
      ⟨(mem_erase.mp h.2.2).1.symm,mem_erase.mpr
        ⟨(mem_erase.mp h.2.1).1.symm,(mem_sdiff.mp a.right).1⟩⟩
    exact Adj.reachable ⟨(mem_usable.mp he).2.1,hpj,hrj⟩)
  exact (mem_union.mp hj).resolve_right (by
    simp only [mem_insert,mem_singleton,not_or]
    exact ⟨(mem_erase.mp (mem_erase.mp h.2.2).2).1,(mem_erase.mp h.2.2).1⟩)

theorem confined (b : q.Arm J B p r) (ne : A ≠ B) (three : 3 ≤ (q.terminals J).card)
    (hu : u ∈ A) (hv : v ∈ J) (uv : R.graph.Adj u v) : v ∈ A ∪ {p,r} :=
  a.confined_of_reach hu hv uv (a.bypass b ne three hu)

theorem terminal_test (b : q.Arm J B p r) (ne : A ≠ B) (three : 3 ≤ (q.terminals J).card)
    (hi : q.StringIntact H J A) (hh : Forest H (q.heavyPool J))
    (hu : u ∈ A) (up : (core R.graph J).Adj u p) :
    p ∈ q.options H J u := by
  have hj := a.rel.1
  have ord := a.ordinary hu
  have full : Residual.FullAt R.graph (q.indexed H) J u := by
    refine ⟨a.sub hu,q.ordinary_degree (mem_filter.mp hj).1 (a.sub hu) ord,?_⟩
    intro v hv
    exact ⟨fun h => q.basis_core hj hh h,fun h =>
      q.pole_intact_adj hj a.string hi hu hv (mem_usable.mp h).2⟩
  have pp := (mem_sdiff.mp a.left).1
  obtain ⟨t,act,ut⟩ := full.has_other (q.indexed_forest hh.acyclic) pp
    (q.pole_intact_adj hj a.string hi hu pp up)
  refine q.options_mem.mpr ⟨pp,ord,t,act,?_⟩
  have con : connectedOn (q.indexed H) A := by
    intro i hi' j hj'
    refine (component_connected a.string i hi' j hj').mono ?_
    intro x y e
    exact ⟨q.pole_intact_adj hj a.string hi e.2.1 (a.sub e.2.2) e.1,e.2⟩
  obtain ⟨w,hw,wr⟩ := a.finish
  have con' := Soft.attach con hw (q.pole_intact_adj hj a.string hi hw
    (mem_sdiff.mp a.right).1 wr).symm
  have region (y) (hy : y ∈ J) (uy : R.graph.Adj u y) (yp : y ≠ p) :
      y ∈ (insert r A).erase u := by
    have h := a.confined b ne three hu hy uy
    simp only [mem_union,mem_insert,mem_singleton] at h
    exact mem_erase.mpr ⟨uy.ne.symm,mem_insert.mpr (by tauto)⟩
  have ht := region t (mem_erase.mp act.right.1).2 act.right.2 act.different.symm
  have small : insert r A ⊆ J := insert_subset (mem_sdiff.mp a.right).1 a.sub
  have conn : connectedOn (q.indexed H) ((insert r A).erase u) := by
    refine suppress le_rfl con' ht ?_
    intro y hy e
    have yp : y ≠ p := by
      intro eq
      subst y
      exact (mem_insert.mp (mem_erase.mp hy).2).elim a.ne (a.outside a.left)
    rw [(act.limited _ (small (mem_erase.mp hy).2) e).resolve_left yp]
  intro y hy uy yp
  exact (conn _ ht _ (region _ hy uy yp)).mono (remaining_mono _ (erase_subset_erase _ small))

end Reservations.Bands.Region.Schedule.Arm
#print axioms Reservations.Bands.Region.Schedule.Arm.terminal_test
