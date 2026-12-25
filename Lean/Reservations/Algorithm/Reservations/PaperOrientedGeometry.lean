import Reservations.PaperChangedRow
import Reservations.PaperSupplement

/-!
# The lower-owner orientation follows from the forbidden plane, §13

Pin the partner translate and one witness. The remaining witness,
the lower slot and the upper opposite survive independently. The
wrong orientation would supply their seventh nonzero sum.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity
open Cover.CycleTree (Represents)
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A V : Type} [AddCommGroup A] [Module F A] (D : System I J A)

theorem mark_sum_low {i k : J} (low : D.Below (D.ht k) (D.mark i))
    (slot : ∃ t e, D.mark i + D.mark k = D.value t e) :
    D.LowSlot (D.ht k) (D.mark i + D.mark k) := by
  obtain ⟨t,e,h⟩ := slot
  have ht : D.Top (D.ht t) (D.mark i + D.mark k) := h.symm ▸ D.top t e
  exact ⟨t,e,D.lower_top ht (D.below_add low (D.mark_lower k)),h⟩

variable [Fintype I]

theorem wrong_orientation {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {d : J → Bool} {j : J} (q : D.SinglePair j)
    {u a : A} (hu : D.LowSlot (D.ht q.i) u) (ha : D.LowSlot (D.ht q.i) a)
    (hi : D.mark q.k = u + a)
    (slot : D.LowSlot (D.ht q.i) (D.mark q.k + D.mark q.i))
    (wrong : D.PresentAt d (D.ht q.k) (D.value q.k (!q.c) + D.value q.i q.b)) : False := by
  let z := D.mark q.k + D.mark q.i
  let T : Finset A := {u,z}
  let W := Submodule.span F (T : Set A)
  have wu : u ∈ W := Submodule.subset_span (mem_insert_self _ _)
  have wz : z ∈ W := Submodule.subset_span (mem_insert_of_mem (mem_singleton_self _))
  have generated (t) (ht : t ∈ T) :
      t ≠ 0 ∧ D.PresentAt d (D.ht q.k) t ∧ D.test (D.ht q.k) t = 0 := by
    have low : D.LowSlot (D.ht q.i) t := by
      simp only [T,mem_insert,mem_singleton] at ht
      rcases ht with rfl|rfl
      · exact hu
      exact slot
    have h := low.before q.earlier.le
    exact ⟨h.nz,h.present d,h.off⟩
  have au : a ≠ u := fun e => hh.nz q.k (by rw [hi,e,double_zero])
  have az : a ≠ z := by
    intro e
    have he : D.mark q.i = u := by
      calc D.mark q.i = D.mark q.k + z := by unfold z; rw [←add_assoc,double_zero,zero_add]
        _ = u := by rw [hi,e,add_assoc,double_zero,add_zero]
    exact hu.nonslot (hh.sep q.i) he
  have n1 : a ∉ W := by
    simp only [W,T,Finset.coe_insert,Finset.coe_singleton]
    exact skip_pair ha.nz au az (ha.no_sum hh hu slot)
  have low : W ≤ LinearMap.ker (D.test (D.ht q.i)) := by
    refine Submodule.span_le.mpr ?_
    intro t ht
    simp only [T,Finset.mem_coe,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl
    · exact hu.off
    exact slot.off
  have n2 : D.value q.i q.b ∉ W := fun h =>
    one_ne_zero ((D.top _ _).2.symm.trans (LinearMap.mem_ker.mp (low h)))
  have n3 : a + D.value q.i q.b ∉ W := by
    intro h
    have zero := LinearMap.mem_ker.mp (low h)
    rw [map_add,ha.off,(D.top _ _).2,zero_add] at zero
    exact one_ne_zero zero
  have u0 : W.mkQ u = 0 := (Submodule.Quotient.mk_eq_zero W).mpr wu
  have z0 : W.mkQ z = 0 := (Submodule.Quotient.mk_eq_zero W).mpr wz
  have hi' : W.mkQ (D.mark q.k) = W.mkQ a := by rw [hi,map_add,u0,zero_add]
  have hk' : W.mkQ (D.mark q.i) = W.mkQ a := by
    unfold z at z0
    rw [map_add,hi'] at z0
    exact add_left_cancel (z0.trans (double_zero _).symm)
  have hp : W.mkQ (D.value q.k q.c) = W.mkQ (a + D.value q.k (!q.c)) := by
    have eq : D.mark q.k + D.value q.k (!q.c) = D.value q.k q.c := by
      rw [←D.partner q.k q.c,add_assoc,double_zero,add_zero]
    rw [←eq,map_add,hi',map_add]
  apply D.no_seven hg (D.top q.k (!q.c)).2 (ha.before q.earlier.le).off
    ((D.top q.i q.b).1 _ q.earlier) T generated n1 n2 n3
  · exact D.actual_mod ((ha.before q.earlier.le).present d)
  · exact D.actual_mod (D.slot_present d q.earlier.le q.b)
  · exact D.actual_mod (D.slot_present d le_rfl (!q.c))
  · refine ⟨_,D.slot_present d q.earlier.le (!q.b),?_⟩
    change W.mkQ (D.value q.i (!q.b)) = W.mkQ (a + D.value q.i q.b)
    have eq : D.mark q.i + D.value q.i q.b = D.value q.i (!q.b) := by
      rw [←D.partner q.i q.b,add_right_comm,double_zero,zero_add]
    rw [←eq,map_add,hk',map_add]
  · exact ⟨_,D.slot_present d le_rfl q.c,hp⟩
  · rw [add_comm]
    exact D.actual_mod wrong
  · have top := D.repr_top q.c q.b q.earlier (q.pair.trans (add_comm _ _))
    refine ⟨_,D.mark_present d q.below top.1,?_⟩
    change W.mkQ (D.mark j) = W.mkQ (a + D.value q.i q.b + D.value q.k (!q.c))
    rw [q.pair,map_add,hp,add_comm a (D.value q.i q.b),add_assoc,map_add]
    simp only [map_add]

theorem oriented_rows {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) (g : D.Regular) (d : J → Bool) {j : J} (q : D.SinglePair j)
    (high : D.height (D.mark q.k) < D.ht q.i)
    (slot : ∃ t e, D.mark q.k + D.mark q.i = D.value t e)
    (hr : D.Represented (D.mark q.k)) :
    D.value q.i q.b ∉ D.opposite (D.ActiveRows d) q.k q.c := by
  intro h
  obtain ⟨m,a,u,v,am,hi⟩ := hr
  have top := D.repr_top u v am hi
  have mk := (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt high
  have below : D.Below (D.ht q.i) (D.mark q.k) := fun n hn => top.1 _ (by omega)
  have hz := D.mark_sum_low below slot
  have orig : D.value q.k (!q.c) + D.value q.i q.b ∈ D.BaseRows d := by
    rcases h.2 with h|⟨a,S,e⟩
    · exact h
    exact (S.not_high hh g q.earlier high.le e).elim
  exact D.wrong_orientation hg hh q ⟨m,u,mk,rfl⟩ ⟨a,v,am.trans mk,rfl⟩ hi hz
    (D.base_at (D.repr_top (!q.c) q.b q.earlier rfl) orig)

end Reservations.Selection.System
