import Reservations.IsoTodayProjection

/-!
# §13, the six-slot obstruction at an isolated boundary

The singleton relation gives a six-term dependence. In the quotient
by u, a′, s′, the three low slots a, c, s give all nonzero sums in a
two-dimensional space. The top slot, its partner and the two marks
give the other four sums of a forbidden Fano plane.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Isolated
open Finset Parity Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {k : ℕ} {a c s t u v p : A}

theorem avoids (hh : D.Distinct) (ha : D.IsoLowSlot k a) (ht : D.IsoLowSlot k t)
    (hu : D.IsoLowSlot k u) (hv : D.IsoLowSlot k v)
    (at' : a ≠ t) (au : a ≠ u) (av : a ≠ v) (sum : a ≠ t + u + v) :
    a ∉ Submodule.span F ({t,u,v} : Set A) := by
  intro h
  obtain ⟨x,y,z,w⟩ := Submodule.mem_span_triple.mp h
  rcases binary x with e|e <;> rcases binary y with f|f <;> rcases binary z with g|g <;>
    simp only [e,f,g,zero_smul,one_smul,zero_add,add_zero] at w
  · exact ha.nz w.symm
  · exact av w.symm
  · exact au w.symm
  · exact ha.no_sum hh hu hv w.symm
  · exact at' w.symm
  · exact ha.no_sum hh ht hv w.symm
  · exact ha.no_sum hh ht hu w.symm
  exact sum w.symm

theorem avoids_three (hh : D.Distinct)
    (ha : D.IsoLowSlot k a) (hc : D.IsoLowSlot k c) (hs : D.IsoLowSlot k s)
    (ht : D.IsoLowSlot k t) (hu : D.IsoLowSlot k u) (hv : D.IsoLowSlot k v)
    (at' : a ≠ t) (au : a ≠ u) (av : a ≠ v)
    (ct : c ≠ t) (cu : c ≠ u) (cv : c ≠ v)
    (st : s ≠ t) (su : s ≠ u) (sv : s ≠ v)
    (ac : a ≠ c) (as' : a ≠ s) (cs : c ≠ s)
    (dep : a + c + s = t + u + v) :
    let U := Submodule.span F ({t,u,v} : Set A)
    a ∉ U ∧ c ∉ U ∧ a + c ∉ U := by
  have Na : a ∉ Submodule.span F ({t,u,v} : Set A) := by
    apply avoids hh ha ht hu hv at' au av
    intro eq
    have x : a + (c + s) = a := by rw [← add_assoc,dep,← eq]
    have y : c + s = 0 := add_left_cancel (x.trans (add_zero a).symm)
    exact cs (add_right_cancel (y.trans (double_zero s).symm))
  have Nc : c ∉ Submodule.span F ({t,u,v} : Set A) := by
    apply avoids hh hc ht hu hv ct cu cv
    intro eq
    have x : a + s + c = c := by rw [add_right_comm,dep,← eq]
    exact as' (add_right_cancel ((add_right_cancel (x.trans (zero_add c).symm)).trans (double_zero s).symm))
  refine ⟨Na,Nc,?_⟩
  have Ns : s ∉ Submodule.span F ({t,u,v} : Set A) := by
    apply avoids hh hs ht hu hv st su sv
    intro eq
    exact ac (add_right_cancel ((add_right_cancel (dep.trans (eq.symm.trans
      (zero_add s).symm))).trans (double_zero c).symm))
  intro h
  apply Ns
  let U := Submodule.span F ({t,u,v} : Set A)
  have ht' : t ∈ U := Submodule.subset_span (by simp)
  have hu' : u ∈ U := Submodule.subset_span (by simp)
  have hv' : v ∈ U := Submodule.subset_span (by simp)
  have key : a + c + (t + u + v) = s := by rw [← dep, ← add_assoc, double_zero, zero_add]
  rw [← key]
  exact U.add_mem h (U.add_mem (U.add_mem ht' hu') hv')

theorem circuit [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {d : J → Bool}
    (ha : D.IsoLowSlot k a) (hc : D.IsoLowSlot k c) (hs : D.IsoLowSlot k s)
    (ht : D.IsoLowSlot k t) (hu : D.IsoLowSlot k u) (hv : D.IsoLowSlot k v)
    (at' : a ≠ t) (au : a ≠ u) (av : a ≠ v)
    (ct : c ≠ t) (cu : c ≠ u) (cv : c ≠ v)
    (st : s ≠ t) (su : s ≠ u) (sv : s ≠ v)
    (ac : a ≠ c) (as' : a ≠ s) (cs : c ≠ s)
    (dep : a + c + s = t + u + v) (hi : D.test k p = 1)
    (pr : D.IsoPresentAt d k p) (own : D.IsoPresentAt d k (a + p))
    (adj : D.IsoPresentAt d k (a + p + s)) (other : D.IsoPresentAt d k (a + c + p + t)) :
    False := by
  let T : Finset A := {t,u,v}
  let U := Submodule.span F (T : Set A)
  have gen (z) (hz : z ∈ T) : z ≠ 0 ∧ D.IsoPresentAt d k z ∧ D.test k z = 0 := by
    have low : D.IsoLowSlot k z := by
      simp only [T,mem_insert,mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact ht
      · exact hu
      exact hv
    exact ⟨low.nz, low.present d, low.off⟩
  have safe : a ∉ U ∧ c ∉ U ∧ a+c ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact avoids_three hh ha hc hs ht hu hv at' au av ct cu cv st su sv ac as' cs dep
  have wt : t ∈ U := Submodule.subset_span (by simp [T])
  have wu : u ∈ U := Submodule.subset_span (by simp [T])
  have wv : v ∈ U := Submodule.subset_span (by simp [T])
  have zero : U.mkQ (t+u+v) = 0 :=
    (Submodule.Quotient.mk_eq_zero U).mpr (U.add_mem (U.add_mem wt wu) wv)
  rw [←dep,map_add] at zero
  have trans : U.mkQ s = U.mkQ (a+c) := add_left_cancel (zero.trans (double_zero _).symm)
  apply D.iso_no_seven hg hi ha.off hc.off T gen safe.1 safe.2.1 safe.2.2
  · exact D.iso_actual_mod (ha.present d)
  · exact D.iso_actual_mod (hc.present d)
  · exact D.iso_actual_mod pr
  · exact ⟨s,hs.present d,trans⟩
  · exact D.iso_actual_mod own
  · refine ⟨_,adj,?_⟩
    change U.mkQ (a+p+s) = U.mkQ (c+p)
    rw [map_add,trans,← map_add]
    congr 1
    rw [add_comm a p,add_assoc,← add_assoc a a,double_zero,zero_add,add_comm]
  exact D.iso_plus_mod other wt

end Reservations.Selection.System.Transfer.Isolated
#print axioms Reservations.Selection.System.Transfer.Isolated.circuit
