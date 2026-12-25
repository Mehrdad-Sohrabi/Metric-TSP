import Reservations.ZeroNextFirst
/-!
# §13. A two-slot cographic obstruction

Contract two lower slots. A pair of further slots gives two independent
images unless the sums of the pairs agree. Either of four possible
representatives of each remaining point may be used.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
open Cover.CycleTree (Represents)
set_option maxHeartbeats 3100000
set_option linter.unusedSectionVars false
variable {I J V A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {p q d : Bool}


def pins (D : System I J A) (δ : J → Bool) (n : ℕ) (v w z : A) :=
  D.IsoPresentAt δ n z ∨ D.IsoPresentAt δ n (z + v) ∨
    D.IsoPresentAt δ n (z + w) ∨ D.IsoPresentAt δ n (z + (v+w))

theorem pin_two [Fintype I] {l : I → V × V} (hg : Represents l D.raw univ)
    (hh : D.Distinct) {n : ℕ} {v w a b u : A} {δ : J → Bool}
    (ha : D.IsoLowSlot n a) (hb : D.IsoLowSlot n b)
    (hv : D.IsoLowSlot n v) (hw : D.IsoLowSlot n w)
    (av : a ≠ v) (bv : b ≠ v) (aw : a ≠ w) (bw : b ≠ w)
    (ab : a ≠ b) (ne : a+b ≠ v+w)
    (top : D.test n u = 1) (pr : D.IsoPresentAt δ n u)
    (pab : pins D δ n v w (a+b))
    (pa : pins D δ n v w (a+u)) (pb : pins D δ n v w (b+u))
    (all : pins D δ n v w (a+b+u)) : False := by
  let T : Finset A := {v,w}
  let U := Submodule.span F (T : Set A)
  have occ (x) (h : x ∈ T) : x ≠ 0 ∧ D.IsoPresentAt δ n x ∧ D.test n x = 0 := by
    have slot : D.IsoLowSlot n x := by
      simp only [T,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl
      · exact hv
      exact hw
    exact ⟨slot.nz,slot.present δ,slot.off⟩
  have avoid {z : A} (nz : z ≠ 0) (nv : z ≠ v) (nw : z ≠ w)
      (ns : z ≠ v+w) : z ∉ U := by
    simp only [U,T,Finset.coe_insert,Finset.coe_singleton]
    exact iso_skip_pair nz nv nw ns
  have tab := avoid (z:=a+b) (fun e => ab (add_right_cancel (e.trans (double_zero _).symm)))
    (hv.no_sum hh ha hb).symm (hw.no_sum hh ha hb).symm ne
  have kv : v ∈ U := Submodule.subset_span (by simp [T])
  have kw : w ∈ U := Submodule.subset_span (by simp [T])
  have applyPins {z} (h : pins D δ n v w z) : D.IsoModAt δ n U z := by
    rcases h with h|h|h|h
    · exact D.iso_actual_mod h
    · exact D.iso_plus_mod h kv
    · exact D.iso_plus_mod h kw
    exact D.iso_plus_mod h (U.add_mem kv kw)
  exact D.iso_no_seven hg top ha.off hb.off T occ
    (avoid ha.nz av aw (ha.no_sum hh hv hw)) (avoid hb.nz bv bw (hb.no_sum hh hv hw)) tab
    (D.iso_actual_mod (ha.present δ)) (D.iso_actual_mod (hb.present δ))
    (D.iso_actual_mod pr) (applyPins pab) (applyPins pa) (applyPins pb) (applyPins all)

end Reservations.Selection.System.Transfer.ZeroData

#print axioms Reservations.Selection.System.Transfer.ZeroData.pin_two
