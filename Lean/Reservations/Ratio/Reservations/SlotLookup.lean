import Reservations.PanelPrice

/-!
# Totality of slot lookup and validity of all actual transitions

The support argument does not need regularity of the mask distribution.
It holds pointwise for every linear functional, including degenerate
ones, and every fixed assignment of the slot coins.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed Signed.Table LocalBits
open scoped Classical
set_option maxHeartbeats 900000

theorem list_in_table (L : Layout) (i : ℕ) (s : Bool) (hi : i ≤ 2) :
    (number L,i,s,entries L i s) ∈ panelTables := by
  apply List.mem_of_getElem? (i := L.ctorIdx*6 + 2*i + if s then 1 else 0)
  cases L <;> interval_cases i <;> cases s <;> rfl

def retrieve (L : Layout) (o : Readout) :=
  lookup (table L (encode o).1) o.key

theorem check_retrieve (L : Layout) (o : Readout)
    (ok : encode o ∈ Checked.addresses (table L)) :
    let c := retrieve L o
    let i := state (encode o).1
    let s := rightBit (encode o).1
    c.key = o.key ∧ validCell (number L) i s c = true ∧
      (number L = 0 ∨ checkTransition (number L) i s c = true) := by
  let u := (encode o).1
  have h : o.key ∈ ((table L u).map Cell.key).toFinset := (mem_sigma.mp ok).2
  obtain ⟨c,hc,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have he : retrieve L o = c := by
    unfold retrieve
    rw [← eq]
    exact lookup_mem (actual_checked L) u hc
  have hs : state u ≤ 2 := by unfold state; split_ifs <;> decide
  have hx := full_panel_verification _ (list_in_table L (state u) (rightBit u) hs)
  dsimp only at hx ⊢
  rw [he]
  refine ⟨eq,?_,?_⟩
  · have hv := hx.1
    simp only [validPanel,Bool.and_eq_true] at hv
    exact List.all_eq_true.mp hv.1.2 c hc
  · exact hx.2.imp_right (fun hall => List.all_eq_true.mp hall c hc)

namespace System.Profile
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j : J}

theorem address (p : D.Profile j) (x : Mask A) (s : J → Bool) :
    encode (p.read x s) ∈ Checked.addresses (table p.code) := by
  cases p with
  | empty no =>
    exact zero_model.covers (T := table .l000) (actual_checked .l000)
      (x (D.value j false),x (D.mark j),decide (s j = false))
  | single h =>
    let L := (Profile.single h).code
    have lo : 0 < number L := by simp only [L,code]; split <;> decide
    have hi : number L < 300 := by simp only [L,code]; split <;> decide
    let b : SBits := observe (D.singleRows j h.i h.k h.zero h.b h.c) x
    let t : SCoins := ![decide (s j = h.zero),decide (s h.i = h.b),decide (s h.k = h.c)]
    have eq : (Profile.single h).read x s = singleObs (b,t) := by
      simp [read,singlePanel,singleObs,singleRead,symbol,b,t,observe,singleRows,pairRows,adjoin,h.pair]
    rw [eq]
    exact (single_model lo hi).covers (actual_checked L) _
  | double h =>
    let L := (Profile.double h).code
    have lo : 300 ≤ number L := by simp only [L,code,doubleCode]; split_ifs <;> decide
    let b : DBits := observe (D.doubleRows j h.i h.k h.l h.zero h.d h.b h.c) x
    let t : DCoins := ![decide (s j = h.zero),decide (s h.i = h.d),
      decide (s h.k = h.b),decide (s h.l = h.c)]
    have eq : (Profile.double h).read x s = doubleObs (b,t) := by
      have hv : D.value h.i (!h.d) = D.value h.i h.d + D.mark h.i := by
        rw [← D.partner h.i h.d,← add_assoc,double_zero,zero_add]
      have hc : decide (s h.i = !h.d) = !decide (s h.i = h.d) := by
        cases h.d <;> cases s h.i <;> rfl
      simp [read,doublePanel,doubleObs,doubleRead,symbol,b,t,observe,doubleRows,
        singleRows,pairRows,adjoin,hv,hc,h.parent,h.left]
    rw [eq]
    exact (double_model lo).covers (actual_checked L) _

theorem transition (p : D.Profile j) (x : Mask A) (s : J → Bool) :
    let o := p.read x s
    let c := retrieve p.code o
    let i := state (encode o).1
    let r := rightBit (encode o).1
    c.key = o.key ∧ validCell (number p.code) i r c = true ∧
      (number p.code = 0 ∨ checkTransition (number p.code) i r c = true) :=
  check_retrieve _ _ (p.address x s)

end System.Profile
end Reservations.Selection
#print axioms Reservations.Selection.System.Profile.transition
