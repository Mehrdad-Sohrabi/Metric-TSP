import Reservations.Changes

/-!
# Reading a table key in any conditional state

Fix the common bit and the sign of a given slot. The conversion to the
two stored orientation columns is explicit and applies to either slot.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1200000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

def Profile.atStage (p : D.Profile j) (b C pos : Bool) : Data :=
  (if C then 0 else 1,0,(p.zero ^^ b) ^^ pos)

theorem Profile.stage_read (p : D.Profile j) (b C pos : Bool) (x : Mask A) (s : J → Bool) :
    D.stage j b C pos x s = ind (p.addr x s = p.atStage b C pos) := by
  rw [p.addr_val,stage]
  by_cases hm : x (D.mark j) = 0
  · have he : x (D.value j b) = x (D.value j p.zero) := by
      have eq : x (D.value j true) = x (D.value j false) :=
        add_right_cancel (by rw [← map_add,D.partner,Bool.not_true,hm,double_zero])
      cases b <;> cases p.zero <;> first | rfl | exact eq | exact eq.symm
    have hv : decide (x (D.value j p.zero) = 0) = C ↔
        x (D.value j p.zero) = (if C then 0 else 1) := by
      rcases binary (x (D.value j p.zero)) with e|e <;> cases C <;> simp [e]
    have hs : decide (s j = b) = pos ↔ decide (s j = p.zero) = ((p.zero ^^ b) ^^ pos) := by
      cases s j <;> cases b <;> cases p.zero <;> cases pos <;> decide
    simp only [ind,he,hm,hv,hs,atStage,Prod.mk.injEq,true_and]
  · simp [ind,hm,atStage]

theorem key_average (L : Layout) (u : Data) (g : ℕ → ℝ) :
    8*average L (fun o => ind ((encode o).1 = u) * g o.key) =
    (∑ k ∈ Checked.keys (table L) u,
      (Signed.Table.multiplicity (number L) k:ℝ)*g k) / assignmentCount (number L) := by
  unfold average
  rw [sum_eq_single u]
  · simp only [decode,encode,ind,ite_true,one_mul]
    ring
  · intro v _ hv
    simp [decode,encode,ind,hv]
  · simp

variable [Fintype J]

theorem Profile.key_mean (p : D.Profile j) (g : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (f : ℕ → ℝ) :
    D.stageMean j b C pos (fun x s => f (p.item x s).key) =
    (∑ k ∈ Checked.keys (table p.code) (p.atStage b C pos),
      (Signed.Table.multiplicity (number p.code) k:ℝ)*f k) / assignmentCount (number p.code) := by
  have eq (x s) := (p.transition x s).1
  have he : (fun x s => D.stage j b C pos x s * f (p.item x s).key) =
      fun x s => ind ((encode (p.read x s)).1 = p.atStage b C pos) * f (p.read x s).key := by
    funext x s
    rw [p.stage_read]
    exact congrArg (_ * ·) (congrArg f (eq x s))
  rw [stageMean,he,p.average_price g hh
    (fun o => ind ((encode o).1 = p.atStage b C pos) * f o.key),key_average]

theorem Profile.stage_const (p : D.Profile j) (g : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (v : ℝ) :
    D.stageMean j b C pos (fun _ _ => v) = v := by
  have h := p.key_mean g hh b C pos (fun _ => v)
  rw [← sum_mul,← Nat.cast_sum,(actual_checked _).keys_paid] at h
  have hn : (assignmentCount (number p.code) : ℝ) ≠ 0 := by
    unfold assignmentCount
    split_ifs <;> norm_num
  rw [h]
  field_simp

theorem Profile.stage_key (p : D.Profile j) (g : D.Regular) (hh : D.Distinct)
    (b C pos : Bool) (k : ℕ)
    (hk : k ∈ Checked.keys (table p.code) (p.atStage b C pos)) :
    D.stageMean j b C pos (fun x s => ind ((p.item x s).key = k)) =
    (Signed.Table.multiplicity (number p.code) k:ℝ)/assignmentCount (number p.code) := by
  rw [p.key_mean g hh _ _ _ (fun t => ind (t = k))]
  simp [ind,hk]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.stage_key
