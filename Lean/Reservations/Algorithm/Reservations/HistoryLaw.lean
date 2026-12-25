import Reservations.HistoryBits

/-!
# Exact product law for unseen history symbols

The ordinary panel bits and the unused lower marks share one independent
binary basis. The orientation coordinates have the corresponding disjoint
index sets. We split off the unused coordinates in both finite sums.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity LocalBits
open scoped Classical
set_option maxHeartbeats 900000

variable {R I J A : Type} [AddCommGroup A] [Module F A]

abbrev Extended (R : Type) := Option (Option (Fin 4 ⊕ R))

def splitBits (R : Type) : (Extended R → F) ≃
    (Option (Option (Fin 4)) → F) × (R → F) where
  toFun w := (fun t => w (t.map fun v => v.map Sum.inl),fun i => w (some (some (.inr i))))
  invFun p
    | none => p.1 none
    | some none => p.1 (some none)
    | some (some (.inl i)) => p.1 (some (some i))
    | some (some (.inr i)) => p.2 i
  left_inv w := by funext t; rcases t with _|(_|(i|i)) <;> rfl
  right_inv p := by
    apply Prod.ext
    · funext t
      rcases t with _|(_|i) <;> rfl
    · rfl

def splitCoins (R : Type) : ((Fin 4 ⊕ R) → Bool) ≃ (Fin 4 → Bool) × (R → Bool) where
  toFun s := (fun i => s (.inl i),fun i => s (.inr i))
  invFun p := Sum.elim p.1 p.2
  left_inv s := by funext t; cases t <;> rfl
  right_inv _ := rfl

/-- 0 in state A, 1 for an active negative slot, 2 for an active positive slot. -/
def history (h : F) (s : Bool) : Fin 3 := if h = 0 then (if s then 2 else 1) else 0

def readJoint (g : Readout → (R → Fin 3) → ℝ) (w : Extended R → F)
    (s : (Fin 4 ⊕ R) → Bool) :=
  g (doubleRead (splitBits R w).1 (splitCoins R s).1)
    (fun i => history ((splitBits R w).2 i) ((splitCoins R s).2 i))

namespace System
variable [Fintype R]

theorem split_tally {X Y U Z : Type} [Fintype X] [Fintype Y] [Fintype U] [Fintype Z]
    (bits : (X → F) ≃ (U → F) × (R → F))
    (coins : (Y → Bool) ≃ (Z → Bool) × (R → Bool))
    (g : (U → F) → (Z → Bool) → (R → F) → (R → Bool) → ℝ) :
    tally (fun w s => g (bits w).1 (coins s).1 (bits w).2 (coins s).2) =
    tally (fun w s => tally (g w s)) := by
  calc
    _ = ∑ z : (U → F) × (R → F), ∑ y : (Z → Bool) × (R → Bool),
        g z.1 y.1 z.2 y.2 := by
      unfold tally
      refine Fintype.sum_equiv bits _ _ fun w => ?_
      exact Fintype.sum_equiv coins _ _ fun s => rfl
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      unfold tally
      refine sum_congr rfl fun w _ => ?_
      exact sum_comm

theorem joint_sum (g : Readout → (R → Fin 3) → ℝ) :
    tally (readJoint g) =
      tally (fun w s => tally (fun h t => g (doubleRead w s)
        (fun i => history (h i) (t i)))) := by
  exact split_tally (splitBits R) (splitCoins R)
    (fun w t h s => g (doubleRead w t) (fun i => history (h i) (s i)))

variable (D : System I J A) [Fintype J] {i j k l : J} {b c : Bool} {past : R → J}

theorem history_law (reg : D.Regular) (h : D.Track i j b c past)
    (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k) (hk : D.ht k < D.ht l)
    (e d : Bool) (sign : R → Bool)
    (parent : D.mark k = D.value i b + D.value j c)
    (child : D.mark l = D.value k d + D.value i b)
    (g : Readout → (R → Fin 3) → ℝ) :
    D.mean (fun x s => g (D.doublePanel l k i j e d b c x s)
      (fun v => history (x (D.mark (past v))) (decide (s (past v) = sign v)))) =
    tally (fun w s => tally (fun h t => g (doubleRead w s)
      (fun i => history (h i) (t i)))) / (1024 * 4^(Fintype.card R)) := by
  have p := D.oriented_table reg.complete (h.panel_fresh hi hj hk e d)
    _ (h.panel_orientation hi hj hk) (Sum.elim ![e,d,b,c] sign) (readJoint g)
  rw [joint_sum] at p
  have hz : (2:ℝ)^(Fintype.card (Extended R)+Fintype.card (Fin 4 ⊕ R)) =
      1024 * 4^(Fintype.card R) := by
    simp only [Extended,Fintype.card_option,Fintype.card_sum,Fintype.card_fin]
    rw [show 4+Fintype.card R+1+1+(4+Fintype.card R)=10+2*Fintype.card R by omega,
      pow_add,pow_mul]
    norm_num
  rw [hz] at p
  refine Eq.trans ?_ p
  apply congrArg D.mean
  funext x s
  have hv : D.value k (!d) = D.value k d + D.mark k := by
    rw [← D.partner k d,← add_assoc,double_zero,zero_add]
  have hc : decide (s k = !d) = !decide (s k = d) := by cases d <;> cases s k <;> rfl
  simp [readJoint,splitBits,splitCoins,doublePanel,doubleRead,symbol,observe,trackRows,
    pairRows,adjoin,hv,hc,parent,child]
  rfl

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.history_law
