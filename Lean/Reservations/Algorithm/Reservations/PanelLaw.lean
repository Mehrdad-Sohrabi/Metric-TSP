import Reservations.PanelBits
import Reservations.Signed

/-!
# The local panel law and the table keys

A lookup receives the mark bit, the first own slot's bit and orientation
and the key of the lower slots. An arbitrary lookup function has the
same mean as its explicit finite sum over five or six independent bits
and three or four independent orientations.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity LocalBits
open scoped Classical
set_option maxHeartbeats 350000

def digit (a h : F) (s : Bool) : ℕ :=
  if h = 1 then (if a = 0 then 1 else 2)
  else if a = 1 then (if s then 4 else 3) else (if s then 6 else 5)

theorem digit_partner : ∀ (a h : F) (s : Bool),
    Signed.Table.partner (digit a h s) = digit (a+h) h (!s) := by decide

theorem digit_bit : ∀ (a h : F) (s : Bool),
    Signed.Table.bit (digit a h s) = decide (a = 1) := by decide

theorem digit_range : ∀ (a h : F) (s : Bool),
    1 ≤ digit a h s ∧ digit a h s ≤ 6 := by decide

structure Readout where
  own : F
  mark : F
  orientation : Bool
  key : ℕ

def singleRead (w : Option (Fin 4) → F) (s : Fin 3 → Bool) : Readout :=
  ⟨w none,w (some 0)+w (some 2),s 0,
    10 * digit (w (some 0)) (w (some 1)) (s 1) +
    digit (w (some 2)) (w (some 3)) (s 2)⟩

def doubleRead (w : Option (Option (Fin 4)) → F) (s : Fin 4 → Bool) : Readout :=
  let a := w (some (some 0))
  let b := w (some (some 2))
  let t := w (some none)
  ⟨w none,t+a,s 0,
    1000 * digit t (a+b) (s 1) + 100 * digit a (w (some (some 1))) (s 2) +
    10 * digit (t+(a+b)) (a+b) (!(s 1)) + digit b (w (some (some 3))) (s 3)⟩

namespace System
variable {I J A U R : Type} [AddCommGroup A] [Module F A] (D : System I J A) [Fintype J]

def tally [Fintype U] [Fintype R] (g : (R → F) → (U → Bool) → ℝ) :=
  ∑ w,∑ t,g w t

theorem oriented_table [Fintype U] [Fintype R] (complete : D.Coordinates)
    {r : R → A} (fresh : D.Fresh r) (j : U → J) (hj : Function.Injective j)
    (b : U → Bool) (g : (R → F) → (U → Bool) → ℝ) :
    D.mean (fun x s => g (observe r x) (fun i => decide (s (j i) = b i))) =
      tally g/((2:ℝ)^(Fintype.card R+Fintype.card U)) := by
  let f := fun w (t : U → Bool) => g w (fun i => decide (t i = b i))
  change D.mean (fun x s => f (observe r x) (s ∘ j)) = _
  rw [D.local_table complete fresh j hj f]
  apply congrArg₂ (· / ·)
  swap
  · simp [samples,F,ZMod.card,pow_add]
  unfold tally
  refine sum_congr rfl fun w _ => ?_
  have eq : f w = fun t => g w (rotate (fun i => !b i) t) := by
    funext t
    apply congrArg (g w)
    funext i
    cases h : b i <;> cases h' : t i <;> simp [rotate,h,h']
  rw [eq]
  exact Equiv.sum_comp _ _

def symbol (x : Mask A) (s : J → Bool) (i : J) (b : Bool) :=
  digit (x (D.value i b)) (x (D.mark i)) (decide (s i = b))

def singlePanel (k i j : J) (d b c : Bool) (x : Mask A) (s : J → Bool) : Readout :=
  ⟨x (D.value k d),x (D.mark k),decide (s k = d),
    10*D.symbol x s i b + D.symbol x s j c⟩

def doublePanel (l k i j : J) (e d b c : Bool) (x : Mask A) (s : J → Bool) : Readout :=
  ⟨x (D.value l e),x (D.mark l),decide (s l = e),
    1000*D.symbol x s k d + 100*D.symbol x s i b +
      10*D.symbol x s k (!d) + D.symbol x s j c⟩

omit [Fintype J] in
theorem classify3 {i j k : J} (ne : i ≠ j) (hi : D.ht i < D.ht k)
    (hj : D.ht j < D.ht k) : Function.Injective ![k,i,j] := by
  have u := hi.ne
  have v := hj.ne
  have i' : i ≠ k := fun e => u (congrArg D.ht e)
  have j' : j ≠ k := fun e => v (congrArg D.ht e)
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all

omit [Fintype J] in
theorem classify4 {i j k l : J} (ne : i ≠ j)
    (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k) (hk : D.ht k < D.ht l) :
    Function.Injective ![l,k,i,j] := by
  have i' : i ≠ k := fun e => hi.ne (congrArg D.ht e)
  have j' : j ≠ k := fun e => hj.ne (congrArg D.ht e)
  have k' : k ≠ l := fun e => hk.ne (congrArg D.ht e)
  have i'' : i ≠ l := fun e => (hi.trans hk).ne (congrArg D.ht e)
  have j'' : j ≠ l := fun e => (hj.trans hk).ne (congrArg D.ht e)
  intro a b he
  fin_cases a <;> fin_cases b <;> simp_all

theorem single_law (reg : D.Regular) (h : D.Distinct)
    {k i j : J} (ne : i ≠ j) (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (d b c : Bool) (eq : D.mark k = D.value i b + D.value j c) (g : Readout → ℝ) :
    D.mean (fun x s => g (D.singlePanel k i j d b c x s)) =
    tally (fun w t => g (singleRead w t))/256 := by
  have p := D.oriented_table reg.complete (D.single_fresh h ne hi hj d b c)
    ![k,i,j] (D.classify3 ne hi hj) ![d,b,c] (fun w t => g (singleRead w t))
  norm_num [Fintype.card_option] at p
  refine Eq.trans ?_ p
  apply congrArg D.mean
  funext x s
  simp [singlePanel,singleRead,symbol,observe,singleRows,pairRows,adjoin,eq]
  rfl

theorem double_law (reg : D.Regular) (h : D.Distinct)
    {l k i j : J} (ne : i ≠ j) (hi : D.ht i < D.ht k) (hj : D.ht j < D.ht k)
    (hk : D.ht k < D.ht l) (e d b c : Bool)
    (parent : D.mark k = D.value i b + D.value j c)
    (child : D.mark l = D.value k d + D.value i b) (g : Readout → ℝ) :
    D.mean (fun x s => g (D.doublePanel l k i j e d b c x s)) =
    tally (fun w t => g (doubleRead w t))/1024 := by
  have p := D.oriented_table reg.complete (D.double_fresh h ne hi hj hk e d b c)
    ![l,k,i,j] (D.classify4 ne hi hj hk) ![e,d,b,c] (fun w t => g (doubleRead w t))
  norm_num [Fintype.card_option] at p
  refine Eq.trans ?_ p
  apply congrArg D.mean
  funext x s
  have hv : D.value k (!d) = D.value k d + D.mark k := by
    rw [← D.partner k d,← add_assoc,double_zero,zero_add]
  have hc : decide (s k = !d) = !decide (s k = d) := by cases d <;> cases s k <;> rfl
  simp [doublePanel,doubleRead,symbol,observe,doubleRows,singleRows,pairRows,adjoin,
    hv,hc,parent,child]
  rfl

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.single_law
#print axioms Reservations.Selection.System.double_law

namespace Reservations.Selection
open Finset Parity Signed.Table

theorem valid_labels (u v h k : F) (s t : Bool) :
    validPair (digit u h s) (digit v k t) (decide (u+v=1)) = true := by
  obtain ⟨a,b⟩ := digit_range u h s
  obtain ⟨c,d⟩ := digit_range v k t
  have e : ∀ x y : F, (decide (x = 1) != decide (y = 1)) = decide (x+y = 1) := by decide
  simp [validPair,digit_bit,a,b,c,d,e]

theorem single_valid (L : ℕ) (hl : 0 < L) (ll : L < 300)
    (w : Option (Fin 4) → F) (s : Fin 3 → Bool) :
    validKey L (decide ((singleRead w s).mark=1)) (singleRead w s).key = true := by
  have aux (u v : ℕ) (h : v ≤ 6) : (10*u+v)/10 = u ∧ (10*u+v)%10 = v := by omega
  unfold singleRead
  simp only [validKey,beq_iff_eq,hl.ne',ite_false,ll,ite_true]
  rw [(aux _ _ (digit_range _ _ _).2).1,(aux _ _ (digit_range _ _ _).2).2]
  exact valid_labels _ _ _ _ _ _

theorem double_valid (L : ℕ) (hl : 300 ≤ L)
    (w : Option (Option (Fin 4)) → F) (s : Fin 4 → Bool) :
    validKey L (decide ((doubleRead w s).mark=1)) (doubleRead w s).key = true := by
  have split (u v t z : ℕ) (hv : v ≤ 6) (ht : t ≤ 6) (hz : z ≤ 6) :
      let k := 1000*u + 100*v + 10*t + z
      k/1000 = u ∧ k/100%10 = v ∧ k/10%10 = t ∧ k%10 = z := by
    dsimp
    omega
  let a := w (some (some 0))
  let b := w (some (some 2))
  let t := w (some none)
  have eq := split (digit t (a+b) (s 1)) _ _ _
    (digit_range a (w (some (some 1))) (s 2)).2 (digit_range (t+(a+b)) (a+b) (!(s 1))).2
    (digit_range b (w (some (some 3))) (s 3)).2
  have h0 : L ≠ 0 := by omega
  simp only [doubleRead,validKey,beq_iff_eq,h0,ite_false,hl.not_gt]
  rw [eq.1,eq.2.1,eq.2.2.1,eq.2.2.2,digit_partner]
  have key : t+(a+b)+b = t+a := by rw [add_assoc,add_assoc,double_zero,add_zero]
  have hh := valid_labels (t+(a+b)) b (a+b) (w (some (some 3))) (!(s 1)) (s 3)
  rw [key] at hh
  simp
  exact ⟨valid_labels _ _ _ _ _ _,hh⟩
end Reservations.Selection
