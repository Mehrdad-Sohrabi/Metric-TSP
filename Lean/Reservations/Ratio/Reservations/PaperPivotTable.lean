import Reservations.PaperSpareSource

/-!
# The type-three C panel on its two zero witness bits

On the two zero tests, the upper witness is active. In layouts
310–321 flip its sign. In layouts 330–331 flip the two lower signs
together. In each pair the clipped payments sum to at least one.
All comparisons use exact integer table entries.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2400000

def pivotKey (h k : F) (a b c : Bool) :=
  1000 * digit 0 0 a + 100 * digit 0 h b + 10 * digit 0 0 (!a) + digit 0 k c

def pivotOther (L : Layout) (h k : F) (a b c : Bool) :=
  if number L < 330 then pivotKey h k (!a) b c else pivotKey h k a (!b) (!c)

theorem pivot_check (L : Layout) (hL : 300 ≤ number L) :
    ∀ (h k : F) (t a b c : Bool), 50000000000 ≤
      probe L t (pivotKey h k a b c) + probe L t (pivotOther L h k a b c) := by
  cases L <;> first | exact (absurd hL (by decide)) | decide +kernel

theorem pivot_read (L : Layout) (hL : 300 ≤ number L) (h k : F) (t a b c : Bool) :
    1 ≤ tableSource L ⟨0,0,t,pivotKey h k a b c⟩ +
      tableSource L ⟨0,0,t,pivotOther L h k a b c⟩ := by
  rw [table_C_probe,table_C_probe,←add_div,le_div_iff₀ (by norm_num),one_mul]
  exact_mod_cast pivot_check L hL h k t a b c

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {i : J}

def pivotPay (P : D.Doubled i) (j : Bool) (x : Mask A) (s : J → Bool) :=
  tableSource (Profile.double P).code ⟨0,0,(Profile.double P).zero != j,
    pivotKey (x (D.mark P.k)) (x (D.mark P.l))
      (decide (s P.i = P.d)) (decide (s P.k = P.b)) (decide (s P.l = P.c))⟩

def pivotFlip (P : D.Doubled i) (s : J → Bool) :=
  if number (Profile.double P).code < 330 then flip P.i s else flip P.k (flip P.l s)

theorem pivot_pair (P : D.Doubled i) (j : Bool) (x : Mask A) (s : J → Bool) :
    1 ≤ pivotPay P j x s + pivotPay P j x (pivotFlip P s) := by
  have h := pivot_read (Profile.double P).code (code_double P)
    (x (D.mark P.k)) (x (D.mark P.l)) ((Profile.double P).zero != j)
    (decide (s P.i = P.d)) (decide (s P.k = P.b)) (decide (s P.l = P.c))
  have n := D.ht_ne P.lt
  have m := D.ht_ne P.lt'
  by_cases c : number (Profile.double P).code < 330 <;>
    simpa only [pivotPay,pivotFlip,pivotOther,c,↓reduceIte,flip,n,m,n.symm,m.symm,
      P.ne,P.ne.symm,label_flip] using h

theorem pivot_pay_eq (P : D.Doubled i) (j : Bool) {x : Mask A} {s : J → Bool}
    (own : D.symbol x s i j = 5) (k : x (D.value P.k P.b) = 0) (l : x (D.value P.l P.c) = 0) :
    pivotPay P j x s = tableSource (Profile.double P).code ((Profile.double P).read x s) := by
  obtain ⟨a,_,_⟩ := symbol_five.mp own
  have hi : x (D.mark P.i) = 0 := by rw [P.parent,map_add,k,l,add_zero]
  have v : x (D.value P.i P.d) = 0 := by
    have e := a
    rw [P.left,map_add,k,add_zero] at e
    exact e
  have v' : x (D.value P.i (!P.d)) = 0 := (active_bit _ P.d hi).trans v
  have e : decide (s P.i = !P.d) = !decide (s P.i = P.d) := by
    cases b : s P.i <;> cases z : P.d <;> decide
  have addr := (addr_low_gen (Profile.double P) j x s).mpr own
  have key : ((Profile.double P).read x s).key =
      pivotKey (x (D.mark P.k)) (x (D.mark P.l))
        (decide (s P.i = P.d)) (decide (s P.k = P.b)) (decide (s P.l = P.c)) := by
    simp only [Profile.read,doublePanel,symbol,hi,k,l,v,v',e,pivotKey]
  unfold pivotPay
  rw [←key]
  change tableSource _ (decode ⟨((0:F), (0:F), (Profile.double P).zero != j),_⟩) = _
  rw [←addr]
  rfl

theorem pivotPay_read (P : D.Doubled i) (j : Bool) :
    D.Readable (D.ht i) (pivotPay P j) := by
  have h := (readable_mark (D:=D) P.k).mono (P.lt.trans P.top).le
  have k := (readable_mark (D:=D) P.l).mono (P.lt'.trans P.top).le
  have a := Readable.coin (D:=D) P.top
  have b := Readable.coin (D:=D) (P.lt.trans P.top)
  have c := Readable.coin (D:=D) (P.lt'.trans P.top)
  exact (h.comp₂ k Prod.mk).comp₂ (a.comp₂ (b.comp₂ c Prod.mk) Prod.mk)
    (fun u v => tableSource (Profile.double P).code ⟨0,0,(Profile.double P).zero != j,
      pivotKey u.1 u.2 (decide (v.1 = P.d)) (decide (v.2.1 = P.b)) (decide (v.2.2 = P.c))⟩)

variable [Fintype J]
theorem pivot_flip_mean (P : D.Doubled i) (f : Draw J A) :
    D.mean (fun x s => f x (pivotFlip P s)) = D.mean f := by
  unfold pivotFlip
  by_cases h : number (Profile.double P).code < 330
  · simp only [h,↓reduceIte]
    exact D.mean_flip P.i f
  simp only [h,↓reduceIte]
  rw [D.mean_flip P.l (fun x s => f x (flip P.k s)),D.mean_flip]

end Reservations.Selection.System.Transfer
