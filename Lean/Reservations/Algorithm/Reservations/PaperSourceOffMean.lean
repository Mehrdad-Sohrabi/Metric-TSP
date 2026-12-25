import Reservations.PaperSourceOffTable

/-!
# Applying the inactive-witness table on the residual B panel

Freeze only the lower donor's own entry. Its remaining readout lies
below that donor. Its stage mean is twice its mean on a zero lower
mark without conditioning the other slots. Under the exceptional
relation, a zero residual would force the first witness active.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1800000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {i j : J}

def frozen (p : D.Doubled i) (b : Bool) (x : Mask A) (s : J → Bool) : Readout :=
  ⟨1,0,(Profile.double p).zero != b,((Profile.double p).read x s).key⟩

theorem frozen_read (p : D.Doubled i) (b : Bool) : D.Readable (D.ht i) (frozen p b) := by
  have a := readable_symbol_le (D:=D) p.top p.d
  have c := readable_symbol_le (D:=D) (p.lt.trans p.top) p.b
  have e := readable_symbol_le (D:=D) p.top (!p.d)
  have g := readable_symbol_le (D:=D) (p.lt'.trans p.top) p.c
  exact ((a.comp₂ c Prod.mk).comp₂ (e.comp₂ g Prod.mk)
    (fun u v => (⟨1,0,(Profile.double p).zero != b,
      1000*u.1 + 100*u.2 + 10*v.1 + v.2⟩ : Readout)))

theorem frozen_eq (p : D.Doubled i) (b : Bool) (x : Mask A) (s : J → Bool)
    (he : D.symbol x s i b = 3) : frozen p b x s = (Profile.double p).read x s := by
  have a := (addr_lowB (Profile.double p) b x s).mpr he
  change decode ⟨((1:F),(0:F),(Profile.double p).zero != b),_⟩ = _
  rw [←a]
  rfl

theorem frozen_off (p : D.Doubled i) (b : Bool) (x : Mask A) (s : J → Bool)
    (he : x (D.mark p.i) = 0) :
    off_read (Profile.double p).code (frozen p b x s) = 0 := by
  have low : 3 ≤ D.symbol x s p.i p.d := by
    simp only [symbol,digit,he,zero_ne_one,↓reduceIte]
    split_ifs <;> decide
  have big : 3000 ≤ (frozen p b x s).key := by
    simp only [frozen,Profile.read,doublePanel]
    omega
  rw [off_read,ite_eq_right (not_lt.mpr big)]

variable [Fintype J]

theorem lower_stage_Y (reg : D.Regular) (hh : D.Distinct) (q : D.SinglePair j)
    (Y : Draw J A) (hy : D.Readable (D.ht q.i) Y) (C : Bool) :
    D.stageMean q.i q.b C false Y =
      2 * D.mean (fun x s => miss (D.mark q.i) x * Y x s) := by
  have hr : D.HighRows (D.ht q.i) ![D.value q.i q.b] :=
    highRows1 (D.top q.i q.b) le_rfl (D.bound q.i)
  have inj : Function.Injective ![q.i] := fun a c _ => Subsingleton.elim a c
  have hj : ∀ u, D.ht q.i ≤ D.ht (![q.i] u) := by intro u;fin_cases u; exact le_rfl
  let H : Draw J A := fun x s => lowerHigh q C (observe ![D.value q.i q.b] x) (s ∘ ![q.i])
  have split {W : Draw J A} (hw : D.Readable (D.ht q.i) W) :
      D.stageMean q.i q.b C false W =
      8 * (D.mean (fun x s => miss (D.mark q.i) x * W x s) * D.mean H) := by
    have rm : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark q.i) x) :=
      (Readable.mask (D.mark_lower q.i)).comp (fun a => ind (a=0))
    have rh := rm.comp₂ hw (fun a c => a*c)
    have eq (x : Mask A) (s : J → Bool) :
        D.stage q.i q.b C false x s * W x s = (miss (D.mark q.i) x * W x s) * H x s := by
      rw [stage_lower_split]
      unfold H miss
      ring
    rw [stageMean,funext fun x => funext (eq x)]
    exact congrArg ((8:ℝ) * ·) (D.mean_mul_readable rh hr ![q.i] inj hj (lowerHigh q C))
  have one := split (W:=fun _ _ => 1) (Readable.const 1)
  simp only [stage_one reg hh (D.chooseProfile hh q.i) q.b C,mul_one] at one
  rw [D.mean_ignore,D.miss_mean,D.fair_mark hh reg.complete] at one
  have hH : D.mean H = 1/4 := by linarith only [one]
  rw [split hy,hH]
  ring

theorem lower_off_B (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (w : OwnerPlan Z)
    (q : D.SinglePair j) (hpc : ¬D.pairedChild j)
    (top : D.Top (D.ht q.i) (D.mark q.k)) (p : D.Doubled q.i) (hp : Z q.i = .double p)
    (rel : D.mark q.i = row q + D.mark p.i)
    (hβ : (w.numbers j).β ≤ 8 * off_target (Profile.double p).code) (b C : Bool) :
    bSide w q b C := by
  let P := Profile.double p
  let Y : Draw J A := fun x s => off_read P.code (frozen p q.b x s)
  have hy : D.Readable (D.ht q.i) Y := (frozen_read p q.b).comp (off_read P.code)
  have point (x : Mask A) (s : J → Bool) :
      (Profile.single q).event 33 x s * Y x s ≤
      panelExcess (Profile.single q) 33 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
    by_cases e : ((Profile.single q).item x s).key = 33
    · have act := ((key33_iff q x s).mp e).1
      obtain ⟨on,_,neg⟩ := symbol_three.mp act
      have ji := q.earlier.trans q.below
      have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
        apply (readable_read (Z q.i)).2
        intro t ht
        have ne : t ≠ j := by intro eq;rw [eq] at ht;omega
        simp only [flip,ne,↓reduceIte]
      have le := src_ge_table_all Z w (D.ht_ne ji) on neg blind
        (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)
      rw [hp] at le
      apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
      unfold Y P off_read
      rw [frozen_eq p q.b x s act]
      split
      · exact le_min (tableSource_range _ _).2 (le_add_of_nonneg_of_le (w.src_range _ _ _ _ _).1 le)
      exact le_min zero_le_one (add_nonneg (w.src_range _ _ _ _ _).1 (w.src_range _ _ _ _ _).1)
    simp [panelExcess,Profile.event,ind,e]
  have own : D.stageMean q.i q.b false false (fun x s => off_read P.code (P.read x s)) =
      D.stageMean q.i q.b false false Y := by
    unfold stageMean
    congr 2
    funext x s
    rw [stage_addr P q.b false]
    by_cases a : D.symbol x s q.i q.b = 3
    · unfold Y P
      rw [frozen_eq p q.b x s a]
    have e := (addr_lowB P q.b x s).not.mpr a
    simp [e]
  have eq (x : Mask A) (s : J → Bool) :
      (1 - miss (row q) x) * (miss (D.mark q.i) x * Y x s) = miss (D.mark q.i) x * Y x s := by
    by_cases a : x (D.mark q.i) = 0
    · by_cases r : x (row q) = 0
      · rw [rel,map_add,r,zero_add] at a
        unfold Y P
        rw [frozen_off p q.b x s a]
        ring
      simp [miss,ind,r]
    simp [miss,ind,a]
  have ownLaw : (off_target P.code : ℝ)/64 ≤
      D.stageMean q.i q.b false false (fun x s => off_read P.code (P.read x s)) :=
    off_mean reg hh p q.b
  rw [own,lower_stage_Y reg hh q Y hy] at ownLaw
  have m : D.Readable (D.ht q.i) (fun x (_ : J → Bool) => miss (D.mark q.i) x) :=
    (Readable.mask (D.mark_lower q.i)).comp (fun y => ind (y=0))
  have bound := D.stage_mono j b C false point
  rw [stage_row_B reg hh q hpc (D.translate _ top q.b) Y
    (m.comp₂ hy (fun a c => a*c)),funext fun x => funext (eq x)] at bound
  unfold bSide Totals.takeB
  unfold P at ownLaw
  linarith only [ownLaw,bound,hβ]

end Reservations.Selection.System.Transfer
