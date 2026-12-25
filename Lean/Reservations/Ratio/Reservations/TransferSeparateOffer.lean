import Reservations.TransferSeparatePay

/-!
# Splitting off the first seven sixteenths

Averaging the sign at w supplies the base mean. The residual test
only involves the lower panel and the possible sign at w.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.Separate
open Finset Parity LocalBits Signed Signed.Table Classical Joint
set_option maxHeartbeats 1750000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    {j i k M : J} {q : D.SinglePair j} {a : A}

variable [Fintype J] {Z : D.Family} {P : OwnerPlan Z}
namespace Frame
variable (g : Frame q) (U : Window q)

def base : Draw J A := fun x s =>
  if x g.w = 0 then (if g.win x s then 1 else 1/2) else 0

theorem base_mean : U.mu g.base = 7/16 := by
  have e : avg g.p.i g.p.b g.base = fun x _ =>
      7/16 + 7/16 * char g.w x - 1/16 * char g.T x - 1/16 * char (g.w+g.T) x := by
    funext x s
    rw [char_add]
    rcases binary (x g.w) with a|a <;> rcases binary (x g.T) with b|b <;>
      simp only [avg,base,win,char,a,b,writeBit] <;> cases g.p.b <;> norm_num
  rw [← U.average (g.freeLower U.hh) g.p.b,e]
  simp only [U.minus,U.plus,U.times,U.const]
  have a := g.zeroW U
  have b := g.zeroMark U
  have c := g.zeroWT U
  unfold Window.coeff at a b c
  rw [a,b,c]
  ring

def rebate (w : F) (win : Bool) (A₀ : ℝ) (protectedAt : Bool) : ℝ :=
  if w = 0 then
    if win then (if protectedAt then (A₀-1)/2 else 0)
    else A₀/2
  else A₀

theorem offer (gd : Good g P) (Y : Draw J A) (B : Mask A → (J → Bool) → Bool)
    (hy : ∀ x s t, ((Profile.single q).item x s).key = U.key →
      Y x s ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c t s))
    (hb : ∀ x s, ((Profile.single q).item x s).key = U.key → B x s = false →
      ¬ (Z g.L).protectedAt x (writeBit g.p.k g.p.c false s)) :
    7/16 + U.mu (fun x s => rebate (x g.w) (decide (g.win x s)) (Y x s) (B x s))
       ≤ U.mu (original q P) := by
  rw [← g.base_mean U,← U.plus,← U.average (g.freeUpper U.hh) g.p.c (original q P)]
  apply U.mono
  intro x s on
  have always (t : Bool) : Y x s ≤ original q P x (writeBit g.p.k g.p.c t s) := by
    rw [g.sides_clip]
    exact (hy x s t on).trans (le_min (P.src_range _ _ _ _ _).2
      (le_add_of_nonneg_left (P.src_range _ _ _ _ _).1))
  unfold avg base rebate
  by_cases hit : x g.w = 0
  swap
  · simp only [ite_eq_right hit]
    linarith only [always true,always false]
  simp only [ite_eq_left hit]
  by_cases win : g.win x s
  · simp only [win,decide_true,↓reduceIte]
    have a := g.positive U gd on hit true (.inl ⟨win,rfl⟩)
    cases b : B x s
    · have f := g.positive U gd on hit false (.inr (.inr ⟨win,rfl,hb x s on b⟩))
      norm_num
      linarith
    norm_num
    linarith only [a,always false]
  simp only [win,decide_false,Bool.false_eq_true,↓reduceIte]
  linarith only [always true,g.positive U gd on hit false (.inr (.inl ⟨win,rfl⟩))]

theorem lower_offer (gd : Good g P) (no : ¬D.Represented (D.mark g.L))
    (Y : Draw J A) (hy : ∀ x s t, ((Profile.single q).item x s).key = U.key →
      x g.w ≠ 0 → Y x s ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c t s)) :
    7/16 + U.mu (fun x s => ind (x g.w ≠ 0) * Y x s) ≤ U.mu (original q P) := by
  let X : Draw J A := fun x s => ind (x g.w ≠ 0) * Y x s
  have hx : ∀ x s t, ((Profile.single q).item x s).key = U.key →
      X x s ≤ P.src j g.L g.l x (writeBit g.p.k g.p.c t s) := by
    intro x s t on
    by_cases e : x g.w = 0
    · simp only [X,ind,ite_eq_right (not_not.mpr e),zero_mul]
      exact (P.src_range _ _ _ _ _).1
    simpa [X,ind,e] using hy x s t on e
  refine le_trans ?_ (g.offer U gd X (fun _ _ => false) hx
    (fun _ _ _ _ => zero_not_protected (no_code no)))
  refine add_le_add le_rfl (U.mono ?_)
  intro x s _
  by_cases e : x g.w = 0
  · simp [X,ind,rebate,e]
  simp [X,ind,rebate,e]

theorem at_top (gd : Good g P) (no : ¬D.Represented (D.mark g.L))
    (hfr : FullRegimeNeed P) (eq : D.ht g.p.i = level D g.L) :
    1/2 ≤ U.mu (original q P) := by
  have e : U.mu (fun x _ => miss g.w x) = 1/2 := by
    have a := g.zeroW U
    unfold Window.coeff at a
    have z (x : Mask A) : miss g.w x = 1/2 * (1+char g.w x) := by rw [miss_char];ring
    simp only [z,U.times,U.plus,U.const,a]
    norm_num
  rw [← e,← U.average (g.freeUpper U.hh) g.p.c (original q P)]
  refine U.mono ?_
  intro x s on
  unfold avg
  by_cases hit : x g.w = 0
  swap
  · have nn (t : Bool) : 0 ≤ original q P x (writeBit g.p.k g.p.c t s) := by
      unfold original clipSum
      exact le_min zero_le_one (add_nonneg (P.src_range _ _ _ _ _).1 (P.src_range _ _ _ _ _).1)
    rw [miss,ind_zeroP hit]
    exact mul_nonneg (by norm_num) (add_nonneg (nn _) (nn _))
  rw [miss,ind_oneP hit]
  by_cases win : g.win x s
  · have a := g.positive U gd on hit true (.inl ⟨win,rfl⟩)
    have b := g.positive U gd on hit false (.inr (.inr ⟨win,rfl,zero_not_protected (no_code no)⟩))
    linarith only [a,b]
  have f := g.positive U gd on hit false (.inr (.inl ⟨win,rfl⟩))
  have a : 1 ≤ original q P x (writeBit g.p.k g.p.c true s) := by
    rw [g.sides_clip]
    refine le_min le_rfl (le_trans ?_ (le_add_of_nonneg_left (P.src_range _ _ _ _ _).1))
    obtain ⟨_,_,al,nl⟩ := g.sides_active U on
    have h := zero_le_src U.reg U.hh gd.readable g.l g.belowL (no_code no) al
      (s:=writeBit g.p.k g.p.c true s) (by rw [readOther (g.diff U.hh).symm];exact nl)
    refine le_trans ?_ h
    have top : D.Top (D.ht g.p.i) (D.mark g.L) := by rw [eq];exact D.height_top U.reg (U.hh.nz _)
    exact (hfr _ _ g.p.b _ _ (no_code no) top al (by
      rw [map_add,al,zero_add];exact hit) (not_not.mp (fun h => win (Or.inl h)))).ge
  linarith only [a,f]

end Frame

end Reservations.Selection.System.Transfer.Separate

#print axioms Reservations.Selection.System.Transfer.Separate.Frame.at_top
