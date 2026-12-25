import Reservations.ZeroTodayFair

/-!
# §13. Four tickets with a cycle of pairwise tests

Use only the two within-side pairs and a matching across the sides.
With three or four available tickets the right-hand side is one.
With two, it is enough to check independence along the cycle.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 2800000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j M u c f : J} {p a b d e : Bool}

namespace Signs

theorem cycle {w x y z : Event J}
    (tw : Toggles w M) (tx : Toggles x M) (ty : Toggles y M) (tz : Toggles z M)
    (wx : Separate w x) (wy : Separate w y) (xz : Separate x z) (yz : Separate y z)
    (P Q R S : Prop) :
    chance (fun t => P ∧ w t ∨ Q ∧ x t ∨ R ∧ y t ∨ S ∧ z t) +
      (ind (P ∧ Q) + ind (P ∧ R) + ind (Q ∧ S) + ind (R ∧ S))/4 ≤
      (ind P + ind Q + ind R + ind S)/2 := by
  by_cases h : P <;> by_cases l : Q <;> by_cases r : R <;> by_cases t : S <;>
    simp only [h,l,r,t,not_false_eq_true,true_and,false_and,true_or,false_or,or_false,
      ind_oneP True.intro,ind_zeroP (not_false),chance_empty,
      half tw,half tx,half ty,half tz,two tw tx wx,two tw ty wy,two tx tz xz,two ty tz yz]
  all_goals norm_num
  all_goals first | exact bound _ | (apply le_trans (add_le_add_left (bound _) _); norm_num)

theorem toggle_top (mu : M ≠ u) (mc : M ≠ c) (p a b : Bool) :
    Toggles (evenSigns M u c p a b) M := by
  intro s
  have he : pop (decide (s M = p)) + pop (decide ((!s M) = p)) = 1 := by
    cases p <;> cases h : s M <;> simp [pop]
  simp only [evenSigns,Nat.even_iff,flip,mu.symm,mc.symm,↓reduceIte]
  omega

theorem separate_lower (cm : c ≠ M) (cu : c ≠ u) (cf : c ≠ f) (p a b d e : Bool) :
    Separate (evenSigns M u c p a b) (evenSigns M u f p d e) := by
  refine ⟨c,?_,?_⟩
  · intro s
    have he : pop (decide (s c = b)) + pop (decide ((!s c) = b)) = 1 := by
      cases b <;> cases h : s c <;> simp [pop]
    simp only [evenSigns,Nat.even_iff,flip,cm.symm,cu.symm,↓reduceIte]
    omega
  intro s
  simp only [evenSigns,flip,cm.symm,cu.symm,cf.symm,↓reduceIte]

theorem separate_upper {v : J} (um : u ≠ M) (uc : u ≠ c) (uf : u ≠ f) (uv : u ≠ v)
    (p a b q d e : Bool) :
    Separate (evenSigns M u c p a b) (evenSigns M v f q d e) := by
  refine ⟨u,?_,?_⟩
  · intro s
    have he : pop (decide (s u = a)) + pop (decide ((!s u) = a)) = 1 := by
      cases a <;> cases h : s u <;> simp [pop]
    simp only [evenSigns,Nat.even_iff,flip,um.symm,uc.symm,↓reduceIte]
    omega
  intro s
  simp only [evenSigns,flip,um.symm,uf.symm,uv.symm,↓reduceIte]

end Signs

def ticketMask (B : Arm D j M p) (x : Mask A) : Prop :=
  x (D.mark M) = 0 ∧ x (D.mark B.u) = 0 ∧ x (D.mark B.t) = 0 ∧ x (remRow D j M p) ≠ 0

def ticketSign (B : Arm D j M p) := evenSigns M B.u B.t p B.a B.b

theorem ticket_parts (B : Arm D j M p) (x : Mask A) (s : J → Bool) :
    takes B x s ↔ ticketMask B x ∧ ticketSign B s :=
  ⟨fun h => ⟨⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩,h.2.2.2.2⟩,
    fun h => ⟨h.1.1,h.1.2.1,h.1.2.2.1,h.1.2.2.2,h.2⟩⟩

theorem ht_ne {u v : J} (h : D.ht u < D.ht v) : u ≠ v := fun e => h.ne (congrArg D.ht e)

theorem sign_top (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p) :
    Signs.Toggles (ticketSign B) M :=
  Signs.toggle_top (ht_ne (arm_lt top B)).symm (ht_ne (B.lt.trans (arm_lt top B))).symm _ _ _

theorem sign_side (top : D.Top (D.ht M) (D.mark j)) (B C : Arm D j M p)
    (ne : B.t ≠ C.t) : Signs.Separate (ticketSign B) (ticketSign C) := by
  unfold ticketSign
  rw [←B.same_top C]
  exact Signs.separate_lower (ht_ne (B.lt.trans (arm_lt top B))) (ht_ne B.lt) ne _ _ _ _ _

theorem sign_cross (top : D.Top (D.ht M) (D.mark j)) (B : Arm D j M p)
    (C : Arm D j M (!p)) (lt : D.ht C.u < D.ht B.u) :
    Signs.Separate (ticketSign B) (ticketSign C) :=
  Signs.separate_upper (ht_ne (arm_lt top B)) (ht_ne B.lt).symm
    (ht_ne (C.lt.trans lt)).symm (ht_ne lt).symm _ _ _ _ _ _

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.Signs.cycle
