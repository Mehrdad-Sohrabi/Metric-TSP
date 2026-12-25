import Reservations.WeightedRate

/-!
# Monotone interpolation of the two negative C entries

The increase uses the actual capacity at each sample. Its unconditional
effect on the mark is minus one twentieth of the common conditional
target. Each slot gains one fortieth of that same target.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

namespace System
theorem Panel.Local.increase {B C : Panel A} (h : B.Local D) (sign : C.sign = B.sign)
    (lo : ∀ a, B.err a ≤ C.err a) (hi : ∀ a, C.err a ≤ 3/2) : C.Local D := by
  have split (a : A) (ha : C.single a) : B.single a := lt_of_le_of_lt (lo a) ha
  have pair (j : J) : B.pairSum D j ≤ C.pairSum D j := add_le_add (lo _) (lo _)
  constructor
  · exact fun a => ⟨(h.small a).1.trans (lo a),hi a⟩
  · exact fun a ha hb => (h.normal a ha hb).trans (lo a)
  · intro j ha hb
    rw [sign]
    exact h.signs j (split _ ha) (split _ hb)
  · intro j a b ha hb he he' i k hp hv ua ub hs
    rw [sign] at hs
    exact (h.four j a b ha hb he he' i k (split _ hp) (split _ hv)
      (split _ ua) (split _ ub) hs).trans (add_le_add (add_le_add (pair j) (lo a)) (lo b))
  · intro j a b c ha hb hc hab hac hbc he hp hv hs ua ub uc
    rw [sign] at hs
    exact (h.five j a b c ha hb hc hab hac hbc he (split _ hp) (split _ hv) hs
      (lt_of_le_of_lt (lo _) ua) (lt_of_le_of_lt (lo _) ub) (lt_of_le_of_lt (lo _) uc)).trans
      (add_le_add (add_le_add (add_le_add (pair j) (lo a)) (lo b)) (lo c))



variable (D) [Fintype J] (P : Plan J A)

def spare (j : J) (b : Bool) (x : Mask A) (s : J → Bool) : ℝ :=
  ind (D.Cneg j b x s)*(3/2-(P x s).err (D.value j b))

def headroom (j : J) (b : Bool) : ℝ := 8*D.mean (D.spare P j b)

def enhance (t : J → Bool → ℝ) : Plan J A := fun x s =>
  ⟨(P x s).sign,fun a => (P x s).err a + D.byRow
    (fun j b => t j b * D.spare P j b x s) (fun _ => 0) a⟩

variable {P} {u : I → ℝ} {t : J → Bool → ℝ}

omit [Fintype J] in
theorem enhance_slot (hh : D.Distinct) (t : J → Bool → ℝ)
    (x : Mask A) (s : J → Bool) (j : J) (b : Bool) :
    (D.enhance P t x s).err (D.value j b) =
    (P x s).err (D.value j b) + t j b * D.spare P j b x s := by
  simp only [enhance,D.by_slot hh]

omit [Fintype J] in
theorem enhance_ok (hh : D.Distinct) (hu : D.UnmarkedSupport u) (h : D.Donors P u)
    (ht : ∀ j b, 0 ≤ t j b ∧ t j b ≤ 1) : D.Donors (D.enhance P t) u := by
  refine ⟨?_,h.active,h.retained,?_⟩
  · intro x s
    have he (a : A) : (P x s).err a ≤ (D.enhance P t x s).err a ∧
        (D.enhance P t x s).err a ≤ 3/2 := by
      have hp := ((h.localTests x s).small a).2
      by_cases hs : D.slotRow a
      · obtain ⟨j,b,rfl⟩ := hs
        rw [D.enhance_slot hh,spare,ind]
        split
        · rw [one_mul]
          have hl := sub_nonneg.mpr hp
          exact ⟨le_add_of_nonneg_right (mul_nonneg (ht j b).1 hl),
            by linarith only [mul_le_of_le_one_left hl (ht j b).2]⟩
        · simp [hp]
      · simp [enhance,D.by_other _ _ hs,hp]
    exact (h.localTests x s).increase rfl (fun a => (he a).1) (fun a => (he a).2)
  · intro x s i hi hx
    have hs : ¬D.slotRow (D.raw i) := by
      obtain ⟨k,_,hk,hk'⟩ := hu i hi
      rintro ⟨j,b,he⟩
      rw [he] at hk
      have eq := D.unique_top (D.top j b) hk
      rw [(D.owner_eq _ _).mpr eq] at hk'
      contradiction
    rw [← h.ordinary x s i hi hx]
    simp [Panel.row,enhance,D.by_other _ _ hs]

theorem enhanced_slot (hh : D.Distinct) (t : J → Bool → ℝ) (j : J) (b : Bool) :
    D.slotMean (D.enhance P t) j b =
    D.slotMean P j b - t j b * D.headroom P j b / 8 := by
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.value j b) x*D.dir j b x s*(D.enhance P t x s).err (D.value j b) =
      miss (D.value j b) x*D.dir j b x s*(P x s).err (D.value j b) -
        t j b*D.spare P j b x s := by
    rw [D.enhance_slot hh]
    by_cases h : D.Cneg j b x s
    · obtain ⟨a,c,d⟩ := h
      simp [miss,ind,dir,a,c,d]
      ring
    · simp [spare,ind,h]
  simp only [slotMean,headroom,eq,D.mean_sub,D.mean_mul]
  ring

theorem enhanced_mark (hh : D.Distinct) (t : J → Bool → ℝ) (j : J) :
    D.ownMean (D.enhance P t) j =
    D.ownMean P j + (t j true * D.headroom P j true + t j false * D.headroom P j false)/4 := by
  have eq (x : Mask A) (s : J → Bool) :
      miss (D.mark j) x*(D.enhance P t x s).pairSum D j =
      miss (D.mark j) x*(P x s).pairSum D j +
        (t j true*D.spare P j true x s + t j false*D.spare P j false x s) := by
    simp only [Panel.pairSum,D.enhance_slot hh]
    by_cases h : x (D.mark j) = 0
    · simp [miss,ind,h]; ring
    · simp [miss,spare,ind,Cneg,h]
  simp only [ownMean,headroom,eq,D.mean_add,D.mean_mul]
  ring

end System
end Reservations.Selection
#print axioms Reservations.Selection.System.enhance_ok
#print axioms Reservations.Selection.System.enhanced_mark
#print axioms Reservations.Selection.System.enhanced_slot
