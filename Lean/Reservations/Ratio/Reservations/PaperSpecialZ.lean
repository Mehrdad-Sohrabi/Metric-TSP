import Reservations.PaperCompatible

/-!
# Conditioning with a special test in §13

The enlarged witness event has conditioned charge at most 1/8.
Its remaining test costs at most 1/64 even before conditioning.
Thus a special test gives the improved bound independently of
whether its own witness pair is complementary.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1750000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def SpecialAt (i : J) (b : Bool) (T : PaperTests J A) : Prop :=
  ∀ p : D.SinglePair i, D.mark p.k + D.mark p.i ∈ T.opp i b

variable [Fintype J]

theorem special_Z (hh : D.Distinct) (g : D.Regular) {T : PaperTests J A}
    (P : D.DescentA T) {i k : J} (p : D.SinglePair i) (b : Bool) (ik : i ≠ k)
    (sh : D.SingleShapesP T p b) (special : D.mark p.k + D.mark p.i ∈ T.opp i b) :
    7 * samples J ≤ 128 * D.E 0 (fun x => (1 - miss (D.mark k) x) *
      D.massR (D.paperRule T) x (D.value i b)) := by
  obtain ⟨hw,hex,slots⟩ := sh
  have rep := p.pair.trans (add_comm _ _)
  have adj := P.hadj i p.k p.i p.c p.b p.earlier rep p.single b
  obtain ⟨t,e,_,ht⟩ := slots _ special
  have rest := D.side_specialP hh g.complete T P.toDescentM P.hopp i b p.earlier rep
    p.single adj ht.symm (ht ▸ special) (by
      intro c hc _
      obtain ⟨w,f,htj,rfl⟩ := slots c hc
      rcases lt_trichotomy (D.ht p.k) (D.ht w) with hlt|heq|hgt
      · exact Or.inl ⟨w,f,hlt,htj,rfl⟩
      · obtain rfl := D.inj heq
        by_cases he : f = p.c
        · subst he
          exact Or.inr (Or.inl (Or.inr (sum_cancelP rep)))
        rw [bool_neP he]
        exact Or.inr (Or.inr (Or.inl rfl))
      exact Or.inr (Or.inr (Or.inr ⟨w,f,hgt,rfl⟩)))
  let W := fun x s => D.SpecW x s p.k p.i p.c p.b
  have excl := D.excl_designP T P.toDescentM P.hopp i b p.earlier rep hw hex W
    (fun _ _ => D.specW_of)
  have bound := D.spec_opposite hh g.complete p.c p.b (D.ht_ne p.earlier)
    (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below)) k
  have work : D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x *
      ∑ s, ind (D.ExclAt (D.paperRule T) x s i b))) ≤
      D.E 0 (fun x => (1 - miss (D.mark k) x) * (miss (D.mark i) x * ∑ s, ind (W x s)) +
        miss (D.mark i) x * ∑ s, D.testRem T W i b x s) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h := sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) => excl x s
    rw [sum_add_distrib] at h
    have m := (miss_bounds (D.mark i) x).1
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h m)
      (sub_nonneg.mpr (miss_bounds (D.mark k) x).2)
    have h2 := mul_nonneg (miss_bounds (D.mark k) x).1
      (mul_nonneg m (sum_nonneg fun s (_ : s ∈ (univ : Finset (J → Bool))) => D.testRem_nonneg T W i b x s))
    unfold testRem at h2 ⊢
    linarith only [h1,h2]
  rw [D.E_add,D.rem_cost] at work
  have id := D.picked_homR (D.paperRule T) hh g.complete i b (D.mark_below k)
    (hh.nz k) (fun eq => ik (hh.inj eq).symm)
  unfold W at work
  linarith only [work,bound,rest,id]

end Reservations.Selection.System
