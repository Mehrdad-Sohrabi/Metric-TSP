import Reservations.Heights
import Reservations.Alternates

/-!
# Charging fresh exits to their merge labels

A merge owns labels joining distinct children. Each alternate crossing
is one of its owner's labels. Disjoint regions and strict descendants
cannot affect a present cut. The independent trial used at a later
child has parameter lambda times its mass of exterior labels at this
merge, clipped only on arguments outside the proposal list.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1400000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    {P Q U Y : Shore n} {lam : ℝ}

def intensity (x : Vec n) (lam : ℝ) (F : Shore n → Finset (Label n))
    (Q Y P : Shore n) :=
  if Q ⊂ P then min 1 (max 0 (lam * ∑ e ∈ F P ∩ outer Q Y, x e)) else 0

theorem intensity_prob (x : Vec n) (lam : ℝ) (F : Shore n → Finset (Label n)) (Q Y P) :
    0 ≤ intensity x lam F Q Y P ∧ intensity x lam F Q Y P ≤ 1 := by
  unfold intensity
  split
  · exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩
  · exact ⟨le_rfl,zero_le_one⟩

theorem intensity_eq (hx : x ∈ subtourLP n) (hl : 0 ≤ lam) (hu : lam ≤ 1)
    (F : Shore n → Finset (Label n)) (sub : Y ⊆ Q)
    (valid : 0 ≤ Panel.weight x Q Y) (lt : Q ⊂ P) :
    intensity x lam F Q Y P = lam * ∑ e ∈ F P ∩ outer Q Y, x e := by
  have hn : 0 ≤ ∑ e ∈ F P ∩ outer Q Y, x e := sum_nonneg fun e _ => hx.1 e
  have he : ∑ e ∈ F P ∩ outer Q Y, x e ≤ 1 := by
    refine le_trans (sum_le_sum_of_subset_of_nonneg inter_subset_right (fun e _ _ => hx.1 e)) ?_
    rw [outer_weight x sub]
    exact sub_nonneg.mp valid
  rw [intensity,ite_eq_left lt,max_eq_right (mul_nonneg hl hn)]
  exact min_eq_right ((mul_le_mul_of_nonneg_right hu hn).trans (by simpa using he))

theorem intensity_risk (sites : Sites G W D C) (hx : x ∈ subtourLP n) (hl : 0 ≤ lam)
    (F : Shore n → Finset (Label n)) (hp : P ∈ D) (hu : U ∈ C P)
    (own : inner P U ⊆ F P) (hq : Q ∈ D) (hy : Y ∈ C Q) (B : Finset (Label n)) :
    (alternateLaw B hx hl P U).avg (fun w => (count (alternate w) (outer Q Y) : ℝ)) ≤
      intensity x lam F Q Y P := by
  let q := alternateLaw B hx hl P U
  unfold intensity
  split
  · refine le_min ?_ (le_trans (alternate_risk B hx hl P U own _) (le_max_right _ _))
    rw [← q.avg_const 1]
    exact q.avg_mono fun w => by exact_mod_cast alternate_single w (outer Q Y)
  · rename_i hna
    have hzero (f : Label n) (hf : f ∈ inner P U) : f ∉ outer Q Y := by
      intro h
      have hi := (mem_inter.mp hf).2
      rw [outer_eq (sites.child Q hq Y hy)] at h
      obtain ⟨hcut,ho⟩ := mem_sdiff.mp h
      by_cases eq : P = Q
      · subst Q; exact ho hi
      rcases sites.apart P hp Q hq eq U hu Y hy with hd | ⟨lt,_⟩ | ⟨lt,_⟩
      · exact side_no_cross (.inr (hd.mono_right (sites.child Q hq Y hy))) hi hcut
      · exact hna lt
      · exact ho (internalEdges_mono lt.1 hi)
    rw [alternate_expectation]
    have he : inner P U ∩ outer Q Y = ∅ :=
      eq_empty_iff_forall_notMem.mpr fun e he =>
        hzero e (mem_inter.mp he).1 (mem_inter.mp he).2
    rw [he,sum_empty]

def hierarchyPotential (x : Vec n) (lam : ℝ) (F : Shore n → Finset (Label n))
    (C : Shore n → Finset (Shore n)) (A B : Shore n → Shore n → ℝ) :=
  Potential.canonical C A B (intensity x lam F) (intensity_prob x lam F)
    (fun Q Y P h => by simp [intensity,h])

end Reservations.Exterior.Exchange
