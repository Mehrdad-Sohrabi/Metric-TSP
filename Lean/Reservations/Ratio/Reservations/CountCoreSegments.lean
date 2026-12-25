import Reservations.CountCore
import Reservations.CountShortSegments

/-!
# Composing kernel computations of the reduced count grid

The generator can split work at any integer mean. Each leaf proves
a closed Boolean with kernel reduction. Adjacent intervals compose
without recomputing their values.
-/
namespace Reservations.Exterior.CertKernel.Count.Focus
set_option maxHeartbeats 900000
set_option maxRecDepth 10000

def Segment (E : Endpoint) (lo len : ℕ) : Prop :=
  ∀ s : ℕ, lo ≤ s → s < lo + len → core E s = true

theorem single {E : Endpoint} {s : ℕ} (h : core E s = true) : Segment E s 1 := by
  intro t ha hb
  have ht : t = s := by omega
  exact ht.symm ▸ h

theorem join {E : Endpoint} (lo a b : ℕ) (ha : Segment E lo a)
    (hb : Segment E (lo+a) b) : Segment E lo (a+b) := by
  intro t ht ht'
  by_cases h : t < lo+a
  · exact ha t ht h
  · exact hb t (by omega) (by omega)

private theorem step {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

private theorem done {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

theorem combine
    (h00 : Segment data00 0 301)
    (h01 : Segment data01 0 301)
    (h02 : Segment data02 0 301)
    (h03 : Segment data03 0 301)
    (h04 : Segment data04 0 301)
    (h05 : Segment data05 0 301)
    (h06 : Segment data06 0 301)
    (h07 : Segment data07 0 301)
    (h08 : Segment data08 0 301)
    (h09 : Segment data09 0 301)
    (h10 : Segment data10 0 301)
    (h11 : Segment data11 0 301)
    (h12 : Segment data12 0 301)
    (h13 : Segment data13 0 301)
    (h14 : Segment data14 0 301)
    (h15 : Segment data15 0 301)
    (h16 : Segment data16 0 301)
    (h17 : Segment data17 0 301)
    (h18 : Segment data18 0 301)
    (h19 : Segment data19 0 301)
    (h20 : Segment data20 0 301)
    : Core := by
  have h : ∀ a ∈ frozen, Segment a.2 0 301 := by
    unfold frozen
    refine step h00 ?_
    refine step h01 ?_
    refine step h02 ?_
    refine step h03 ?_
    refine step h04 ?_
    refine step h05 ?_
    refine step h06 ?_
    refine step h07 ?_
    refine step h08 ?_
    refine step h09 ?_
    refine step h10 ?_
    refine step h11 ?_
    refine step h12 ?_
    refine step h13 ?_
    refine step h14 ?_
    refine step h15 ?_
    refine step h16 ?_
    refine step h17 ?_
    refine step h18 ?_
    refine step h19 ?_
    refine step h20 ?_
    exact done
  intro a ha s
  exact h a ha s (Nat.zero_le _) s.isLt

theorem reuse {E : Endpoint} {lo len : ℕ} (h : Thin.Segment E lo len) :
    Segment E lo len := by
  intro s h₁ h₂
  exact core_of_short (h s h₁ h₂)

theorem pilot : Segment data03 92 1 :=
  reuse (Thin.reuse (Count.single pilot92))

end Reservations.Exterior.CertKernel.Count.Focus
