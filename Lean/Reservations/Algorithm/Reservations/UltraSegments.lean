import Reservations.UltraVerify
import Reservations.UltraEndpoints
import Reservations.CountCoreSegments

/-! ## Composing checked scalar and packed rows -/
namespace Reservations.Exterior.CertKernel.Ultra
open PanelChart
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000
set_option exponentiation.threshold 20000

theorem Tables.ready {E : Endpoint} {T : Packed} (h : Tables E T) : Ready E T := h.rep

def Segment (E : Endpoint) (T : Packed) (lo len : ℕ) : Prop :=
  ∀ s : ℕ, lo ≤ s → s < lo + len → Count.core E s = true ∨ core E T s = true

theorem single {E : Endpoint} {T : Packed} {s : ℕ} (h : core E T s = true) :
    Segment E T s 1 := by
  intro t ha hb
  have ht : t = s := by omega
  subst t
  exact Or.inr h

theorem reuse {E : Endpoint} {T : Packed} {lo len : ℕ}
    (h : Count.Focus.Segment E lo len) : Segment E T lo len :=
  fun t ha hb => Or.inl (h t ha hb)

theorem join {E : Endpoint} {T : Packed} (lo a b : ℕ) (ha : Segment E T lo a)
    (hb : Segment E T (lo+a) b) : Segment E T lo (a+b) := by
  intro t ht ht'
  by_cases h : t < lo+a
  · exact ha t ht h
  · exact hb t (by omega) (by omega)

theorem accept {E : Endpoint} {T : Packed} {s : ℕ} {r : Count.Row} {rs : List Count.Row}
    (h : check E T s r = true) (tail : ∀ t ∈ rs, check E T s t = true) :
    ∀ t ∈ r :: rs, check E T s t = true := by
  intro t ht
  rcases List.mem_cons.mp ht with rfl | ht
  · exact h
  · exact tail t ht

private theorem step {α : Type} {P : α → Prop} {a : α} {l : List α}
    (ha : P a) (hl : ∀ x ∈ l, P x) : ∀ x ∈ a :: l, P x := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact hl x hx

private theorem done {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x := by simp

def AllRows (E : Endpoint) := ∃ T : Packed, Tables E T ∧ Segment E T 0 301

theorem combine (floors : FrozenFloors)
    (h00 : AllRows data00)
    (h01 : AllRows data01)
    (h02 : AllRows data02)
    (h03 : AllRows data03)
    (h04 : AllRows data04)
    (h05 : AllRows data05)
    (h06 : AllRows data06)
    (h07 : AllRows data07)
    (h08 : AllRows data08)
    (h09 : AllRows data09)
    (h10 : AllRows data10)
    (h11 : AllRows data11)
    (h12 : AllRows data12)
    (h13 : AllRows data13)
    (h14 : AllRows data14)
    (h15 : AllRows data15)
    (h16 : AllRows data16)
    (h17 : AllRows data17)
    (h18 : AllRows data18)
    (h19 : AllRows data19)
    (h20 : AllRows data20)
    : Endpoints := by
  have h : ∀ a ∈ frozen, AllRows a.2 := by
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
  apply endpoints floors
  intro a ha
  obtain ⟨T,ht,hs⟩ := h a ha
  exact ⟨T,ht.ready,fun s => hs s (Nat.zero_le _) s.isLt⟩

end Reservations.Exterior.CertKernel.Ultra
#print axioms Reservations.Exterior.CertKernel.Ultra.combine
