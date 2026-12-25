import Reservations.RoutePairCore

/-! # Reservation choices for both incoming parities -/
noncomputable section
namespace Reservations.Bands.Region.Step
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d} {s : Step n}
  {U V W A : Piece n} {D : Finset (Piece n)} {w : Vec n} {G : Edges n}

variable {p b t : Label n}

theorem even_main (a : s.Available R) (hx : p ∈ betweenEdges s.U s.V)
    (hb : b ∈ offers s.U s.C) (hp : Even (crossings s.U G)) (w : Vec n) :
    ∃ K : Kit n, MainKit R s G K ∧
      Charge w c x K = w p + c b * ((s.trial x).x + (s.trial x).b) := by
  refine ⟨({p},{⟨s.U,offers s.U s.C,b⟩}),?_,?_⟩
  · refine main_kit a ⟨_,a.left,_,a.right,a.adj.ne,hx⟩
      (a.C_internal s.on_left hb) hb ?_ ?_
    · rw [crossed,hit_once (incident (disjoint_uv a) hx)]
      exact hp.add_odd odd_one
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_left hi hn _ hv
    rcases mem_insert.mp hu with rfl|h'
    · exact h
    rw [mem_singleton.mp h']
    exact ((hw _ a.left).equal (hw _ a.right) hx hk).symm.trans h
  rw [charged_link,a.trial_fields.1,a.trial_fields.2,← a.mass_eq]
  rfl

theorem odd_main (a : s.Available R) (hx : p ∈ betweenEdges s.U s.V)
    (ht : t ∈ offers s.V s.C) (hp : Odd (crossings s.U G)) (w : Vec n) :
    ∃ K : Kit n, MainKit R s G K ∧
      Charge w c x K = w t + c p * (s.trial x).b := by
  refine ⟨({t},{⟨s.U,offers s.U s.C ∪ betweenEdges s.U s.V,p⟩}),?_,?_⟩
  · refine main_kit a (a.C_internal s.on_right ht)
      ⟨_,a.left,_,a.right,a.adj.ne,hx⟩ (mem_union.mpr (.inr hx)) ?_ ?_
    · have hh := absent (disjoint_uv a) a.leftC (show t ∈ betweenEdges s.V (s.C.biUnion id) from ht)
      rw [crossed,quiet (G:={t}) (by simpa using hh),add_zero]
      exact hp
    intro A hw hf hk i hi hn U hu V hv
    have h := a.uniform hw hf s.on_right ht hk _ hv
    rcases mem_insert.mp hu with rfl|h'
    · rcases mem_union.mp hi with he|he
      · exact a.uniform hw hf s.on_left he hn _ hv
      exact ((hw _ a.left).equal (hw _ a.right) he hn).trans h
    rw [mem_singleton.mp h']
    exact h
  have eq : cutEdges s.U \ (offers s.U s.C ∪ betweenEdges s.U s.V) =
      s.forbidden \ betweenEdges s.U s.V := by
    ext e
    rw [mem_sdiff,mem_union,mem_sdiff,forbidden,mem_sdiff,offers]
    tauto
  rw [charged_link,a.trial_fields.2,eq]
  rfl

theorem main_alternatives (a : s.Available R) (G : Edges n) (w : Vec n)
    {p t b : Label n} (hx : p ∈ betweenEdges s.U s.V) (ht : t ∈ offers s.V s.C)
    (hb : b ∈ offers s.U s.C) :
    ∃ K : Kit n, MainKit R s G K ∧
      Charge w c x K ≤ max (w p + c b * ((s.trial x).x + (s.trial x).b))
        (w t + c p * (s.trial x).b) := by
  by_cases hp : Even (crossings s.U G)
  · obtain ⟨K,hk,hc⟩ := even_main a hx hb hp w
    exact ⟨K,hk,hc.le.trans (le_max_left _ _)⟩
  obtain ⟨K,hk,hc⟩ := odd_main a hx ht (Nat.not_even_iff_odd.mp hp) w
  exact ⟨K,hk,hc.le.trans (le_max_right _ _)⟩

end Reservations.Bands.Region.Step
