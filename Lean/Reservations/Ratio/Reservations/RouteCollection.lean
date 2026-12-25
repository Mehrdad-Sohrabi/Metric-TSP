import Reservations.RouteDispatch

/-! # Assembling the regional choices from highest price to lowest -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w₀ w₁ : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}
namespace Schedules

theorem collect (h : ∀ R, (L.localPlan R).CanRoute (w₀ R) (w₁ R) (P R))
    (Y : Finset d.Region) : ∃ f, L.Collection w₀ w₁ P Y f := by
  induction Y using Finset.strongInductionOn with
  | _ Y ih =>
    rcases Y.eq_empty_or_nonempty with eq|ne
    · subst Y
      exact ⟨fun _ => ⟨0,0,0⟩,⟨by simp,by simp,by simp [packets,OddAfter]⟩⟩
    obtain ⟨R,hr,hmin⟩ := Y.exists_min_image Region.level ne
    obtain ⟨f,hf⟩ := ih _ (erase_ssubset hr)
    let G := (packets (Y.erase R) f).1
    obtain ⟨a,b,k,hc⟩ := h R G
    have H : L.Feasible w₀ w₁ P R ⟨G,a,b⟩ := ⟨k,hc⟩
    have hp := hf.prepend (notMem_erase _ _) (fun _ hh => hmin _ (mem_erase.mp hh).2) H rfl
    rw [insert_erase hr] at hp
    exact ⟨_,hp⟩

variable {L}

theorem Collection.free (h : L.Collection w₀ w₁ P Y f) :
    Silent (freeKit c).1 (packets Y f) := by
  intro r hr i hi
  rw [packets,Prod.snd_sum,Multiset.mem_sum] at hr
  obtain ⟨R,hR,hr⟩ := hr
  have ha := (R.mem_children.mp ((h.each R hR).routed.witness hr)).1
  exact ha.avoids (mem_free.mp hi).1 ((mem_free.mp hi).2.trans_lt (d.positive R.level))

theorem Collection.all_tour (h : L.Collection w₀ w₁ P univ f) (hn : 3 ≤ n) (hc : IsMetric c) :
    TourAt c ((∑ R, Charge c c x (f R).packet) + lpCost c x/2) := by
  have hp : Unifies (packets univ f + freeKit c) := by
    intro A ha
    obtain ⟨h1,h2⟩ := passed_add.mp ha
    exact all_flat d hc h2 (fun R => (h.each R (mem_univ _)).routed.connect
      (h1.part (mem_univ R)))
  have ho : OddAfter 0 (packets univ f + freeKit c) := h.odd.seq (no_test _ _) h.free
  have ht := Route.tour hn hc hx (clean_add.mpr ⟨h.clean,free_safe _⟩) ho hp
  rw [map_add,free_cost,add_zero,packets,map_sum] at ht
  exact ht

end Schedules

end Reservations.Bands
