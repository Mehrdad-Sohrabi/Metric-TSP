import Reservations.SiteTodayReserve

/-! # Connectedness after erasing a whole child

The low graph restricted to the remaining cities gives an exact
decision procedure for the low-link test on the remaining children. -/
noncomputable section
namespace Reservations.Paper.Cable.Mate
open TSPGap Finset RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Grid Assembly.Discount.Cutoff Spokes Spokes.PieceBudget
set_option maxHeartbeats 1800000
set_option maxRecDepth 10500

open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {K U : Piece n} {t : ℝ}

theorem after_erase (hu : U ∈ shores d j K) :
    shores d j (K \ U) = (shores d j K).erase U := by
  ext V
  rw [mem_erase,shores,shores,mem_image,mem_image]
  constructor
  · rintro ⟨a,ha,rfl⟩
    exact ⟨fun eq => (mem_sdiff.mp ha).2 (eq ▸ own_vertex d j a),
      a,(mem_sdiff.mp ha).1,rfl⟩
  rintro ⟨ne,a,ha,rfl⟩
  exact ⟨a,mem_sdiff.mpr ⟨ha,fun m => ne (vertex_eq (shore_cell hu) m)⟩,rfl⟩

theorem inside_closed (c : Vec n) (t : ℝ) (K : Piece n) :
    PrefixClosed (insideLow c t K) K := by
  intro a ha b r
  exact Bands.propagate_reachable r (· ∈ K) ha fun u v _ h =>
    (mem_insideEdges.mp (mem_filter.mp (edgeGraph_adj.mp h).1).1).2 v (Sym2.mem_mk_right u v)

theorem spans_iff (z : Located L j t K) (w : Band d j t) (hu : U ∈ shores d j K) :
    Connected (link c t) ((shores d j K).erase U) ↔
    ∀ a ∈ K \ U, ∀ b ∈ K \ U, (edgeGraph (insideLow c t (K \ U))).Reachable a b := by
  constructor
  · intro conn
    have lift := lift_reach w.1 _ (fun _ ha => shore_cell (mem_erase.mp ha).2) conn
    rwa [rest_eq (z.below w) hu] at lift
  rw [←after_erase hu]
  intro conn V hv W hw
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hw
  have sub : insideLow c t (K \ U) ⊆ low c t := fun e h =>
    mem_filter.mpr ⟨insideEdges_subset _ (mem_filter.mp h).1,(mem_filter.mp h).2⟩
  exact projected _ sub (inside_closed c t _) ha (conn a ha b hb)

theorem physical_good (z : Located L j t K) (w : Band d j t) (hu : U ∈ shores d j K) :
    (z.chart w).Good U ↔
    pairSum x U Kᶜ ≤ 0.790 ∧ (K \ U).Nonempty ∧
      ∀ a ∈ K \ U, ∀ b ∈ K \ U, (edgeGraph (insideLow c t (K \ U))).Reachable a b := by
  change pairSum x U (cities (shores d j K))ᶜ ≤ 0.790 ∧
    ((shores d j K).erase U).Nonempty ∧ Connected (link c t) ((shores d j K).erase U) ↔ _
  rw [unite (z.below w),spans_iff z w hu,←after_erase hu,shores,image_nonempty]

end Reservations.Paper.Cable.Mate
#print axioms Reservations.Paper.Cable.Mate.physical_good
