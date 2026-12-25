import Reservations.SpokePremiumMargin

/-!
# Top-price test for a family of selected windows

The endpoint condition, closure and eligibility need only be verified
once per level, on the components just below the chosen cutoff.
-/

noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing Spokes.Windows
set_option maxHeartbeats 1300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {t r : ℝ} {j : ℤ}

theorem prefix_shrinks (P : Schedules d hx) (ht : t ≤ r) :
    P.lowPrefix t ⊆ P.lowPrefix r := by
  intro e he
  obtain ⟨hl,hs⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hl).1,(mem_filter.mp hl).2.trans_le ht⟩,hs.imp_right (fun h => h.trans_le ht)⟩

theorem prefix_within (P : Schedules d hx) {e : Label n}
    (he : e ∈ P.lowPrefix r) (h : c e < t) (hl : d.s j < t) (hr : r ≤ d.s (j+1)) :
    e ∈ P.lowPrefix t := by
  obtain ⟨he',hs⟩ := mem_filter.mp he
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp he').1,h⟩,?_⟩
  rcases hs with hs|hs
  · exact .inl hs
  right
  by_cases hp : 0 < c e
  · rw [band.eq_def d e,ite_eq_left hp,← d.succ] at hs ⊢
    have hu := d.strict_price.lt_iff_lt.mp (hs.trans_le hr)
    exact (d.monotone (by omega)).trans_lt hl
  · rw [band.eq_def d e,ite_eq_right hp,mul_zero]
    exact (d.positive _).trans hl

theorem active_within (P : Schedules d hx) {i : Fin P.m}
    (hi : i ∈ P.active t) (hl : d.s j < t) (ht : t ≤ r) (hr : r ≤ d.s (j+1)) :
    i ∈ P.active r := by
  obtain ⟨hp,hu⟩ := P.active_price hi
  have h1 := d.strict_price.lt_iff_lt.mp (hp.trans_le (ht.trans hr))
  have h2 := d.strict_price.lt_iff_lt.mp (hl.trans_le hu)
  have hi' : (P.site i).level = j := by omega
  refine mem_filter.mpr ⟨mem_univ _,hp.trans_le ht,?_⟩
  rw [price,hi',← d.succ]
  exact hr

theorem PrefixPieces.restrict {𝒦 : Finset (Piece n)} {O : Piece n → Labels n}
    (H : P.PrefixPieces T r 𝒦 O) (hl : d.s j < t) (ht : t ≤ r) (hr : r ≤ d.s (j+1)) :
    P.PrefixPieces T t 𝒦 O := by
  refine ⟨H.disj,?_,fun i hi => H.away i (P.active_within hi hl ht hr),H.inside,?_⟩
  · have sub : T ∩ P.lowPrefix t ⊆ T ∩ P.lowPrefix r :=
      inter_subset_inter (Subset.refl _) (P.prefix_shrinks ht)
    exact fun K hK a ha b hab => H.closed K hK a ha b (hab.mono (edgeGraph_mono sub))
  · intro K hK e he
    obtain ⟨he,h⟩ := mem_filter.mp he
    obtain ⟨hT,hp⟩ := mem_inter.mp
      (H.before K hK (mem_filter.mpr ⟨he,h.trans_le ht⟩))
    exact mem_inter.mpr ⟨hT,P.prefix_within hp h hl hr⟩

def WindowFamily.ofTop (levels : Finset ℤ) (h : ℤ → ℝ)
    (pieces : ℤ → Finset (Piece n)) (old : ℤ → Piece n → Labels n)
    (widths : ∀ j ∈ levels, h j ∈ Set.Ioc 0 0.07204)
    (top : ∀ j ∈ levels, P.PrefixPieces T (ceiling d j (h j)) (pieces j) (old j)) :
    WindowFamily P T where
  levels := levels
  h := h
  pieces := pieces
  old := old
  widths := widths
  valid := fun j hj _ ht hu =>
    (top j hj).restrict ht hu (inside_band d j (widths j hj).2).le

end Reservations.Bands.Schedules
