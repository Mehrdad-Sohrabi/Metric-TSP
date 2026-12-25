import Reservations.Allocation
import Reservations.PairOrder

/-!
# Agreement of the two descriptions of the price grid
At any shifted threshold, a proper cell is active precisely between the
formation price and the parent price calculated from its finite lifetime.
-/
noncomputable section
namespace Reservations.Grid
open Finset TSPGap RecursiveTSP.Price Column
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {c x : Vec n} {s t z : ℝ} {U : Finset (Fin n)}

theorem previous (hc : IsMetric c) (ht : t ∈ levels c) :
    (t-width hc t = 0 ∨ t-width hc t ∈ levels c ∧ t-width hc t < t) ∧
    ∀ a ∈ levels c, a < t → a ≤ t-width hc t := by
  let L := (levels c).filter fun a => a < t
  have sum_to (a : ℝ) (ha : a ∈ levels c) :
      ∑ v ∈ (levels c).filter (fun v => v ≤ a), width hc v = a := by
    rw [sum_filter]
    exact (hasWidth hc).choose_spec.2 _ ha
  have hle : (levels c).filter (fun v => v ≤ t) = insert t L := by
    ext a
    simp only [mem_filter,mem_insert,L]
    constructor
    · rintro ⟨ha,h⟩
      exact h.eq_or_lt.imp id (fun lt => ⟨ha,lt⟩)
    · rintro (rfl|⟨ha,h⟩)
      · exact ⟨ht,le_rfl⟩
      · exact ⟨ha,h.le⟩
  have h := sum_to t ht
  rw [hle,sum_insert (by simp [L])] at h
  have hsum : t-width hc t = ∑ a ∈ L, width hc a := by linarith
  by_cases hn : L.Nonempty
  · let m := L.max' hn
    obtain ⟨hm,lt⟩ := mem_filter.mp (max'_mem L hn)
    have eq : (levels c).filter (fun v => v ≤ m) = L := by
      ext a
      exact ⟨fun g => mem_filter.mpr ⟨(mem_filter.mp g).1,
        lt_of_le_of_lt (mem_filter.mp g).2 lt⟩,fun g =>
        mem_filter.mpr ⟨(mem_filter.mp g).1,le_max' _ _ g⟩⟩
    have hc' := sum_to m hm
    rw [eq] at hc'
    rw [hsum,hc']
    exact ⟨.inr ⟨hm,lt⟩,fun a ha lt => le_max' _ _ (mem_filter.mpr ⟨ha,lt⟩)⟩
  · refine ⟨.inl (by rw [hsum,not_nonempty_iff_eq_empty.mp hn,sum_empty]),?_⟩
    exact fun a ha lt => (hn ⟨a,mem_filter.mpr ⟨ha,lt⟩⟩).elim

theorem ceiling (hc : IsMetric c) (hz : 0 < z) (ne : ∃ t ∈ levels c, z ≤ t) :
    ∃ t ∈ levels c, z ≤ t ∧ t-width hc t < z ∧ low c z = low c t := by
  let L := (levels c).filter fun t => z ≤ t
  have hn : L.Nonempty := by
    obtain ⟨t,ht,he⟩ := ne
    exact ⟨t,mem_filter.mpr ⟨ht,he⟩⟩
  let t := L.min' hn
  obtain ⟨ht,hz'⟩ := mem_filter.mp (min'_mem L hn)
  have least (a) (ha : a ∈ levels c) (h : a < t) : a < z := by
    exact lt_of_not_ge fun g => h.not_ge (min'_le _ _ (mem_filter.mpr ⟨ha,g⟩))
  refine ⟨t,ht,hz',?_,Subset.antisymm (low_le c hz') ?_⟩
  · rcases (previous hc ht).1 with h|⟨h₁,h₂⟩
    · exact h.trans_lt hz
    · exact least _ h₁ h₂
  · intro e he
    obtain ⟨hf,hl⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨hf,least _ (mem_image_of_mem c hf) hl⟩

theorem across (hu : U ≠ univ) (h : Appears c U z) : ∃ t ∈ levels c, z ≤ t := by
  obtain ⟨u,hh⟩ := h.nonempty
  obtain ⟨v,hv⟩ : ∃ v, v ∉ U := by
    by_contra! h; exact hu (eq_univ_of_forall h)
  have diff : u ≠ v := fun he => hv (he ▸ hh)
  have he : s(u,v) ∈ edgeFinset n :=
    mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp diff⟩
  refine ⟨_,mem_image_of_mem c he,le_of_not_gt fun ht => ?_⟩
  obtain ⟨C,rfl⟩ := h
  have adj := (edgeGraph_adj (F := low c z)).mpr ⟨mem_filter.mpr ⟨he,ht⟩,diff⟩
  exact hv (mem_compVerts.mpr ((SimpleGraph.ConnectedComponent.sound adj.reachable).symm.trans
    (mem_compVerts.mp hh)))

theorem appears_iff (hc : IsMetric c) (hu : U ≠ univ) (hz : 0 < z) :
    Appears c U z ↔ U ∈ members c ∧ start hc U < z ∧ z ≤ last c U := by
  constructor
  · intro h
    obtain ⟨t,ht,hzt,hlo,eq⟩ := ceiling hc hz (across hu h)
    have ha : Appears c U t := by unfold Appears at *; rw [← eq]; exact h
    have hm : U ∈ members c :=
      mem_filter.mpr ⟨mem_univ _,hu,t,mem_filter.mpr ⟨ht,ha⟩⟩
    obtain ⟨hf,hl⟩ := (interval hm ht).mp ha
    refine ⟨hm,?_,hzt.trans hl⟩
    unfold start
    rcases hf.eq_or_lt with he|he
    · rw [he]; exact hlo
    · have hfl := (mem_filter.mp (first_mem hm)).1
      exact ((left_bounds hc hfl).2.trans ((previous hc ht).2 _ hfl he)).trans_lt hlo
  · rintro ⟨hm,hs,hl⟩
    have hll := (mem_filter.mp (last_mem hm)).1
    obtain ⟨t,ht,hzt,hlo,eq⟩ := ceiling hc hz ⟨_,hll,hl⟩
    have hh : first c U ≤ t := by
      by_contra! h
      have h' := (previous hc (mem_filter.mp (first_mem hm)).1).2 _ ht h
      exact hs.not_ge (hzt.trans h')
    have lt : t ≤ last c U := by
      by_contra! h
      exact hlo.not_ge (hl.trans ((previous hc ht).2 _ hll h))
    unfold Appears
    rw [eq]
    exact (interval hm ht).mpr ⟨hh,lt⟩

variable {d : Bands c x} {i : ℤ}

theorem base_ge_iff (d : Bands c x) (i : ℤ) {b : ℝ} (hb : 0 ≤ b) :
    d.s i ≤ basePrice d.u b ↔ d.s i ≤ b := by
  have hs : d.u ∈ Set.Ioo 1 (mu:ℝ) := by rw [← Bands.factor]; exact d.hu
  refine ⟨fun h => h.trans (base_bounds hs hb).1,fun h => ?_⟩
  rw [Bands.s,Bands.factor,mul_comm] at h ⊢
  exact base_step hs h

theorem shifted_cell (hc : IsMetric c) (d : Bands c x) (hu : U ≠ univ) :
    d.Cell i U ↔ U ∈ members c ∧ birth hc d.u U < d.s i ∧ d.s i ≤ arrival hc d.u U := by
  have eq : d.Cell i U ↔ Appears c U (d.s i) :=
    ⟨fun ⟨v,h⟩ => ⟨v,h.symm⟩,fun ⟨v,h⟩ => ⟨v,h.symm⟩⟩
  rw [eq,appears_iff hc hu (d.positive i)]
  apply and_congr_right
  intro hm
  obtain ⟨hn,hb⟩ := bounds hc hm
  have low : start hc U < d.s i ↔ basePrice d.u (start hc U) < d.s i :=
    by simpa only [not_le] using (not_congr (base_ge_iff d i hn)).symm
  rw [low,← base_ge_iff d i (hn.trans hb)]
  unfold birth arrival
  split
  · exact Iff.rfl
  · rename_i bad
    exact iff_of_false (fun h => bad (h.1.trans_le h.2)) (fun h => (d.positive i).not_ge h.2)

end Reservations.Grid
