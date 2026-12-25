import Shift.LocalOrder

/-! # The local comparisons imply the required global priority tree -/
namespace Reservations.ShiftMachine
open TSPGap Finset Bands SimpleGraph RecursiveTSP

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i : Fin P.m} {e : Sym2 (Fin n)}
  {T L : Labels n}

noncomputable def below (e : Sym2 (Fin n)) : Labels n :=
  (edgeFinset n).filter (fun f => localKey P f ≤ localKey P e)

lemma below_down (e : Sym2 (Fin n)) : Down (localKey P) (below P e) :=
  ⟨filter_subset _ _,fun _ hh _ hf hle => mem_filter.mpr
    ⟨hf,hle.trans (mem_filter.mp hh).2⟩⟩

lemma below_upper (he : P.stage e = i.val+1) :
    below P e ⊆ d.F ((P.site i).level+1) := by
  intro f hf
  obtain ⟨hm,hk⟩ := mem_filter.mp hf
  have h : d.band f ≤ d.band e := ((local_le P).mp hk).elim
    le_of_lt (fun h => h.1.le)
  rw [(P.stage_spec he).1.1] at h
  exact mem_filter.mpr ⟨hm,d.band_lt.mp (h.trans_lt (d.strict_price (by omega)))⟩

lemma transfer_walk (hL : Down P.priorityKey L) (hm : e ∈ L) (he : P.stage e = i.val+1)
    {u v : Fin n} (hu : u ∈ (P.site i).P)
    (w : (edgeGraph (T ∩ below P e)).Walk u v) : (edgeGraph (T ∩ L)).Reachable u v := by
  induction w with
  | nil => exact Reachable.rfl
  | @cons u a v had _ ih =>
    obtain ⟨hmem,hne⟩ := edgeGraph_adj.mp had
    obtain ⟨ht,hk⟩ := mem_inter.mp hmem
    have hL' := hL.2 _ hm _ (mem_filter.mp hk).1 (busy_le P hne he hu (mem_filter.mp hk).2)
    have ha := (P.site i).upper.absorb hu
      (edgeGraph_adj.mpr ⟨below_upper P he hk,hne⟩).reachable
    exact (edgeGraph_adj.mpr ⟨mem_inter.mpr ⟨ht,hL'⟩,hne⟩).reachable.trans (ih ha)

theorem global_order (hT : Greedy (localKey P) T) : Greedy P.priorityKey T := by
  refine ⟨hT.tree,?_⟩
  intro L hL
  have hedge {u v : Fin n} (ha : (edgeGraph L).Adj u v) :
      (edgeGraph (T ∩ L)).Reachable u v := by
    obtain ⟨hm,hne⟩ := edgeGraph_adj.mp ha
    have hr : (edgeGraph (T ∩ below P s(u,v))).Reachable u v := by
      rw [hT.prefix_reach _ (below_down P _)]
      have h : s(u,v) ∈ below P s(u,v) := mem_filter.mpr ⟨hL.1 hm,le_rfl⟩
      exact (edgeGraph_adj.mpr ⟨h,hne⟩).reachable
    rcases P.stage_cases s(u,v) with he|⟨i,he⟩
    · apply hr.mono
      apply edgeGraph_mono
      intro f hf
      obtain ⟨ht,hf⟩ := mem_inter.mp hf
      obtain ⟨h,hk⟩ := mem_filter.mp hf
      exact mem_inter.mpr ⟨ht,hL.2 _ hm _ h (free_le P he hk)⟩
    obtain ⟨⟨hb,ht⟩,_⟩ := P.stage_spec he
    exact transfer_walk P hL hm he (hit_inside P hb ht hne) hr.some
  funext u v
  apply propext
  refine ⟨fun h => h.mono (edgeGraph_mono inter_subset_right),?_⟩
  rintro ⟨w⟩
  induction w with
  | nil => exact Reachable.rfl
  | cons h _ ih => exact (hedge h).trans ih

end Reservations.ShiftMachine
