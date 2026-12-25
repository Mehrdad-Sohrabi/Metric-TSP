import Shift.Rank

/-!
# A computable replacement for an arbitrary tie order across regions

Different regions at the same level are disjoint upper cells. A path
using labels up to the price of a stage cannot leave that cell. It
therefore suffices to compare live-set sizes inside one region. This
lets the program avoid any choice of a global numbering of tied regions.
-/
namespace Reservations.ShiftMachine
open TSPGap Finset Bands SimpleGraph

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (P : Schedules d hx) {i j : Fin P.m} {e f : Sym2 (Fin n)}

noncomputable def pace (e : Sym2 (Fin n)) : ℕ :=
  if h : (P.hits e).Nonempty then (P.live ((P.hits e).max' h)).card + 1 else 0

noncomputable def localKey (e : Sym2 (Fin n)) : OrderKey :=
  toLex (d.band e,toLex (pace P e,toLex (P.kind e,c e)))

lemma local_le :
    localKey P f ≤ localKey P e ↔ d.band f < d.band e ∨
      d.band f = d.band e ∧ (pace P f < pace P e ∨
        pace P f = pace P e ∧ (P.kind f < P.kind e ∨
          P.kind f = P.kind e ∧ c f ≤ c e)) := by
  simp only [localKey,Prod.Lex.le_iff,ofLex_toLex]

lemma pace_zero (he : P.stage e = 0) : pace P e = 0 := by
  unfold Schedules.stage at he
  split at he <;> rename_i hh
  · omega
  · exact dite_eq_right hh

lemma pace_site (he : P.stage e = i.val+1) : pace P e = (P.live i).card+1 := by
  unfold Schedules.stage at he
  split at he <;> rename_i hh
  · have hi : (P.hits e).max' hh = i := Fin.ext (Nat.succ.inj he)
    rw [pace,dite_eq_left hh,hi]
  · omega

lemma live_strict (h : i < j) (he : P.site i = P.site j) :
    (P.live i).card < (P.live j).card := by
  refine card_lt_card ⟨?_,?_⟩
  · intro u hu
    obtain ⟨A,hA,hu⟩ := mem_biUnion.mp hu
    exact mem_biUnion.mpr ⟨A,(P.step j).rest_sub (P.order h he hA),hu⟩
  · intro hsub
    obtain ⟨u,hu⟩ := (P.U_cell j).nonempty
    have hd := P.later_disjoint h (congrArg Bands.Region.level he)
      (W := P.U j) (mem_insert_self _ _)
    exact disjoint_left.mp hd (hsub (P.U_live j hu)) hu

lemma hit_inside {u v : Fin n} (he : d.band s(u,v) = d.s (P.site i).level)
    (hm : s(u,v) ∈ P.touches i) (hne : u ≠ v) : u ∈ (P.site i).P := by
  have h : u ∈ (P.site i).P ∨ v ∈ (P.site i).P := by
    rcases mem_union.mp hm with h|h
    · rcases mem_cutEdges_pair.mp h with h|h
      · exact .inl (P.live_sub i (P.U_live i h.1))
      · exact .inr (P.live_sub i (P.U_live i h.1))
    · rcases mem_cutEdges_pair.mp h with h|h
      · exact .inl (P.live_sub i (P.V_live i h.1))
      · exact .inr (P.live_sub i (P.V_live i h.1))
  have had : (edgeGraph (d.F ((P.site i).level+1))).Adj u v := edgeGraph_adj.mpr
    ⟨mem_filter.mpr ⟨MetricTSP.mem_completeEdges_mk.mpr hne,(d.band_eq.mp he).2⟩,hne⟩
  exact h.elim id (fun hv => (P.site i).upper.absorb hv had.symm.reachable)

lemma equal_region {u v : Fin n} (hne : u ≠ v) (hi : i ∈ P.hits s(u,v))
    (hj : j ∈ P.hits s(u,v)) : P.site i = P.site j := by
  obtain ⟨hi,hmi⟩ := (mem_filter.mp hi).2
  obtain ⟨hj,hmj⟩ := (mem_filter.mp hj).2
  have he := d.strict_price.injective (hi.symm.trans hj)
  by_contra h
  exact disjoint_left.mp (Bands.Region.disjoint he h)
    (hit_inside P hi hmi hne) (hit_inside P hj hmj hne)

lemma free_le (he : P.stage e = 0) (hle : localKey P f ≤ localKey P e) :
    P.priorityKey f ≤ P.priorityKey e := by
  rw [P.priority_le]
  rcases (local_le P).mp hle with h|⟨h,ht⟩
  · exact .inl h
  refine .inr ⟨h,.inr ⟨?_,?_⟩⟩
  · rcases P.stage_cases f with hf|⟨i,hf⟩
    · exact hf.trans he.symm
    rw [pace_zero P he,pace_site P hf] at ht
    omega
  · rw [pace_zero P he] at ht
    exact (ht.resolve_left (Nat.not_lt_zero _)).2

lemma busy_le {u v : Fin n} (hne : u ≠ v) (he : P.stage e = i.val+1)
    (hu : u ∈ (P.site i).P) (hle : localKey P s(u,v) ≤ localKey P e) :
    P.priorityKey s(u,v) ≤ P.priorityKey e := by
  rw [P.priority_le]
  rcases (local_le P).mp hle with h|⟨h,ht⟩
  · exact .inl h
  refine .inr ⟨h,?_⟩
  rcases P.stage_cases s(u,v) with hf|⟨j,hf⟩
  · exact .inl (by omega)
  obtain ⟨⟨hb,hm⟩,_⟩ := P.stage_spec hf
  have hl := d.strict_price.injective (hb.symm.trans (h.trans (P.stage_spec he).1.1))
  have hs : P.site j = P.site i := by
    by_contra h
    exact disjoint_left.mp (Bands.Region.disjoint hl h) (hit_inside P hb hm hne) hu
  rw [pace_site P he,pace_site P hf] at ht
  rcases lt_trichotomy j i with hij|rfl|hij
  · exact .inl (by omega)
  · exact .inr ⟨by omega,(ht.resolve_left (lt_irrefl _)).2⟩
  · have := live_strict P hij hs.symm
    omega

end Reservations.ShiftMachine
