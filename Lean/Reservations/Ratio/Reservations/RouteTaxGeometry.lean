import Reservations.RouteTax

/-! # Labels paid for by exterior incidences and by earlier removals -/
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

variable {u v : Fin n}

theorem pay_outside (hw : W ∈ R.children) (hu : u ∈ W) (hv : v ∉ R.P) :
    s(u,v) ∈ L.missedSet R W := by
  refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,fun h => hv ((R.mem_children.mp hw).2 h)⟩),?_⟩
  intro he
  obtain ⟨D,hd,hi⟩ := mem_offers.mp he
  have hs := (R.mem_children.mp
    ((L.localPlan R).final_sub ((L.localPlan R).neighbors_mem hd).1)).2
  exact hv ((endpoints hi (Sym2.mem_mk_right u v)).elim (fun h => (R.mem_children.mp hw).2 h) (fun h => hs h))

theorem label_cross (hs : S.level < R.level) (hw : W ∈ S.children)
    (hu : u ∈ W) (he : Internal R.children s(u,v)) :
    s(u,v) ∈ L.missedSet S W := by
  refine L.pay_outside hw hu ?_
  intro hv
  have h (U V : Piece n) (hU : U ∈ R.children) (hV : V ∈ R.children)
      (hne : U ≠ V) (ha : u ∈ U) (hb : v ∈ V) : False := by
    have hp := (S.mem_children.mp hw).2 hu
    have sub := S.upper.mono (R.mem_children.mp hU).1 (by omega) hp ha
    exact disjoint_left.mp (R.children_disjoint hU hV hne) (sub hv) hb
  obtain ⟨U,hU,V,hV,ne,he⟩ := he
  rcases mem_betweenEdges_pair.mp he with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact h _ _ hU hV ne ha hb
  exact h _ _ hV hU ne.symm hb ha

theorem track_vertex (he : Internal R.children e) (hu : u ∈ e) :
    L.markAt (R.level-1) u ≤ L.allocation e u := by
  rcases L.mark_spec (R.level-1) u with h|⟨S,hs,⟨W,hw,hm⟩,eq⟩
  · exact h.le.trans (L.allocation_nn _ _)
  rw [eq]
  refine L.covers_coin hw hm ?_
  have hc := (L.localPlan S).final_sub ((L.localPlan S).ordinary_final hw)
  induction e using Sym2.ind with
  | _ a b =>
    rcases Sym2.mem_iff.mp hu with eq|eq
    · subst a
      exact L.label_cross (by omega) hc hm he
    subst b
    rw [Sym2.eq_swap] at he ⊢
    exact L.label_cross (by omega) hc hm he

theorem track_label (he : Internal R.children e) : L.pathTariff R e ≤ c e + L.tax e := by
  unfold pathTariff Mark.adjust tax
  rw [Mark.ends]
  exact add_le_add le_rfl (sum_le_sum fun _ h => L.track_vertex he (Sym2.mem_toFinset.mp h))

theorem track_pair {s : Region.Step n} (hs : s ∈ (L.localPlan R).steps)
    (he : e ∈ betweenEdges s.U s.V) : L.pairTariff R e ≤ c e + L.tax e := by
  let q := L.localPlan R
  have a := (q.selected s hs).toAvailable
  have hit : Internal R.children e := ⟨s.U,a.sub a.left,s.V,a.sub a.right,a.adj.ne,he⟩
  unfold pairTariff Mark.adjust tax
  rw [Mark.ends]
  refine add_le_add le_rfl (sum_le_sum fun v hv => ?_)
  rcases L.mark_spec R.level v with h|⟨S,hS,⟨W,hw,hm⟩,eq⟩
  · exact h.le.trans (L.allocation_nn _ _)
  have hv' := Sym2.mem_toFinset.mp hv
  rcases hS.eq_or_lt with eh|lt
  · have hW := (L.localPlan S).ordinary_final hw
    have hW' := (L.localPlan S).final_sub hW
    have eS : S = R := by
      by_contra ne
      have hp : v ∈ R.P := (endpoints he hv').elim (fun h => (R.mem_children.mp (a.sub a.left)).2 h)
        (fun h => (R.mem_children.mp (a.sub a.right)).2 h)
      exact disjoint_left.mp (Region.disjoint eh ne) ((S.mem_children.mp hW').2 hm) hp
    subst S
    have off (Y) (hy : Y ∈ s.ends) (hv : v ∈ Y) : False := by
      have ne : Y ≠ W := fun eq => q.end_not_final hs hy (eq.symm ▸ hW)
      exact disjoint_left.mp (R.children_disjoint (a.sub (Region.Step.ends_sub a hy)) hW' ne) hv hm
    exact ((endpoints he hv').elim (off _ s.on_left) (off _ s.on_right)).elim
  exact eq.le.trans ((L.mark_lower (j := R.level-1) (by omega) hw hm).trans
    (L.track_vertex hit hv'))

end Schedules

end Reservations.Bands
