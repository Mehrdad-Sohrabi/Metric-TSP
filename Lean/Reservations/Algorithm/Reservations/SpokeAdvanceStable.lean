import Reservations.SpokeAdvancePartition

/-! The purchases reconnect every edge of the original stage, after
contracting the earlier edges. Express connectivity using invariant
predicates to allow both full and prefix walk certificates. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {F Y : Labels n} {P : Fin n → Prop} {u v : Fin n}
  {W : Realized L T} {D : Slot L i}

def Stable (P : Fin n → Prop) (F : Labels n) : Prop :=
  ∀ u v, s(u,v) ∈ F → (P u ↔ P v)

theorem Stable.path (s : Stable P F) (r : (edgeGraph F).Reachable u v) :
    P u ↔ P v := by
  have aux : ∀ {u v}, (edgeGraph F).Reachable u v → P u → P v :=
    fun h p => Bands.propagate_reachable h _ p fun a b q adj =>
      (s a b (edgeGraph_adj.mp adj).1).mp q
  exact ⟨aux r,aux r.symm⟩

theorem Stable.initial (hT : Bands.Greedy L.priorityKey T) (down : Bands.Down L.priorityKey F)
    (s : Stable P (T ∩ F)) : Stable P F := by
  intro a b he
  have r := (edgeGraph_adj.mpr ⟨he,mt Sym2.mk_isDiag_iff.mpr
    (mem_filter.mp (down.1 he)).2⟩).reachable
  rw [← hT.prefix_reach _ down] at r
  exact s.path r

theorem stage_down (L : d.Schedules hx) (i : Fin L.m) :
    Bands.Down L.priorityKey (L.pre i ∪ L.allBills i) := by
  refine ⟨union_subset (L.pre_down i).1 (filter_subset _ _),?_⟩
  intro e he f hf h
  rcases mem_union.mp he with old|cur
  · exact mem_union_left _ ((L.pre_down i).2 e old f hf h)
  have st := (mem_filter.mp cur).2
  rcases L.priority_le.mp h with less|⟨band,less|⟨same,_⟩⟩
  · exact mem_union_left _ (mem_filter.mpr ⟨hf,.inl (less.trans_eq (L.stage_spec st).1.1)⟩)
  · exact mem_union_left _ (mem_filter.mpr ⟨hf,.inr ⟨band.trans (L.stage_spec st).1.1,
      Nat.le_of_lt_succ (less.trans_eq st)⟩⟩)
  exact mem_union_right _ (mem_filter.mpr ⟨hf,same.trans st⟩)

theorem purchase_covers {incl : L.pre i ⊆ F}
    (Q : Purchase W (groups L i F incl) D Y) (prev : Stable P F)
    (now : Stable P (bought D Y)) : Stable P (L.allBills i) := by
  obtain ⟨u,hu,v,hv,he⟩ := (mem_filter.mp (Slot.original W i).pair).2
  change W.plan.a i = s(u,v) at he
  have mid : P u ↔ P v := now u v (by rw [←he,←Q.mate]; exact mem_insert_self ..)
  have same : ∀ a ∈ L.U i ∪ L.V i, P u ↔ P a := by
    intro a ha
    have sub := edgeGraph_mono ((L.lower_pre i).trans incl)
    rcases mem_union.mp ha with left|right
    · exact prev.path (((L.U_cell i).reach hu left).mono sub)
    exact mid.trans (prev.path (((L.V_cell i).reach hv right).mono sub))
  have reaches {C : Piece n} (hC : C ∈ parts L i F) :
      ∀ b ∈ C, P u ↔ P b := by
    obtain ⟨e,mem,link⟩ : ∃ e ∈ bought D Y, e ∈ links L i C := by
      by_cases eq : C = D.C
      · subst C
        exact ⟨_,mem_insert_of_mem (mem_insert_self ..),linked D.ends.mem.2 Q.link⟩
      obtain ⟨e,he,hit,_⟩ := Q.owns C (mem_erase.mpr ⟨eq,hC⟩)
      exact ⟨e,mem_insert_of_mem (mem_insert_of_mem he),hit⟩
    obtain ⟨a,ha,x,hx,rfl⟩ := ends_part link
    exact fun b hb => (same _ ha).trans ((now a x mem).trans (prev.path (part_path hC hx hb)))
  intro a b ed
  rcases classify F ed with pair|⟨C,hC,link⟩
  · rcases mem_betweenEdges_pair.mp pair with q|q
    · exact (same a (mem_union_left _ q.1)).symm.trans (same b (mem_union_right _ q.2))
    exact (same a (mem_union_right _ q.2)).symm.trans (same b (mem_union_left _ q.1))
  obtain ⟨x,hx,y,hy,eq⟩ := ends_part link
  have rel := (same x hx).symm.trans (reaches hC y hy)
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact rel
  exact rel.symm

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.purchase_covers
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.stage_down
