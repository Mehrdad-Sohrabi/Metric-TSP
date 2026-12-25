import Reservations.PathPairReserve

/-!
# Section 6.3, reservations in the removal order

After fixing side attachments, the actual crossing parity selects the
principal reservation. The selected tracking multiset remains inside
the retained edges, with at most one mate for each step.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Paths.Pairs
set_option maxHeartbeats 3300000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) (R : d.Region) (s : Region.Step n)

def stepAllowance := L.mainAllowance R s + (Column.mu:ℝ)*R.price*(s.increase R)

variable {R s}

theorem exact_step (hc : IsMetric c) (a : s.Choice R) (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), StepKit R s G K ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
      (∀ p ∈ D, p ∈ betweenEdges s.U s.V) ∧
      Charge c c x K + L.markBalance R D ≤ L.stepAllowance R s := by
  have ha := a.toAvailable
  obtain ⟨v⟩ := attach ha
  obtain ⟨K,D,hk,hd,hcard,hD,hcost⟩ := L.main_reservation hc a (G+v.kept)
  refine ⟨(v.kept,0)+K,D,⟨?_,?_,?_,?_,?_⟩,?_,hcard,hD,?_⟩
  · exact clean_add.mpr ⟨clean_no_test (fun i hi => live_safe ha (v.internal ha hi)),hk.clean⟩
  · exact (no_test G v.kept).seq hk.odd (quiet_no_test _ _)
  · intro i hi
    exact (Multiset.mem_add.mp hi).elim (fun h => v.internal ha h) (hk.location i)
  · intro r hr
    exact hk.witness r (by simpa using hr)
  · intro A hp hw hf
    obtain ⟨h1,h2⟩ := passed_add.mp hp
    exact v.connected ha hw hf h1.1 (hk.connect A h2 hw hf)
  · exact hd.trans (le_add_self)
  have hs : cost c v.kept ≤ (Column.mu:ℝ)*R.price*(s.increase R) := by
    rw [SideLinks.kept,cost_copies]
    refine (sum_le_sum v.cheap).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha.side_count)
      (mul_nonneg (by norm_num [Column.mu,Column.rho]) (d.positive R.level).le)
  rw [map_add,charge_no_test,stepAllowance]
  linarith only [hcost,hs]

structure MarkedOpening {Y : Finset (Piece n)} (q : Schedule R Y) (G : Edges n)
    (K : Kit n) (D : Edges n) : Prop where
  opened : Opening R Y q.final G K
  inside : D ≤ K.1
  count : D.card ≤ q.steps.card
  mate : ∀ p ∈ D, ∃ s ∈ q.steps, p ∈ betweenEdges s.U s.V

theorem opening_price (hc : IsMetric c) {Y : Finset (Piece n)} (p : Schedule R Y)
    (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), MarkedOpening p G K D ∧
      Charge c c x K + L.markBalance R D ≤ ∑ s ∈ p.steps, L.stepAllowance R s := by
  suffices aux : ∀ S : Finset (Region.Step n), ∀ {Z} (q : Schedule R Z), q.steps = S →
      ∀ G : Edges n, ∃ (K : Kit n) (D : Edges n), MarkedOpening q G K D ∧
        Charge c c x K + L.markBalance R D ≤ ∑ s ∈ q.steps, L.stepAllowance R s
    from aux p.steps p rfl G
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Z t eq G
    subst S
    by_cases hh : t.steps.Nonempty
    · obtain ⟨s,hs,hZ,u,hf,hsteps⟩ := t.first hh
      subst Z
      have ha := (t.selected s hs).toAvailable
      obtain ⟨a,D,h,hd,hc',hm,ca⟩ := L.exact_step hc (t.selected _ hs) G
      obtain ⟨b,E,k,cb⟩ := ih _ (erase_ssubset hs) u hsteps (G+a.1)
      obtain ⟨ko,ke,kn,km⟩ := k
      rw [hf] at ko
      rw [hsteps] at cb kn km
      refine ⟨a+b,D+E,⟨opening_cons ha (t.after _ hs) h ko,add_le_add hd ke,?_,?_⟩,?_⟩
      · rw [Multiset.card_add]
        have h' := card_erase_add_one hs
        omega
      · intro p hp
        rcases Multiset.mem_add.mp hp with h|h
        · exact ⟨s,hs,hm p h⟩
        obtain ⟨s',hs',hh'⟩ := km p h
        exact ⟨s',(mem_erase.mp hs').2,hh'⟩
      rw [map_add,← add_sum_erase t.steps _ hs,markBalance,cost_add,Multiset.card_add,Nat.cast_add]
      unfold markBalance at ca cb
      linarith only [ca,cb]
    have eq : t.final = Z := Subset.antisymm t.final_sub
      (fun _ hz => (t.cover _ hz).resolve_right (fun ⟨s,hs,_⟩ => hh ⟨s,hs⟩))
    refine ⟨0,0,⟨?_,le_rfl,by simp,by simp⟩,?_⟩
    · rw [eq]
      exact empty_opening R _ _
    simp [markBalance,cost,not_nonempty_iff_eq_empty.mp hh]

end Reservations.Bands.Schedules
