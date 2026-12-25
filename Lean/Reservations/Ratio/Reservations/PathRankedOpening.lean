import Reservations.PathOpeningRank

/-!
# Section 6.3, retaining rank information with the priced pair choices

The physical choices are made in live-set order, including the side
links before the principal parity test. Their prices and both carrier
counts hold simultaneously for every incoming multiset.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Region Region.Step Region.Schedule Grid Paths.Global Route Paths.Pairs
set_option maxHeartbeats 3500000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  (L : d.Schedules hx) {R : d.Region} {s : Region.Step n}

theorem ranked_step (hc : IsMetric c) (a : s.Choice R) (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), StepKit R s G K ∧ Nonempty (Pattern R s K.1 D) ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
      (∀ p ∈ D, p ∈ betweenEdges s.U s.V) ∧
      Charge c c x K + L.markBalance R D ≤ L.stepAllowance R s := by
  have ha := a.toAvailable
  obtain ⟨v⟩ := attach ha
  obtain ⟨K,D,hk,⟨e,he,hke⟩,hd,hcard,hD,hcost⟩ := L.record_principal hc a (G+v.kept)
  refine ⟨(v.kept,0)+K,D,⟨?_,?_,?_,?_,?_⟩,?_,?_,hcard,hD,?_⟩
  · exact clean_add.mpr ⟨clean_no_test (fun i hi => live_safe ha (v.internal ha hi)),hk.clean⟩
  · exact (no_test G v.kept).seq hk.odd (quiet_no_test _ _)
  · intro i hi
    exact (Multiset.mem_add.mp hi).elim (fun h => v.internal ha h) (hk.location i)
  · intro r hr
    exact hk.witness r (by simpa using hr)
  · intro A hp hw hf
    obtain ⟨h1,h2⟩ := passed_add.mp hp
    exact v.connected ha hw hf h1.1 (hk.connect A h2 hw hf)
  · exact ⟨⟨v,e,he,by rw [← hke];exact hd,congrArg (v.kept+·) hke⟩⟩
  · exact hd.trans (le_add_self)
  have hs : cost c v.kept ≤ (Column.mu:ℝ)*R.price*(s.increase R) := by
    rw [SideLinks.kept,cost_copies]
    refine (sum_le_sum v.cheap).trans ?_
    rw [sum_const,nsmul_eq_mul,mul_comm]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha.side_count)
      (mul_nonneg (by norm_num [Column.mu,Column.rho]) (d.positive R.level).le)
  rw [map_add,charge_no_test,stepAllowance]
  linarith only [hcost,hs]

theorem ranked_opening (hc : IsMetric c) (q : Schedule R R.children) (G : Edges n) :
    ∃ (K : Kit n) (D : Edges n), MarkedOpening q G K D ∧ RankData q q K.1 D ∧
      Charge c c x K + L.markBalance R D ≤ ∑ s ∈ q.steps, L.stepAllowance R s := by
  suffices aux : ∀ S : Finset (Region.Step n), ∀ {Z} (p : Schedule R Z), p.steps = S →
      p.steps ⊆ q.steps → ∀ G : Edges n, ∃ (K : Kit n) (D : Edges n), MarkedOpening p G K D ∧
        RankData q p K.1 D ∧
        Charge c c x K + L.markBalance R D ≤ ∑ s ∈ p.steps, L.stepAllowance R s
    from aux q.steps q rfl Subset.rfl G
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro Z p eq hsub G
    subst S
    by_cases hh : p.steps.Nonempty
    · obtain ⟨s,hs,hZ,u,hf,hsteps⟩ := p.first hh
      subst Z
      have ha := (p.selected s hs).toAvailable
      obtain ⟨a,D,h,⟨pat⟩,hd,hc',hm,ca⟩ := L.ranked_step hc (p.selected _ hs) G
      obtain ⟨b,E,k,g,cb⟩ := ih _ (erase_ssubset hs) u hsteps
        (by rw [hsteps];exact (erase_subset _ _).trans hsub) (G+a.1)
      obtain ⟨ko,ke,kn,km⟩ := k
      rw [hf] at ko
      rw [hsteps] at cb kn km
      refine ⟨a+b,D+E,⟨opening_cons ha (p.after _ hs) h ko,add_le_add hd ke,?_,?_⟩,
        g.restore hs (hsub hs) hf hsteps pat,?_⟩
      · rw [Multiset.card_add]
        have h' := card_erase_add_one hs
        omega
      · intro u hu
        rcases Multiset.mem_add.mp hu with h|h
        · exact ⟨s,hs,hm u h⟩
        obtain ⟨s',hs',hh'⟩ := km u h
        exact ⟨s',(mem_erase.mp hs').2,hh'⟩
      rw [map_add,← add_sum_erase p.steps _ hs,markBalance,cost_add,Multiset.card_add,Nat.cast_add]
      unfold markBalance at ca cb
      linarith only [ca,cb]
    have eq : p.final = Z := Subset.antisymm p.final_sub
      (fun _ hz => (p.cover _ hz).resolve_right (fun ⟨s,hs,_⟩ => hh ⟨s,hs⟩))
    refine ⟨0,0,⟨?_,le_rfl,by simp,by simp⟩,
      RankData.nil p (not_nonempty_iff_eq_empty.mp hh) eq,?_⟩
    · rw [eq]
      exact empty_opening R _ _
    simp [markBalance,cost,not_nonempty_iff_eq_empty.mp hh]

end Reservations.Bands.Schedules
#print axioms Reservations.Bands.Schedules.ranked_opening
