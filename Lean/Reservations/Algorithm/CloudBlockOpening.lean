import CloudBlockPrincipal
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Sequentially print opening packets. The live cardinality strictly
decreases on each removal, so the list order is forced. -/
namespace Reservations.Paper.Basis.Pairs
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands Region Region.Step Region.Schedule Schedules Grid Paths.Global Route Residual Paths.Pairs
open Paper.Cable
set_option maxHeartbeats 4400000
set_option maxRecDepth 8900

def printFirst : List Ticket → Rows → Slip
  | [], _ => ([],[])
  | t::ts, es => let x := issue t es; x.join (printFirst ts (es ++ x.1))

noncomputable section
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {R : d.Region} {s : Region.Step n} {L : d.Schedules hx} {z : Ticket}

def Packed (L : d.Schedules hx) (R : d.Region) (ts : List Ticket) : Prop :=
  ∃ (rs : List (Region.Step n)) (label : Region.Step n → Ticket),
    rs.Nodup ∧ rs.toFinset = (L.localPlan R).steps ∧
    rs.Pairwise (fun r s => s.live.card ≤ r.live.card) ∧ ts = rs.map label ∧
    ∀ s ∈ (L.localPlan R).steps, Nonempty (Ready L R s (label s))

theorem purchase (hc : IsMetric c) (a : s.Choice R) (u : Ready L R s z)
    (G : Edges n) (es : Rows) :
    ∃ (K : Kit n) (D : Edges n), StepKit R s G K ∧ Nonempty (Pattern R s K.1 D) ∧ D ≤ K.1 ∧ D.card ≤ 1 ∧
      (∀ p ∈ D, p ∈ betweenEdges s.U s.V) ∧
      Charge c c x K + L.markBalance R D ≤ L.stepAllowance R s ∧
      (Copies G es → Codes K (issue z es)) := by
  have ha := a.toAvailable
  let v := u.sides
  obtain ⟨K,D,hk,⟨e,he,hke⟩,hd,hcard,hD,hcost,hw⟩ := principal hc a u (G+v.kept) (es ++ z.1)
  refine ⟨(v.kept,0)+K,D,⟨?_,?_,?_,?_,?_⟩,?_,?_,hcard,hD,?_,?_⟩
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
  · have hs : cost c v.kept ≤ (Column.mu:ℝ)*R.price*(s.increase R) := by
      rw [SideLinks.kept,cost_copies]
      refine (sum_le_sum v.cheap).trans ?_
      rw [sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ha.side_count)
        (mul_nonneg (by norm_num [Column.mu,Column.rho]) (d.positive R.level).le)
    rw [map_add,charge_no_test,stepAllowance]
    linarith only [hcost,hs]
  intro h
  have hv : Codes (v.kept,0) (z.1,[]) := ⟨u.output,.nil⟩
  exact hv.join (hw (h.append u.output))

theorem ordered_first {Z} (p : Schedule R Z) {ss : List (Region.Step n)}
    (_nd : (s::ss).Nodup) (ord : (s::ss).Pairwise (fun r t => t.live.card ≤ r.live.card))
    (eq : (s::ss).toFinset = p.steps) :
    s.live = Z ∧ ∃ tail : Schedule R s.rest, tail.final = p.final ∧
      tail.steps = p.steps.erase s := by
  have hs : s ∈ p.steps := by simp [←eq]
  obtain ⟨r,hr,hZ,u,hf,hu⟩ := p.first ⟨s,hs⟩
  suffices r = s by subst r; exact ⟨hZ,u,hf,hu⟩
  by_contra ne
  have small : s.live ⊆ r.rest := u.initial _ (by rw [hu];exact mem_erase.mpr ⟨Ne.symm ne,hs⟩)
  have mem : r ∈ s::ss := List.mem_toFinset.mp (eq.symm ▸ hr)
  have high := (List.pairwise_cons.mp ord).1 r ((List.mem_cons.mp mem).resolve_left ne)
  exact ((card_le_card small).trans_lt (card_lt_card
    (rest_strict (p.selected r hr).toAvailable))).not_ge high

theorem execute {ts : List Ticket} (hc : IsMetric c) (packed : Packed L R ts) (G : Edges n)
    (es : Rows) :
    ∃ (K : Kit n) (D : Edges n), MarkedOpening (L.localPlan R) G K D ∧
      RankData (L.localPlan R) (L.localPlan R) K.1 D ∧
      Charge c c x K + L.markBalance R D ≤
        ∑ s ∈ (L.localPlan R).steps, L.stepAllowance R s ∧
      (Copies G es → Codes K (printFirst ts es)) := by
  obtain ⟨rs,label,nd,eq,ord,rfl,hl⟩ := packed
  let q := L.localPlan R
  suffices aux : ∀ rs : List (Region.Step n), rs.Nodup →
      rs.Pairwise (fun r s => s.live.card ≤ r.live.card) →
      ∀ {Z} (p : Schedule R Z), rs.toFinset = p.steps → p.steps ⊆ q.steps →
      ∀ (G : Edges n) (es : Rows), ∃ (K : Kit n) (D : Edges n), MarkedOpening p G K D ∧
        RankData q p K.1 D ∧
        Charge c c x K + L.markBalance R D ≤ ∑ s ∈ p.steps, L.stepAllowance R s ∧
        (Copies G es → Codes K (printFirst (rs.map label) es))
    from aux rs nd ord q eq Subset.rfl G es
  intro rs
  induction rs with
  | nil =>
    intro _ _ Z p eq hsub G es
    have hh : ¬ p.steps.Nonempty := by simp [←eq]
    have hz : p.final = Z := Subset.antisymm p.final_sub
      (fun _ hz => (p.cover _ hz).resolve_right (fun ⟨s,hs,_⟩ => hh ⟨s,hs⟩))
    refine ⟨0,0,⟨?_,le_rfl,by simp [←eq],by simp⟩,
      RankData.nil p (not_nonempty_iff_eq_empty.mp hh) hz,?_,fun _ => Codes.empty⟩
    · rw [hz]
      exact empty_opening R _ _
    simp [markBalance,cost,not_nonempty_iff_eq_empty.mp hh]
  | cons s ss ih =>
    intro nd ord Z p eq hsub G es
    have hs : s ∈ p.steps := by simp [←eq]
    obtain ⟨hZ,u,hf,hsteps⟩ := ordered_first p nd ord eq
    subst Z
    obtain ⟨ns,nd⟩ := List.nodup_cons.mp nd
    have he : ss.toFinset = u.steps := by
      rw [hsteps,←eq,List.toFinset_cons,erase_insert (by simpa using ns)]
    have ha := (p.selected s hs).toAvailable
    obtain ⟨ready⟩ := hl s (hsub hs)
    obtain ⟨a,D,h,⟨pat⟩,hd,hc',hm,ca,wa⟩ := purchase hc (p.selected _ hs) ready G es
    obtain ⟨b,E,k,g,cb,wb⟩ := ih nd (List.pairwise_cons.mp ord).2 u he
      (by rw [hsteps];exact (erase_subset _ _).trans hsub) (G+a.1) (es ++ (issue (label s) es).1)
    obtain ⟨ko,ke,kn,km⟩ := k
    rw [hf] at ko
    rw [hsteps] at cb kn km
    refine ⟨a+b,D+E,⟨opening_cons ha (p.after _ hs) h ko,add_le_add hd ke,?_,?_⟩,
      g.restore hs (hsub hs) hf hsteps pat,?_,?_⟩
    · rw [Multiset.card_add]
      have h' := card_erase_add_one hs
      omega
    · intro u hu
      rcases Multiset.mem_add.mp hu with h|h
      · exact ⟨s,hs,hm u h⟩
      obtain ⟨s',hs',hh'⟩ := km u h
      exact ⟨s',(mem_erase.mp hs').2,hh'⟩
    · rw [map_add,← add_sum_erase p.steps _ hs,markBalance,cost_add,Multiset.card_add,Nat.cast_add]
      unfold markBalance at ca cb
      linarith only [ca,cb]
    intro he
    exact (wa he).join (wb (he.append (wa he).edges))

theorem opens {α : Type} (hc : IsMetric c) {task : d.Region → α} (jobs : α → List Ticket)
    (ok : ∀ R, Packed L R (jobs (task R))) :
    Opens (fun t => printFirst (jobs t)) L task :=
  fun R G es => execute hc (ok R) G es

end
end Reservations.Paper.Basis.Pairs
#print axioms Reservations.Paper.Basis.Pairs.opens
