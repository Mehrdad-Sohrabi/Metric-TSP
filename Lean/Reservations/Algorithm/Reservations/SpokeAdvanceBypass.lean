import Reservations.SiteNextAnchors
import Reservations.SiteTodayGeometry
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The path property of the unique anchors (§12, lines 5225–5247)

If some contact B can be bypassed on a path to the anchor, choose
a deepest contact X among the contacts cut off by deleting B. Every
other contact still has a path to the root after deleting X. The
farthest-contact inequality then makes X a second heavy contact.
-/
namespace Reservations.Deepest
open Finset RecursiveTSP.Price.Exposure

theorem unavoidable {α : Type*} [DecidableEq α] {G : SimpleGraph α}
    {F N : Finset α} {r a : α} (off : r ∉ N)
    (reachable : ∀ u ∈ N, (remaining G F).Reachable r u)
    (unique : ∀ v ∈ N, (∀ u ∈ N, u ≠ v → (remaining G (F.erase v)).Reachable r u) → v = a) :
    ∀ b ∈ N, ¬ (remaining G (F.erase b)).Reachable r a := by
  classical
  intro b hb path
  let lost := N.filter fun u => ¬ (remaining G (F.erase b)).Reachable r u
  have bn : b ∈ lost := by
    refine mem_filter.mpr ⟨hb,?_⟩
    intro h
    obtain ⟨p⟩ := h.symm
    have nr : r ∉ ({b} : Set α) := fun e => off ((Set.mem_singleton_iff.mp e).symm ▸ hb)
    obtain ⟨e,_,he,_⟩ := p.exists_boundary_dart ({b} : Set α) (Set.mem_singleton _) nr
    exact (ne_of_mem_erase e.adj.2.1) (Set.mem_singleton_iff.mp he)
  obtain ⟨v,hv,deep⟩ := deepest_remaining F lost ⟨b,bn⟩
    (fun u hu => reachable u (mem_filter.mp hu).1)
  obtain ⟨hvN,blocked⟩ := mem_filter.mp hv
  apply blocked
  have eq : v = a := by
    apply unique v hvN
    intro u hu ne
    by_cases h : (remaining G (F.erase b)).Reachable r u
    · obtain ⟨p⟩ := h
      have avoid : v ∉ p.support := fun h => blocked ⟨p.takeUntil v h⟩
      have sub : (F.erase b).erase v ⊆ F.erase v := by
        intro w hw
        exact mem_erase.mpr ⟨(mem_erase.mp hw).1,mem_of_mem_erase (mem_of_mem_erase hw)⟩
      exact (reachable_erase p avoid).mono (remaining_mono G sub)
    exact deep u (mem_filter.mpr ⟨hu,h⟩) ne
  exact eq.symm ▸ path

end Reservations.Deepest

noncomputable section
namespace Reservations.Assembly
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open SiteRequests SiteRequests.Selection Bands.Region.Schedule Discount
set_option maxHeartbeats 1700000
set_option maxRecDepth 6500
open RecursiveTSP.Price.Exposure RecursiveTSP.Pricing Spokes.PieceBudget
namespace Discount.Cutoff.Bypass
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m} {U V K A B : Piece (n+1)} {t : ℝ}

def MustVisit (L : D.Schedules hx) (i : Fin L.m) (U V A : Piece (n+1)) : Prop :=
  ∀ B ∈ L.contactsAt i U,
    ¬ (remaining (L.site i).graph (((L.step i).live.erase U).erase B)).Reachable V A

include hx in
theorem of_farthest {s : Bands.Region.Step (n+1)} {R : D.Region}
    (h : s.Available R) {s₀ : Bands.Region.Step (n+1)}
    (same : s.live = s₀.live) (maximal : s₀.Maximal R)
    (small : cutSum x s.U - 2 ≤ Incidence.paperPolicy.y)
    (low : s.xw R ≤ Incidence.paperPolicy.θ)
    (only : ∀ v ∈ s.C, R.graph.Adj s.U v →
      1 - max (s₀.trial x).z Incidence.paperPolicy.fH - s.xw R ≤ R.link s.U v → v = A) :
    ∀ B ∈ s.C.filter (R.graph.Adj s.U),
      ¬ (remaining R.graph ((s.live.erase s.U).erase B)).Reachable s.V A := by
  refine Deepest.unavoidable (fun hV => ne_of_mem_erase (h.C_sub (mem_filter.mp hV).1) rfl)
    (fun v hv => h.reach_C (mem_filter.mp hv).1) ?_
  intro v hv deepest
  obtain ⟨hv,hv'⟩ := mem_filter.mp hv
  exact only v hv hv' (Bands.Region.Step.farthest_contact_maximal hx h same maximal small low hv hv'
    (fun u hu adj => deepest u (mem_filter.mpr ⟨hu,adj⟩)))

theorem mass_rate (hi : farClass L i) :
    let s := L.step i
    let R := L.site i
    s.xw R ≤ Incidence.paperPolicy.θ ∧ s.swapEnds.xw R ≤ Incidence.paperPolicy.θ ∧
      anchorMass L i ≤ 1 - (fH:ℝ) - s.xw R ∧
      anchorMass L i ≤ 1 - (fH:ℝ) - s.swapEnds.xw R := by
  intro s R
  obtain ⟨u,v⟩ := (L.localPlan _).xw_loss hx (L.in_plan i)
  have le : farLoss R s ≤ Incidence.paperPolicy.θ :=
    hi.2.1.le.trans (show (0.063:ℝ) ≤ (Column.theta:ℝ) by norm_num [Column.theta])
  refine ⟨u.trans le,v.trans le,?_⟩
  by_cases h : farLoss (L.site i) (L.step i) ≤ 0.05
  · rw [anchorMass,ite_eq_left h]
    exact ⟨sub_le_sub_left (u.trans h) _,sub_le_sub_left (v.trans h) _⟩
  rw [anchorMass,ite_eq_right h]
  exact ⟨sub_le_sub_left (u.trans hi.2.1.le) _,sub_le_sub_left (v.trans hi.2.1.le) _⟩

theorem left (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i (L.U i) (anchorMass L i)) :
    MustVisit L i (L.U i) (L.V i) X.A := by
  obtain ⟨a,_,_,_⟩ := connector_inputs L i hi.1
  have hs : cutSum x (L.step i).U - 2 ≤ Incidence.paperPolicy.y :=
    a.excess.trans (show (0.23:ℝ) ≤ (y:ℝ) by norm_num [y])
  refine of_farthest (hx:=hx) (L.avail i) rfl (L.maximal_of_rate full a.rate_high)
    hs (mass_rate hi).1 ?_
  intro v hv edge heavy
  rw [L.max_rate_fH a.rate_high] at heavy
  exact (heavy_contacts hi full).1.unique
    ⟨mem_filter.mpr ⟨hv,edge⟩,(mass_rate hi).2.2.1.trans heavy⟩
    ⟨(mem_filter.mp X.final).1,X.heavy⟩

theorem right (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (Y : L.Anchor i (L.V i) (anchorMass L i)) :
    MustVisit L i (L.V i) (L.U i) Y.A := by
  obtain ⟨a,_,_,_⟩ := connector_inputs L i hi.1
  have hs : cutSum x (L.step i).V - 2 ≤ Incidence.paperPolicy.y :=
    ((le_max_right _ _).trans hi.1.2.2.2.2.2.1.le).trans
      (show (0.23:ℝ) ≤ (y:ℝ) by norm_num [y])
  refine of_farthest (hx:=hx) (s₀:=L.step i) (L.avail i).swapEnds rfl
    (L.maximal_of_rate full a.rate_high) hs (mass_rate hi).2.1 ?_
  intro v hv edge heavy
  rw [L.max_rate_fH a.rate_high] at heavy
  exact (heavy_contacts hi full).2.unique
    ⟨mem_filter.mpr ⟨hv,edge⟩,(mass_rate hi).2.2.2.trans heavy⟩
    ⟨(mem_filter.mp Y.final).1,Y.heavy⟩

end Discount.Cutoff.Bypass
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.left
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.right
