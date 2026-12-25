import CloudFlexWiringForms
import CloudFlexTicket
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Correctness of the five attachment menus

A menu is computed from the raw site, its contributors, the request
kind, the requested amount, and the prescribed source where relevant.
The lemma for witnesses uses the existence of a valid selection to
discharge the universal separation condition.
-/
noncomputable section
namespace Reservations.Paper.Attach
open Finset TSPGap Classical RecursiveTSP RecursiveTSP.Price Column Grid Bands.Schedules Laminar
open Assembly Assembly.SiteRequests Assembly.SiteRequests.Selection Bands.Region.Schedule Discount
open MetricTSP Assembly.Cheap SmallCut Flex Flex.Measure
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec (n+1)} {D : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : D.Schedules hx} {i : Fin L.m} {Z : SiteRequests L} {A : ExtraAttachments L}
  {a : Fin L.m → ℝ} {b : Ticket} {r : ℝ}

structure TicketAt (L : D.Schedules hx) (i : Fin L.m) (b : Ticket) (r : ℝ) : Prop where
  site : Snapshot L i b.1.1
  amount : 0 < b.2.1 ↔ 0 < r

theorem TicketAt.offers (h : TicketAt L i b r) {good : Adjacency D → Prop}
    (outside : ∀ E, good E → Outgoing L i E)
    (test : ∀ E, Outgoing L i E → ∀ e, DescribesPair E e → (admitted b e = true ↔ good E)) :
    ListsChoices good r (alternatives b) := by
  refine ⟨h.amount,?_,?_⟩
  · intro e he
    obtain ⟨hm,ok⟩ := List.mem_filter.mp he
    obtain ⟨E,ho,hd⟩ := h.site.of_channel hm
    exact ⟨E,(test E ho e hd).mp ok,hd⟩
  intro E hg
  have ho := outside E hg
  obtain ⟨e,he,hd⟩ := h.site.channel_of ho
  exact ⟨e,List.mem_filter.mpr ⟨he,(test E ho e hd).mpr hg⟩,hd⟩

structure ForPrimary (j : Z.Index) (b : Ticket) : Prop extends TicketAt L j.1 b (Z.mass j) where
  ordinary : ∀ U, j.2.val = some U → b.2.2.1 = 0 ∧ members (n+1) b.2.2.2 = U ∧
    (b.1.2.map (members (n+1))).toFinset = (L.localPlan (L.site j.1)).contributes
  witness : j.2.val = none → b.2.2.1 = 1

theorem ForPrimary.offered {j : Z.Index} (h : ForPrimary j b) (H : Z.Selection) :
    ListsChoices (Z.correctFor j) (Z.mass j) (alternatives b) := by
  apply h.toTicketAt.offers fun E g => ⟨g.1,g.2.1,g.2.2.1⟩
  intro E ho e hd
  cases hkind : j.2.val with
  | none =>
    have separated := ((H.valid j).2.2.2.2 hkind).2
    have ok : admitted b e = true ↔ E.V ∉ (L.step j.1).C := by
      simp only [admitted,h.witness hkind,show (1 == (0:ℕ)) = false by decide,
        Bool.false_eq_true,ite_false,beq_self_eq_true,ite_true,
        Bool.not_eq_true',← Bool.not_eq_true,h.site.inside_iff,hd.2]
    rw [ok]
    exact ⟨fun hs => ⟨ho.1,ho.2.1,ho.2.2,fun _ he => (by simp [hkind] at he),
      fun _ => ⟨hs,separated⟩⟩,fun hg => (hg.2.2.2.2 hkind).1⟩
  | some U =>
    obtain ⟨kind,hu,hk⟩ := h.ordinary U hkind
    have beginAt : equalCity b.1.1.1.1.1 e.1 b.2.2.2 = true ↔ E.U = U := by
      rw [h.site.size,equalCity_iff,hd.1,hu]
    have ok : admitted b e = true ↔ E.U = U ∧ withLargeTarget L j.1 E.U E.V := by
      simp only [admitted,kind,beq_self_eq_true,ite_true,Bool.and_eq_true,
        beginAt,h.site.allowed_iff hk,hd.1,hd.2]
    rw [ok]
    constructor
    · rintro ⟨he,hs⟩
      refine ⟨ho.1,ho.2.1,ho.2.2,?_,fun k => (by simp [hkind] at k)⟩
      intro V hv
      have eq := Option.some.inj (hkind.symm.trans hv)
      exact ⟨he.trans eq,he.trans eq ▸ hs⟩
    intro hg
    have h' := hg.2.2.2.1 U hkind
    exact ⟨h'.1,by rw [h'.1]; exact h'.2⟩

theorem forFar {j : FarIndex a} (h : TicketAt L j.val b (a j.val)) (kind : b.2.2.1 = 2) :
    ListsChoices (farEligible j) (a j.val) (alternatives b) := by
  apply h.offers (good:=farEligible j) fun E g =>
    ⟨g.1,g.2.1.symm ▸ (smallerEnd_spec L j.val).1,g.2.2.2⟩
  intro E ho e hd
  have eq : equalCity b.1.1.1.1.1 e.1 (lesser b.1.1) = true ↔ E.U = smallerEnd L j.val := by
    rw [h.site.size,equalCity_iff,hd.1,h.site.lesser_eq]
  simp [admitted,kind,eq,h.site.inside_iff,hd.2,farEligible,ho.1,ho.2.2]

theorem forExtra {j : A.Index} {H : Z.Selection} (ha : A.Valid H)
    (h : TicketAt L j.val.1 b (A.out j.val.1 j.val.2)) (kind : b.2.2.1 = 3)
    (src : members (n+1) b.2.2.2 = j.val.2) :
    ListsChoices (extraEligible j) (A.out j.val.1 j.val.2) (alternatives b) := by
  apply h.offers (good:=extraEligible j) fun E g =>
    ⟨g.1,g.2.1.symm ▸ (ha.active _ _ (.inl j.property)).2,g.2.2⟩
  intro E ho e hd
  have eq : equalCity b.1.1.1.1.1 e.1 b.2.2.2 = true ↔ E.U = j.val.2 := by
    rw [h.site.size,equalCity_iff,hd.1,src]
  simp [admitted,kind,eq,extraEligible,ho.1,ho.2.2]

theorem forDormant {j : Dormant L} (h : TicketAt L j.val b 0) (kind : b.2.2.1 = 4) :
    ListsChoices (dormantEligible j) 0 (alternatives b) := by
  apply h.offers (good:=dormantEligible j) fun E g => ⟨g.1,g.2.1.symm ▸ (show L.U j.val ∈ (L.step j.val).ends
    from mem_insert_self ..),g.2.2.1⟩
  intro E ho e hd
  have eq : equalCity b.1.1.1.1.1 e.1 b.1.1.2.1.1.1 = true ↔ E.U = L.U j.val := by
    rw [h.site.size,equalCity_iff,hd.1,h.site.atStep.first]
    rfl
  simp [admitted,kind,eq,h.site.cheapArc_iff,hd.1,hd.2,dormantEligible,ho.1,ho.2.2]
  intro he
  rw [he]

end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.ForPrimary.offered
#print axioms Reservations.Paper.Attach.forDormant
