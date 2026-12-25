import Reservations.CloudJointLayout
import Reservations.CloudJointLocal
import Reservations.CloudJointCertified
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The orientation of an active connector may be chosen from the
activity in the same band. Both incoming counts are even when the
connector is activated. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Batch
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
set_option maxHeartbeats 2300000
set_option maxRecDepth 7400
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {B : Batch W} {full : ∀ R, (L.localPlan R).Full}
  {lev : Fin L.m → ℕ} {ext : Fin L.m → Label (n+1)}
  {X : Piece (n+1)}

structure Flexible (B : Batch W) (full : ∀ R, (L.localPlan R).Full)
    (lev : Fin L.m → ℕ) (ext : Fin L.m → Label (n+1)) where
  flip : (Fin B.sites.card → Action) → Finset (Fin L.m)
  omitted : (Fin B.sites.card → Action) → Labels (n+1)
  on : ∀ a, flip a ⊆ B.active a
  previous : ∀ a b (l : Fin B.sites.card), (∀ j, j < l → a j = b j) →
    ∀ i, (L.site (B.pick l)).level < (L.site i).level → (i ∈ flip a ↔ i ∈ flip b)
  stable : ∀ a b (l : Fin B.sites.card), (∀ j, j < l → a j = b j) →
    ∀ e, d.s (L.site (B.pick l)).level < d.band e → (e ∈ omitted a ↔ e ∈ omitted b)
  replay : ∀ a, ((B.layout full (flip a)).rebuild W (B.active a) ext (omitted a)).Replayed lev a

theorem level_mono (le : i ≤ j) : (L.site i).level ≤ (L.site j).level := by
  rcases le.eq_or_lt with rfl|lt
  · exact le_rfl
  exact (L.rank lt).elim le_of_lt fun h => h.1.le

theorem same_avoid (lt : i < j) (eq : (L.site i).level = (L.site j).level)
    (hx : X ∈ (L.step i).ends) {Y A : Piece (n+1)}
    (hy : Y ∈ (L.step j).ends) (hA : A ∈ (L.localPlan (L.site j)).final)
    {e : Label (n+1)} (h : Links Y A e) : e ∉ cutEdges X := by
  obtain ⟨u,hu,v,hv,rfl⟩ := h
  have nu : u ∉ X := fun m => disjoint_left.mp (L.later_disjoint lt eq hy)
    (mem_biUnion.mpr ⟨_,L.ends_live hx,m⟩) hu
  have nv : v ∉ X := by
    by_cases same : L.site i = L.site j
    · rw [← same] at hA
      exact disjoint_left.mp (L.final_disjoint hA hx) hv
    exact fun h => disjoint_left.mp (Bands.Region.disjoint eq same).symm
      ((L.live_cell (L.final_live hA)).2 hv) ((L.end_cell hx).2 h)
  rw [mem_cutEdges_pair]
  rintro (⟨h,_⟩|⟨h,_⟩)
  · exact nu h
  exact nv h

theorem pick_cross (B : Batch W) (full : ∀ R, (L.localPlan R).Full) (F)
    (l : Fin B.sites.card) (s : Action) (hx : X ∈ (L.step i).ends)
    (lt : B.pick l < i) :
    (B.layout full F).fixedOf l s ∉ cutEdges X ∧ W.plan.a (B.pick l) ∉ cutEdges X := by
  have no : ∀ f, Realized.LiveLabel (Ps:=L) (B.pick l) f → f ∉ cutEdges X := by
    rintro f ⟨A,Y,hA,hY,u,hu,v,hv,rfl⟩
    exact L.not_cross (L.decided_of_lt lt) hA hY hu hv hx
  refine ⟨?_,no _ (B.live full F l _ (.inr (.inr (.inr rfl))))⟩
  cases s
  · exact no _ (B.live full F l _ (.inl rfl))
  · exact no _ (B.live full F l _ (.inr (.inl rfl)))
  exact no _ (B.live full F l _ (.inr (.inr (.inl rfl))))

namespace Flexible
variable (V : B.Flexible full lev ext)
def data (a : Fin B.sites.card → Action) := B.layout full (V.flip a)
def kit (a : Fin B.sites.card → Action) :=
  (V.data a).rebuild W (B.active a) ext (V.omitted a)

theorem certified (a : Fin B.sites.card → Action) :
    (V.data a).Certified lev a (V.kit a) := by
  refine ⟨V.replay a,W.starting_loopless (B.active a) ext (V.omitted a),?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro l
    by_cases h : B.pick l ∈ V.flip a
    · simp only [data,layout,ite_eq_left h]
      exact L.principal_disjoint_V _
    simp only [data,layout,ite_eq_right h]
    exact L.principal_disjoint_U _
  · exact fun j => (W.row (B.active a) ext (B.keep j)).sep
  · exact fun j => (W.row (B.active a) ext (B.keep j)).left
  · exact fun j => (W.row (B.active a) ext (B.keep j)).right
  · exact fun j => (mem_filter.mp (W.row (B.active a) ext (B.keep j)).pair).2
  · exact fun j => (mem_filter.mp (W.row (B.active a) ext (B.keep j)).second).2
  · exact fun j => (W.row (B.active a) ext (B.keep j)).repair
  · intro i j lt
    have q := (W.row (B.active a) ext (B.keep i)).safe (B.forward lt)
      (W.row (B.active a) ext (B.keep j)).ends.mem.1
    exact ⟨q.1,q.2.1⟩
  intro i l lt X hX
  have x : X ∈ (L.step (B.pick i)).ends := by
    rcases hX with rfl|rfl
    · exact (Rotation.ends W (V.flip a) _).1
    exact (Rotation.ends W (V.flip a) _).2
  exact ⟨(B.pick_cross full (V.flip a) l .on x (B.reverse lt)).1,
    (B.pick_cross full (V.flip a) l .offLeft x (B.reverse lt)).1,
    (B.pick_cross full (V.flip a) l .offRight x (B.reverse lt)).1,
    (B.pick_cross full (V.flip a) l .on x (B.reverse lt)).2⟩

theorem inactive {a : Fin B.sites.card → Action} {l : Fin B.sites.card}
    (h : a l ≠ .on) : B.pick l ∉ V.flip a := by
  intro bad
  obtain ⟨j,hj,eq⟩ := mem_image.mp (V.on a bad)
  obtain rfl := B.reverse.injective eq
  exact h (mem_filter.mp hj).2

theorem same_fix (a b : Fin B.sites.card → Action) (l : Fin B.sites.card)
    (eq : a l = b l) (same : B.pick l ∈ V.flip a ↔ B.pick l ∈ V.flip b) :
    (V.data a).fixedOf l (a l) = (V.data b).fixedOf l (b l) := by
  rw [eq]
  cases b l <;> simp only [SiteData.fixedOf,data,layout,expanded,restrictParts,id,
    Rotation.plan,Rotation.second,same]

theorem fixed_cross (a b : Fin B.sites.card → Action) (k : Fin B.sites.card)
    (hab : ∀ j, j < k → a j = b j) (l : Fin B.sites.card)
    (h : B.pick k ≤ i) (x : X ∈ (L.step i).ends) (ne : B.pick l ≠ i) :
    ((V.data a).fixedOf l (a l) ∈ cutEdges X ↔ (V.data b).fixedOf l (b l) ∈ cutEdges X) := by
  rcases lt_or_gt_of_ne ne with lt|gt
  · exact iff_of_false (B.pick_cross full (V.flip a) l (a l) x lt).1
      (B.pick_cross full (V.flip b) l (b l) x lt).1
  have eq := hab l (B.reverse.lt_iff_gt.mp (h.trans_lt gt))
  rcases (level_mono gt.le).eq_or_lt with same|high
  · by_cases active : a l = .on
    · have avoid (v : Fin B.sites.card → Action) (on : v l = .on) :
          (V.data v).fixedOf l (v l) ∉ cutEdges X := by
        rw [on]
        change (if B.pick l ∈ V.flip v then B.leftLink full l else B.rightLink full l) ∉ _
        split
        · exact same_avoid gt same x (mem_insert_self ..) (mem_filter.mp (B.first full l).final).2
            (mem_filter.mp (mem_inter.mp (L.anchorLink_spec _).1).1).2
        exact same_avoid gt same x (mem_insert_of_mem (mem_singleton_self _))
          (mem_filter.mp (B.second full l).final).2
          (mem_filter.mp (mem_inter.mp (L.anchorLink_spec _).1).1).2
      exact iff_of_false (avoid a active) (avoid b (eq.symm.trans active))
    rw [V.same_fix a b l eq (iff_of_false (V.inactive active)
      (V.inactive (fun m => active (eq.trans m))))]
  rw [V.same_fix a b l eq (V.previous a b k hab _ ((level_mono h).trans_lt high))]

end Flexible
end Reservations.Assembly.Discount.Cutoff.Batch
