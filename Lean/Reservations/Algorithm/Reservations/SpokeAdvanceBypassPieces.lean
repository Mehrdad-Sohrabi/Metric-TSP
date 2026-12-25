import Reservations.SpokeAdvanceBypass
import Reservations.SpokeAdvanceEarlySplit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every contact on the tested side lies in its anchor piece as
soon as that piece contains any opposite contact. In particular a
common anchor piece contains every contact, even when the two
anchors happen to be the same child. -/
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

theorem shore_path (w : Band D (L.site i).level t)
    {F : Finset (Piece (n+1))} (sub : shores D (L.site i).level K ⊆ F)
    (r : Reach (link c t) (shores D (L.site i).level K) A B) :
    (remaining (L.site i).graph F).Reachable A B := by
  induction r with
  | refl => exact SimpleGraph.Reachable.refl _
  | @tail u v _ edge ih =>
    obtain ⟨hu,hv,ne,e,he⟩ := edge
    obtain ⟨between,cheap⟩ := mem_inter.mp he
    obtain ⟨label,hp⟩ := mem_filter.mp cheap
    have a : (L.site i).graph.Adj u v :=
      ⟨ne,e,mem_inter.mpr ⟨between,mem_filter.mpr ⟨label,hp.trans_le w.2⟩⟩⟩
    have b : (remaining (L.site i).graph F).Adj u v := ⟨a,sub hu,sub hv⟩
    exact ih.trans b.reachable

theorem shore_eq (w : Band D (L.site i).level t)
    (loc : Located L (L.site i).level t K)
    (ha : A ∈ shores D (L.site i).level K) : part L t A = K := by
  obtain ⟨u,hu,eq⟩ := mem_image.mp ha
  have h : u ∈ A := eq ▸ own_vertex D _ _
  have cell : D.Cell (L.site i).level A := eq ▸ vertex_cell D _ _
  rw [part_eq w (i:=i) rfl cell h]
  obtain ⟨a,rfl⟩ := loc.root
  exact congrArg compVerts (SimpleGraph.ConnectedComponent.sound (spanAt_mem.mp hu).symm)

def AllIn (L : D.Schedules hx) (i : Fin L.m) (t : ℝ) (U A : Piece (n+1)) : Prop :=
  ∀ C ∈ L.contactsAt i U, C ∈ (L.localPlan (L.site i)).final ∧
    part L t C = part L t A

def Own (L : D.Schedules hx) (i : Fin L.m) (t : ℝ) (U A : Piece (n+1)) : Prop :=
  ∀ C ∈ L.finalContactsAt i U, part L t C = part L t A

theorem AllIn.own (h : AllIn L i t U A) : Own L i t U A :=
  fun C hc => (h C ((L.final_sub _ _) hc)).2

theorem lock (w : Band D (L.site i).level t)
    (hu : U ∈ (L.step i).ends) (hv : V ∈ (L.step i).ends) (ne : V ≠ U)
    (vis : MustVisit L i U V A)
    (hA : A ∈ (L.localPlan (L.site i)).final) (hB : B ∈ L.finalContactsAt i V)
    (eq : part L t A = part L t B) : AllIn L i t U A := by
  let K := part L t A
  let F := shores D (L.site i).level K
  have z : Located L (L.site i).level t K := ⟨i,A,rfl,hA,rfl⟩
  have inA : A ∈ F := part_member w (i:=i) rfl hA rfl
  have inB : B ∈ F := part_member w (i:=i) rfl (mem_filter.mp hB).2 eq.symm
  have sub : F ⊆ (L.localPlan (L.site i)).final := final w (i:=i) rfl hA rfl
  have rest : F ⊆ (L.step i).rest := sub.trans ((L.localPlan _).after _ (L.in_plan i))
  intro C hc
  suffices hin : C ∈ F from ⟨sub hin,shore_eq w z hin⟩
  by_contra off
  let G := ((L.step i).live.erase U).erase C
  have incl : F ⊆ G := by
    intro Y hY
    exact mem_erase.mpr ⟨fun e => off (e ▸ hY),mem_erase.mpr
      ⟨(end_separate hu (rest hY)).1.symm,(L.step i).rest_sub (rest hY)⟩⟩
  have hvc : V ≠ C := (end_separate hv ((L.avail i).C_sub (mem_filter.mp hc).1)).1
  have v : V ∈ G := mem_erase.mpr ⟨hvc,mem_erase.mpr
    ⟨ne,Bands.Region.Step.ends_sub (L.avail i) hv⟩⟩
  have edge : (remaining (L.site i).graph G).Adj V B :=
    ⟨(mem_filter.mp (mem_filter.mp hB).1).2,v,incl inB⟩
  exact vis C hc (edge.reachable.trans (shore_path w (K:=K) incl (z.connected B inB A inA)))

variable (X : L.Anchor i (L.U i) (anchorMass L i))
  (Y : L.Anchor i (L.V i) (anchorMass L i))
  (hi : farClass L i) (full : (L.localPlan (L.site i)).Full)

include hi full in
theorem lock_U (w : Band D (L.site i).level t)
    (hB : B ∈ L.finalContactsAt i (L.V i)) (eq : part L t X.A = part L t B) :
    AllIn L i t (L.U i) X.A :=
  lock w (mem_insert_self ..) (mem_insert_of_mem (mem_singleton_self _))
    (L.avail i).adj.ne.symm (left hi full X) (mem_filter.mp X.final).2 hB eq

include hi full in
theorem lock_V (w : Band D (L.site i).level t)
    (hA : A ∈ L.finalContactsAt i (L.U i)) (eq : part L t Y.A = part L t A) :
    AllIn L i t (L.V i) Y.A :=
  lock w (mem_insert_of_mem (mem_singleton_self _)) (mem_insert_self ..)
    (L.avail i).adj.ne (right hi full Y) (mem_filter.mp Y.final).2 hA eq

include hi full in
theorem coincidence (w : Band D (L.site i).level t)
    (eq : part L t X.A = part L t Y.A) :
    AllIn L i t (L.U i) X.A ∧ AllIn L i t (L.V i) Y.A :=
  ⟨lock_U X hi full w Y.final eq,lock_V Y hi full w X.final eq.symm⟩

theorem contact (hp : L.Principal i) (hu : U ∈ (L.step i).ends)
    (hA : A ∈ (L.localPlan (L.site i)).final) (h : 0 < (L.site i).link U A) :
    A ∈ L.finalContactsAt i U := by
  have ha : (L.site i).graph.Adj U A := by
    by_contra hn
    exact h.ne' ((L.site i).link_zero hn)
  have rest := (L.localPlan _).after _ (L.in_plan i) hA
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨(L.avail i).single hp rest hu ha.symm,ha⟩,hA⟩

theorem loaded (hp : L.Principal i) (hA : A ∈ (L.localPlan (L.site i)).final)
    (h : 0 < (L.site i).load (L.step i) A) :
    A ∈ L.finalContactsAt i (L.U i) ∪ L.finalContactsAt i (L.V i) := by
  by_cases hu : 0 < (L.site i).link (L.step i).U A
  · exact mem_union_left _ (contact hp (mem_insert_self ..) hA hu)
  exact mem_union_right _ (contact hp (mem_insert_of_mem (mem_singleton_self _)) hA
    (by
      change 0 < (L.site i).link (L.step i).V A
      unfold Bands.Region.load at h
      linarith only [h,hu]))

include hi full in
theorem anchors_separate (h : Early.Split L i) :
    part L (Early.base L i) X.A ≠ part L (Early.base L i) Y.A := by
  intro eq
  obtain ⟨a,b⟩ := coincidence X Y hi full (Early.base_band L i) eq
  have all (A) (hA : A ∈ Early.neighbors L i) (h : 0 < (L.site i).load (L.step i) A) :
      part L (Early.base L i) A = part L (Early.base L i) X.A := by
    have hp := (direct_off L hi.1.2.1).1
    rcases mem_union.mp (loaded hp (mem_filter.mp hA).1 h) with hu|hv
    · exact a.own _ hu
    exact (b.own _ hv).trans eq.symm
  obtain ⟨A,hA,ha,B,hB,hb,ne⟩ := h
  exact ne ((all A hA ha).trans (all B hB hb).symm)

def Third (L : D.Schedules hx) (i : Fin L.m) (t : ℝ) (A B : Piece (n+1)) : Prop :=
  ∃ C ∈ L.finalContactsAt i (L.U i) ∪ L.finalContactsAt i (L.V i),
    part L t C ≠ part L t A ∧ part L t C ≠ part L t B

include hi full in
theorem two_pieces (w : Band D (L.site i).level t) (ht : ¬Third L i t X.A Y.A) :
    Own L i t (L.U i) X.A ∨ Own L i t (L.V i) Y.A := by
  by_cases h : ∃ B ∈ L.finalContactsAt i (L.V i), part L t X.A = part L t B
  · obtain ⟨B,hB,eq⟩ := h
    exact .inl (lock_U X hi full w hB eq).own
  right
  intro B hB
  by_contra ne
  exact ht ⟨B,mem_union_right _ hB,fun e => h ⟨B,hB,e.symm⟩,ne⟩

end Discount.Cutoff.Bypass
end Reservations.Assembly
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.anchors_separate
#print axioms Reservations.Assembly.Discount.Cutoff.Bypass.two_pieces
