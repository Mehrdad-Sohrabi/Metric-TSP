import Reservations.SiteTodayInterior
/-!
# The retained physical core and its exact spoke incidences (§11)

Keep stage-zero labels below the cutoff and use exactly the Kruskal
spokes at their two endpoints. Additional links can be chosen in the
quotient, excluding already assigned low internal and contact labels.
This exclusion is explicit and is accounted for in the graph price.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved
set_option maxHeartbeats 2500000
set_option maxRecDepth 9500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {j : ℤ} {h : ℝ}
  {F : ContactFamily L T} {Y : ℤ → Piece n → Labels n} {a : Label n}

theorem Valid.loopless (v : Valid F Y) (hT : Bands.Greedy L.priorityKey T)
    (ha : a ∈ F.edited Y) : ¬a.IsDiag := by
  have ok (mem : a ∈ T) : ¬a.IsDiag :=
    (mem_filter.mp (subset_edgeFinset_of_isSpanningTree hT.tree mem)).2
  rcases Multiset.mem_add.mp ha with old|add
  · exact ok (mem_sdiff.mp (mem_val.mp old)).1
  obtain ⟨j,hj,h⟩ := Multiset.mem_sum.mp add
  obtain ⟨K,hK,e⟩ := Multiset.mem_sum.mp h
  rcases mem_union.mp (mem_sdiff.mp (mem_val.mp e)).1 with ha|ha
  · exact ok (mem_inter.mp (mem_inter.mp ha).1).1
  exact (mem_insideEdges.mp (mem_filter.mp ((v j hj K hK).1 ha)).1).1

def localLow (F : ContactFamily L T) (a : Label n) : Prop :=
  ∃ j ∈ F.levels, d.band a = d.s j ∧ c a < ceiling d j (F.h j) ∧ L.stage a = 0

def protectedLabels (F : ContactFamily L T) (Y : ℤ → Piece n → Labels n) :=
  (F.edited Y).filter (localLow F)

variable [NeZero n] {e : Edge L}

theorem Board.cuts (B : Board L j) (he : e ∈ B.P.contacts) :
    B.label e ∈ cutEdges (B.P.B e.1) := by
  obtain ⟨u,v,_⟩ := B.point_spec he
  have dis := B.separate he (B.P.mem_contacts.mp he).1
  exact mem_cutEdges_pair.mpr (.inr ⟨v,disjoint_left.mp dis u⟩)

theorem Board.positive (B : Board L j) (he : e ∈ B.P.contacts) :
    0 < L.stage (B.label e) := by
  have hi := (B.P.mem_contacts.mp he).1
  have band : d.band (B.label e) = d.s (L.site e.1).level := by
    rw [B.level _ hi];exact d.band_eq.mpr (B.point_spec he).2.2.2
  have cross := B.cuts he
  have hit : B.label e ∈ L.touches e.1 := by
    rcases B.P.ends _ hi with ⟨_,eq⟩|⟨_,eq⟩
    · rw [eq] at cross;exact mem_union_right _ cross
    rw [eq] at cross;exact mem_union_left _ cross
  exact (Nat.zero_le _).trans_lt (L.stage_hit (i:=e.1) (mem_filter.mpr ⟨mem_univ _,band,hit⟩))

variable (J : Finset ℤ) (A : ∀ j, Board L j)
  (hh : h ∈ Set.Ioc 0 0.07204) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
  (Y : ℤ → Piece n → Labels n) (X : Edges n)
local notation "ℱ" => family J A hh hc hT

def potential (J : Finset ℤ) (A : ∀ j, Board L j) (h : ℝ) (a : Label n) : Prop :=
  ∃ j ∈ J, ∃ e ∈ (A j).P.contacts, (A j).premium e < h ∧ (A j).label e = a

def extra := X.filter fun a => ¬a.IsDiag ∧ ¬localLow (ℱ) a ∧ ¬potential J A h a

def initial := protectedLabels (ℱ) Y + extra J A hh hc hT X + forestEdges J A hh

local notation "ℳ" => initial J A hh hc hT Y X

theorem protected_kept : Keep (ℱ) Y (ℳ) := by
  intro j hj a ha band up stage
  exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
    (Multiset.mem_filter.mpr ⟨ha,j,hj,band,up,stage⟩))))

theorem initial_simple (v : Valid (ℱ) Y) : ∀ a ∈ (ℳ), ¬a.IsDiag := by
  intro a ha
  rcases Multiset.mem_add.mp ha with old|picked
  · rcases Multiset.mem_add.mp old with low|keep
    · exact v.loopless hT (Multiset.mem_filter.mp low).1
    exact (Multiset.mem_filter.mp keep).2.1
  obtain ⟨j,_,h⟩ := Multiset.mem_sum.mp picked
  obtain ⟨e,he,rfl⟩ := mem_copies.mp h
  have mem := (mem_filter.mp (((A j).data hh).kruskal.sub he)).1
  exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ ((A j).cuts mem))).2

theorem forest_member (hj : j ∈ J) (he : e ∈ (A j).P.contacts) :
    (A j).label e ∈ forestEdges J A hh ↔ e ∈ ((A j).data hh).forest := by
  constructor
  · intro mem
    obtain ⟨k,_,h⟩ := Multiset.mem_sum.mp mem
    obtain ⟨f,hf,eq⟩ := mem_copies.mp h
    have inK := (mem_filter.mp (((A k).data hh).kruskal.sub hf)).1
    have same : k.val = j := by
      apply d.strict_price.injective
      rw [←d.band_eq.mpr ((A k).point_spec inK).2.2.2,
        ←d.band_eq.mpr ((A j).point_spec he).2.2.2,eq]
    obtain ⟨k,hk⟩ := k
    change k = j at same
    subst k
    have id := (A j).identified inK he eq
    subst f
    exact hf
  exact fun mem => Multiset.mem_sum.mpr
    ⟨⟨j,hj⟩,mem_univ _,mem_copies.mpr ⟨e,mem,rfl⟩⟩

theorem initial_spokes (hj : j ∈ J) (he : e ∈ (A j).P.contacts)
    (cheap : (A j).premium e < h) :
    (A j).label e ∈ (ℳ) ↔ e ∈ ((A j).data hh).forest := by
  rw [←forest_member J A hh hj he,initial,Multiset.mem_add]
  apply or_iff_right_of_imp
  intro alt
  rcases Multiset.mem_add.mp alt with he'|he'
  · obtain ⟨_,_,_,_,_,z⟩ := Multiset.mem_filter.mp he'
    exact ((A j).positive he).ne' z |>.elim
  exact ((Multiset.mem_filter.mp he').2.2.2 ⟨j,hj,e,he,cheap,rfl⟩).elim

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.initial_simple
#print axioms Reservations.Assembly.Discount.Cutoff.initial_spokes
