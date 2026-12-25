import Reservations.ProposalPlan
import Reservations.HeadAncestorProcess
import Reservations.GridList
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Simultaneous proposal pricing on the manuscript's original regions
The smallest eligible strict ancestor meeting the witness is computed
over the full list. If none exists its value is the full vertex set.
The rules use the same witness admissibility as the head construction.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap RecursiveTSP RecursiveTSP.Pricing Exchange Trees Bands Laminar
open Laminar.HeadTripod
open scoped Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5600
variable {n : ℕ} {c x : Vec n} {d : Bands c x}
  (S : Finset d.Region) (I : d.Region → Piece n)

def candidates (R : d.Region) :=
  insert (univ : Piece n) ((S.filter fun A => R.P ⊂ A.P ∧ (A.P ∩ I R).Nonempty).image
    Bands.Region.P)

theorem exists_top (R : d.Region) :
    ∃ A ∈ candidates S I R, ∀ B ∈ candidates S I R, A.card ≤ B.card :=
  (candidates S I R).exists_min_image Finset.card ⟨_,mem_insert_self ..⟩

def cap (R : d.Region) := (exists_top S I R).choose

theorem cap_mem (R : d.Region) : cap S I R ∈ candidates S I R :=
  (exists_top S I R).choose_spec.1

theorem below_cap (R : d.Region) {A : Piece n} (h : A ∈ candidates S I R) :
    R.P ⊆ A ∧ A ∈ d.nodes := by
  rcases mem_insert.mp h with h|h
  · subst A
    exact ⟨subset_univ _,mem_insert_self ..⟩
  obtain ⟨B,hB,rfl⟩ := mem_image.mp h
  exact ⟨(mem_filter.mp hB).2.1.1,node_region B⟩

theorem minimum_cap (R : d.Region) {B : Piece n} (hb : B ∈ candidates S I R) :
    cap S I R ⊆ B := by
  obtain ⟨ha,ha'⟩ := below_cap S I R (cap_mem S I R)
  obtain ⟨h,h'⟩ := below_cap S I R hb
  by_cases he : cap S I R = B
  · exact le_of_eq he
  have hle : (cap S I R).card ≤ B.card := (exists_top S I R).choose_spec.2 B hb
  rcases nodes_nested d _ ha' _ h' he with hd|hs|hs
  · obtain ⟨v,hv⟩ := R.upper.nonempty
    exact (disjoint_left.mp hd (ha hv) (h hv)).elim
  · exact hs.1
  exact (not_lt.mpr hle (card_lt_card hs)).elim

structure RegionList (S : Finset d.Region) (U V I : d.Region → Piece n) (r : Fin n) : Prop where
  free : ∀ R ∈ S, r ∉ R.P
  poles : ∀ R ∈ S, U R ∈ R.children ∧ V R ∈ R.children ∧ U R ≠ V R
  witness : ∀ R ∈ S, Admissible.Side x R.P r (I R)
  original : ∀ R ∈ S, ∀ A ∈ d.nodes, Disjoint A R.P → A ⊆ I R ∨ A ⊆ (R.P ∪ I R)ᶜ

variable {S I} {U V : d.Region → Piece n} {r : Fin n}

theorem of_admissible (hn : 0 < n) (K : Piece n → Prop)
    (free : ∀ R ∈ S, r ∉ R.P)
    (poles : ∀ R ∈ S, U R ∈ R.children ∧ V R ∈ R.children ∧ U R ≠ V R)
    (hw : ∀ R ∈ S, Witness.admissible (d:=d) hn r K R.P (I R)) :
    RegionList S U V I r := by
  refine ⟨free,poles,fun R hR => (hw R hR).1,?_⟩
  intro R hR A hA hdis
  refine (hw R hR).2.2 A ?_ hdis
  by_cases ht : A = univ
  · exact (mem_ofBands d hn).mpr (.inr (.inl ht))
  exact (mem_ofBands d hn).mpr (.inl (node_level hA ht))

theorem RegionList.plan (h : RegionList S U V I r) :
    Plan c x r S Bands.Region.P U V I (cap S I) Bands.Region.price := by
  have pole (R : d.Region) (hR : R ∈ S) (A : Piece n) (ha : A = U R ∨ A = V R) :
      A ∈ R.children := by
    rcases ha with rfl|rfl
    · exact (h.poles R hR).1
    exact (h.poles R hR).2.1
  have hw : Witnesses x r S Bands.Region.P I := by
    refine ⟨fun R _ => R.upper.nonempty,?_,h.witness,?_⟩
    · intro R _ Q _ hne
      rcases nodes_nested d _ (node_region R) _ (node_region Q)
        (fun he => hne (Bands.Region.P_injective he)) with hd|hs|hs
      · exact .inl hd
      · exact .inr (.inr hs)
      exact .inr (.inl hs)
    exact fun R hR Q _ hd => h.original R hR _ (node_region Q) hd.symm
  refine ⟨hw,h.free,fun R hR => (R.mem_children.mp (h.poles R hR).1).2,
    fun R hR => (R.mem_children.mp (h.poles R hR).2.1).2,
    fun R hR => R.children_disjoint (h.poles R hR).1 (h.poles R hR).2.1 (h.poles R hR).2.2,
    ?_,?_,fun R _ => (d.positive R.level).le, fun R hR A ha => R.floors (pole R hR A ha)⟩
  · exact fun R _ Q hQ hlt A ha => below_child Q (pole Q hQ A ha) (node_region R) hlt
  intro R hR Q hQ hlt meet hne A ha
  have hc := below_cap S I R (cap_mem S I R)
  have hsub : cap S I R ⊆ Q.P := minimum_cap S I R (mem_insert_of_mem
    (mem_image.mpr ⟨Q,mem_filter.mpr ⟨hQ,hlt,by
      obtain ⟨v,hv,hu⟩ := not_disjoint_iff.mp meet
      exact ⟨v,mem_inter.mpr ⟨hu,hv⟩⟩⟩,rfl⟩))
  have hstrict : cap S I R ⊂ Q.P := Finset.ssubset_iff_subset_ne.mpr ⟨hsub,Ne.symm hne⟩
  have hsmall := union_subset hc.1 (inter_subset_right (s₁:=I R))
  exact ⟨hsmall.trans hsub,(below_child Q (pole Q hQ A ha) hc.2 hstrict).imp
    (fun h => hsmall.trans h) (fun h => h.mono_left hsmall)⟩

section Physical
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x}
  {S : Finset d.Region} {U V I : d.Region → Piece (n+1)}
  (hx : x ∈ subtourLP (n+1)) (μ : TreeDist n (internal x))

def score (S : Finset d.Region) (U V I : d.Region → Piece (n+1)) (R : d.Region) :=
  expected hx μ R.P (I R) (cap S I R) (U R) (V R)

theorem RegionList.tour (h : RegionList S U V I (Fin.last n)) (hn : 2 ≤ n) (hc : IsMetric c) :
    TourAt c (3/2 * lpCost c x - (∑ R ∈ S, R.price * score hx μ S U V I R)/3) :=
  h.plan.tour hx μ hn hc

theorem RegionList.limit (h : RegionList S U V I (Fin.last n)) (hn : 2 ≤ n)
    (hc : IsMetric c) (unit : lpCost c x = 1) :
    (∑ R ∈ S, R.price * score hx μ S U V I R) ≤ 3*(3/2-tourOpt c) := by
  have hh := tourOpt_le hc (h.tour hx μ hn hc)
  rw [unit] at hh
  linarith only [hh]

end Physical
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.RegionList.limit
