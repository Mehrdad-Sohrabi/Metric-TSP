import CloudFlexWalkGuard
import Reservations.SiteOtherComponent
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Deciding whether a deletion creates at most one extra component

Two remaining neighbours of the removed pair, both outside the
principal component, must lie in the same residual component. For
the converse the previous-component map is injective after erasing
the principal component. This lets us use only a pairwise path test.
-/
namespace Reservations.Paper.Flex.Measure
open Finset TSPGap Laminar RecursiveTSP RecursiveTSP.Price Exposure Column Grid Bands
open SmallCut MetricTSP Bands.Residual Bands.Region.Step
set_option maxHeartbeats 2200000
set_option maxRecDepth 8600

def isolatedFrom (v : Rate) (p : Location) (K : Cells) (A : Cell) :=
  let S := access v p.2.1 A
  sees K fun B => !(listedIn v.1.1 S B)

def narrow (v : Rate) (p : Location) :=
  let K := p.2.1.filter (outside v p)
  !(sees K (isolatedFrom v p K))

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
    {cs xs : List ℚ} {s : ℚ} {p : Location} {t : Region.Step n}

def beyond (R : d.Region) (t : Region.Step n) (B : Piece n) :=
  B ∈ t.rest ∧ B ∉ t.C ∧ ∃ Y ∈ t.ends, R.graph.Adj B Y

theorem narrow_condition (h : t.Available R) :
    ¬ 2 ≤ t.increase R ↔ ∀ A, beyond R t A → ∀ B, beyond R t B →
      (remaining R.graph t.rest).Reachable A B := by
  constructor
  · rintro hn A ⟨ha,na,Y,hy,ey⟩ B ⟨hb,nb,Z,hz,ez⟩
    have pos : t.increase R ≠ 0 := fun he => na (h.single he ha hy ey)
    have eq := h.outside_coincide (by omega) ha na hy ey.symm hb nb hz ez.symm
    have hm := cluster_self R.graph hb
    rw [← eq] at hm
    exact (mem_cluster.mp hm).2
  intro cover
  let S := clusters R.graph t.rest
  have lift {A B : Piece n} (ha : A ∈ t.rest) (hb : B ∈ t.rest)
      (na : cluster R.graph t.rest A ≠ t.C) (nb : cluster R.graph t.rest B ≠ t.C)
      (reach : (remaining R.graph t.live).Reachable A B) :
      cluster R.graph t.rest A = cluster R.graph t.rest B := by
    let P := cluster R.graph t.rest A
    let Out := ∃ X, beyond R t X ∧ P = cluster R.graph t.rest X
    have leaves {U V : Piece n} (hu : U ∈ t.rest) (hv : V ∈ t.ends)
        (edge : R.graph.Adj U V) (eq : P = cluster R.graph t.rest U) : Out := by
      refine ⟨U,⟨hu,?_,V,hv,edge⟩,eq⟩
      intro bad
      exact na (eq.trans (cluster_at h.principal bad).symm)
    let Q := fun Y => (Y ∈ t.rest ∧ P = cluster R.graph t.rest Y) ∨
      (Out ∧ (Y ∈ t.ends ∨ (Y ∈ t.rest ∧ Y ∈ t.C)))
    have found : Q B := by
      refine propagate_reachable reach Q (.inl ⟨ha,rfl⟩) ?_
      intro U V hu edge
      by_cases hv : V ∈ t.ends
      · refine .inr ⟨?_,.inl hv⟩
        rcases hu with ⟨hu,eq⟩|⟨out,_⟩
        · exact leaves hu hv edge.1 eq
        exact out
      have vr : V ∈ t.rest := rest_iff.mpr ⟨edge.2.2,hv⟩
      have step (ur : U ∈ t.rest) :
          cluster R.graph t.rest U = cluster R.graph t.rest V := by
        have uv : (remaining R.graph t.rest).Adj U V := ⟨edge.1,ur,vr⟩
        exact cluster_eq (mem_cluster.mpr ⟨vr,uv.reachable⟩)
      rcases hu with ⟨hu,eq⟩|⟨out,hu|⟨ur,uc⟩⟩
      · exact .inl ⟨vr,eq.trans (step hu)⟩
      · by_cases vc : V ∈ t.C
        · exact .inr ⟨out,.inr ⟨vr,vc⟩⟩
        obtain ⟨X,hx,eq⟩ := out
        have hr := cover X hx V ⟨vr,vc,U,hu,edge.1.symm⟩
        exact .inl ⟨vr,eq.trans (cluster_eq (mem_cluster.mpr ⟨vr,hr⟩))⟩
      refine .inr ⟨out,.inr ⟨vr,?_⟩⟩
      rw [cluster_at h.principal uc,step ur]
      exact cluster_self _ vr
    rcases found with ⟨_,eq⟩|⟨_,he|⟨_,hc⟩⟩
    · exact eq
    · exact (disjoint_left.mp t.disjoint_ends he hb).elim
    exact (nb (cluster_at h.principal hc).symm).elim
  have inj : Set.InjOn (previous R t) (S.erase t.C) := by
    intro P hp Q hq eq
    obtain ⟨np,hp⟩ := mem_erase.mp hp
    obtain ⟨nq,hq⟩ := mem_erase.mp hq
    obtain ⟨A,ha,rfl⟩ := mem_image.mp hp
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hq
    rw [previous_eq ha,previous_eq hb] at eq
    have hB := cluster_self R.graph (t.rest_sub hb)
    rw [← eq] at hB
    exact lift ha hb np nq (mem_cluster.mp hB).2
  have bound := card_le_card (image_mono (previous R t) (erase_subset t.C S))
  rw [card_image_iff.mpr inj] at bound
  have hc : t.C ∈ S := by
    obtain ⟨A,ha,eq⟩ := h.comp
    exact mem_image.mpr ⟨A,ha,eq.symm⟩
  rw [card_erase_of_mem hc] at bound
  unfold S at bound
  rw [h.previous_image,h.count] at bound
  omega

local notation "v" => ((n,cs,xs),s)

theorem Context.narrow_iff (h : Context R cs xs s) (ht : t.Available R) (hp : AtStep t p) :
    narrow v p = true ↔ ¬ 2 ≤ t.increase R := by
  let K := p.2.1.filter (outside v p)
  have inside (Y : Cell) : listedIn n p.2.2 Y = true ↔ members n Y ∈ t.C := by
    rw [listedIn_iff,← hp.component,List.mem_toFinset,List.mem_map]
  have equiv (B : Piece n) : B ∈ reads n K ↔ beyond R t B := by
    simp only [K,reads_iff,List.mem_filter,outside,Bool.and_eq_true,Bool.not_eq_true',
      ← Bool.not_eq_true,inside,Bool.or_eq_true,h.adjacent_iff,hp.first,hp.second]
    rw [beyond]
    constructor
    · rintro ⟨Y,⟨hy,hn,e⟩,rfl⟩
      refine ⟨hp.rest ▸ (show members n Y ∈ (p.2.1.map (members n)).toFinset from
        reads_iff.mpr ⟨Y,hy,rfl⟩),hn,?_⟩
      rcases e with e|e
      · exact ⟨_,mem_insert_self ..,e⟩
      exact ⟨_,mem_insert_of_mem (mem_singleton_self _),e⟩
    rintro ⟨hr,hn,Z,hz,e⟩
    rw [← hp.rest,List.mem_toFinset,List.mem_map] at hr
    obtain ⟨Y,hy,rfl⟩ := hr
    refine ⟨Y,⟨hy,hn,?_⟩,rfl⟩
    rcases mem_insert.mp hz with rfl|hz
    · exact .inl e
    rw [mem_singleton.mp hz] at e
    exact .inr e
  have reach {A : Cell} (ha : A ∈ K) (B : Cell) :
      listedIn n (access v p.2.1 A) B = true ↔
      (remaining R.graph t.rest).Reachable (members n A) (members n B) := by
    have hm : members n A ∈ reads n p.2.1 := reads_iff.mpr ⟨_,(List.mem_filter.mp ha).1,rfl⟩
    have eq : reads n p.2.1 = t.rest := hp.rest
    rw [listedIn_iff,← reads_iff,h.access_iff hm,eq]
  change (!(sees K (isolatedFrom v p K))) = true ↔ _
  rw [all_pass,narrow_condition ht]
  simp only [isolatedFrom,sees_iff,Bool.not_eq_true',← Bool.not_eq_true]
  constructor
  · intro ok A ha B hb
    obtain ⟨U,hu,rfl⟩ := reads_iff.mp ((equiv _).mpr ha)
    obtain ⟨V,hv,rfl⟩ := reads_iff.mp ((equiv _).mpr hb)
    exact (reach hu _).mp (Classical.byContradiction fun hn => ok U hu ⟨V,hv,hn⟩)
  rintro ok U hu ⟨V,hv,hn⟩
  exact hn ((reach hu V).mpr (ok _ ((equiv _).mp (reads_iff.mpr ⟨U,hu,rfl⟩))
    _ ((equiv _).mp (reads_iff.mpr ⟨V,hv,rfl⟩))))
end
end Reservations.Paper.Flex.Measure
#print axioms Reservations.Paper.Flex.Measure.Context.narrow_iff

