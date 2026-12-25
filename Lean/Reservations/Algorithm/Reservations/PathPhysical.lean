import Reservations.PathTags

/-!
# Physical labels for the soft-edge bonus
Only one actual interval edge is needed per soft chord and successor.
The minimum over soft neighbors produces every required cheap repair.
-/
noncomputable section
namespace Reservations.Paths.Polygon.Problem
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Pricing
set_option maxHeartbeats 1600000

variable {P : Problem} {L : Layout P} {n : ℕ} {B : Line L n}
  {s : ℝ} {c x : Vec n} {i : P.Vertex}

/-- Label data on the original path and soft pairs, prior to any parity repair. -/
structure Physical (B : Line L n) (g : Tags L) (s : ℝ) (c x : Vec n) where
  positive : 0 < s
  tracking : P.Vertex → ℝ
  nonneg : ∀ i, 0 ≤ tracking i
  tracked : ∀ i, s*(1+g.tag (L.slot i.val)) ≤ c (B.reserve i.val) + tracking i
  excluded : ∀ i, forbidden B x i.val (L.targets i.val) ≤ 1-g.w i
  successor : ∀ i : P.Vertex, ∃ e ∈ betweenEdges (B.cell i.val) (B.cell (L.next i.val)), c e ≤ s*μ
  soft : ∀ d : P.Soft, ∃ e ∈ betweenEdges (B.cell d.val.1) (B.cell d.val.2),
    c e ≤ s*(1+g.price d)
  mass : ∀ d, g.mass d = pairSum x (B.cell d.val.1) (B.cell d.val.2)

namespace Tags
variable (g : Tags L)

theorem minimum_attained (h : 0 < g.gain i) :
    ∃ d : P.Soft, incident d i ∧ g.price d = minimum g.price i ∧
      1+g.tag (L.slot i.val)-g.gain i = 1+g.price d := by
  have hlt : 0 < g.tag (L.slot i.val) - minimum g.price i :=
    (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  have hm : minimum g.price i ∈ quotes g.price i := min'_mem _ _
  rcases mem_insert.mp hm with h'|h'
  · exact (not_lt_of_ge (g.tag_range (L.slot i.val)).2
      (h' ▸ sub_pos.mp hlt)).elim
  obtain ⟨d,hd,he⟩ := mem_image.mp h'
  refine ⟨d,(mem_filter.mp hd).2,he,?_⟩
  rw [gain,bonusRate,max_eq_right hlt.le,he]
  ring

theorem incident_iff {d : P.Soft} (hd : incident d i) :
    ∃ j ∈ L.targets i.val, d.val = ordered i.val j := by
  obtain ⟨_,_,hl,_,h₁,h₂⟩ := L.incident d
  have he : d.val = ordered d.val.1 d.val.2 := by
    simp [ordered,min_eq_left hl.le,max_eq_right hl.le]
  rcases hd with h|h
  · exact ⟨d.val.2,by rw [← h]; exact h₁,by rw [← h,← he]⟩
  · exact ⟨d.val.1,by rw [← h]; exact h₂,by rw [← h,ordered_comm,← he]⟩

end Tags

namespace Physical
variable {g : Tags L} (H : Physical B g s c x)

include H in
theorem cost {d : P.Soft} {a b : ℕ} (he : d.val = ordered a b) :
    ∃ e ∈ betweenEdges (B.cell a) (B.cell b), c e ≤ s*(1+g.price d) := by
  obtain ⟨e,he',hc⟩ := H.soft d
  rw [he,ordered] at he'
  rcases le_total a b with h|h
  · rw [min_eq_left h,max_eq_right h] at he'
    exact ⟨e,he',hc⟩
  · rw [min_eq_right h,max_eq_left h] at he'
    exact ⟨e,mem_filter.mpr ⟨mem_univ _,flip_link (mem_filter.mp he').2⟩,hc⟩

include H in
theorem pair_mass (d : P.Soft) :
    g.mass d = pairSum x (B.cell (L.owner d).val) (B.cell (L.other d)) := by
  rw [H.mass]
  have he := (L.owned d).1
  have hh : ordered d.val.1 d.val.2 = d.val := by
    have h := (L.incident d).2.2.1
    rw [ordered,min_eq_left h.le,max_eq_right h.le]
  rcases Layout.order_eq (hh.trans he) with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
  · rw [h₁,h₂]
  · rw [h₁,h₂,pairSum_comm]

def prices : Prices B g.geometry s c x where
  positive := H.positive
  tracking := H.tracking
  nonneg := H.nonneg
  tracked := H.tracked
  excluded := H.excluded
  successor := H.successor
  owner_eq := rfl
  pair_mass := H.pair_mass
  paid := by
    intro d
    rw [g.penalty]
    refine le_add_of_nonneg_right ?_
    split
    · exact g.E_nn _
    · exact le_rfl
  cheapest := by
    intro i hi
    obtain ⟨d,hd,he,hg⟩ := g.minimum_attained (i := i) hi
    obtain ⟨j,hj,ho⟩ := Tags.incident_iff (L := L) hd
    refine ⟨j,hj,?_,?_⟩
    · change ∃ e ∈ betweenEdges (B.cell i.val) (B.cell j),
        c e ≤ s*(1+g.tag (L.slot i.val)-g.gain i)
      rw [hg]
      exact H.cost ho
    intro d' h' hh
    change L.owner d' = i at h'
    have heq : d'.val = ordered i.val j := by rw [(L.owned d').1,h',hh]
    have ha : d' = d := Subtype.ext (heq.trans ho.symm)
    subst d'
    rw [g.penalty,h',ite_eq_left he]
    exact le_rfl

end Physical
end Reservations.Paths.Polygon.Problem
