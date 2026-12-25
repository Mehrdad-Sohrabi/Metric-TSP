import Reservations.PathEditJump
import Reservations.PathProtectedWeight

/-!
# Section 6.3, retaining the other positive witnesses after one edit

The predecessor and the edited vertex are both forbidden in a menu.
Only the second of these exclusions is new. We deduct the actual
mass of the excluded adjacency, clipping at zero before selection.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Step Residual Route SimpleGraph Paths.Graphic Paths.Search Exposure
set_option maxHeartbeats 3900000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  (q : Schedule R R.children) {J : Finset (Piece n)} {H : Labels q.final.card}
  {U V W p t : Piece n} {l : Label q.final.card → Label n} {G : Edges n}

theorem weighted_choice (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic)
    (tree : q.OnTree H J l) (w : Piece n → ℝ)
    (pos : ∀ U ∈ J, 0 < w U → 0 < q.prize H J U) :
    ∃ ok, ∃ a : q.BlockChoice H J ok,
      (∀ U ∈ a.selected, 0 < w U) ∧ (∑ U ∈ J, w U) ≤ 3*∑ U ∈ a.selected, w U := by
  let W := J.filter fun U => 0 < w U
  have ex : ∀ U ∈ W, ∃ p t, U ∈ q.ordinary ∧
      Interior R.graph (q.indexed H) J U p t ∧ Testable R.graph (q.indexed H) J U p t ∧
      q.prize H J U = q.testCredit U p := by
    intro U hu
    have hp := pos U (mem_filter.mp hu).1 (mem_filter.mp hu).2
    obtain ⟨V,hv,hc⟩ := q.positive_prize hx (mem_filter.mp hj).1 hp
    obtain ⟨_,ho,X,ha,ht⟩ := q.options_mem.mp hv
    exact ⟨V,X,ho,ha,ht,hc⟩
  choose! p t hp using ex
  let sys : Candidates R.graph (q.indexed H) J W p t :=
    ⟨fun _ hu => (hp _ hu).2.1,fun _ hu => (hp _ hu).2.2.1⟩
  obtain ⟨D,hd,hg,hb,_⟩ := q.local_third hj tree.forest sys w
  have h₀ (U) (hu : U ∈ D) := (mem_filter.mp (hd hu)).2
  have h₁ (U : Piece n) (hu : U ∈ D) : 0 < q.prize H J U :=
    pos U (sys.sub (hd hu)) (h₀ _ hu)
  have he (U : Piece n) (hu : U ∈ D) := (hp _ (hd hu)).2.2.2
  refine ⟨fun U => U ∈ D,⟨D,p,t,sys.restrict hd,hg,fun _ hu => ⟨(hp _ (hd hu)).1,hu⟩,
    fun U hu => he U hu ▸ h₁ U hu,he,?_⟩,h₀,?_⟩
  · convert_to (∑ U ∈ J.filter (fun U => U ∈ D), q.prize H J U) ≤ _ using 1
    · rw [sum_filter]; apply sum_congr rfl; intro X _; by_cases h : X ∈ D <;> simp [h]
    rw [filter_mem_eq_inter,inter_eq_right.mpr (hd.trans sys.sub),
      ← sum_congr rfl he]
    have hn : 0 ≤ ∑ U ∈ D, q.prize H J U := sum_nonneg fun _ _ => q.prize_nn _ _ _
    linarith only [hn]
  refine le_trans ?_ hb
  unfold W; rw [sum_filter]
  exact sum_le_sum fun U _ => by split;exact le_rfl;exact le_of_not_gt ‹_›

def trim (H : Labels q.final.card) (J : Finset (Piece n)) (G : Edges n) (U V : Piece n) :=
  max 0 (q.eligibleAt H J G V - q.bond q.F U V)

theorem trim_ne (hu : U ∈ q.final) (hv : V ∈ q.final)
    (he : R.graph.Adj U V) : q.bond q.F U V = pairSum x U V := by
  obtain ⟨i,rfl⟩ := q.U_onto hu
  obtain ⟨j,rfl⟩ := q.U_onto hv
  exact ite_eq_left (q.adj_of_mem Subset.rfl (q.mem_F.mpr he))

theorem trim_fee (hx : x ∈ subtourLP n) (hu : U ∈ q.final) (hv : V ∈ q.final)
    (hp : p ∈ q.neighbors V) :
    (∑ e ∈ cutEdges V \ offers V (((q.neighbors V).erase p).erase U), x e) ≤
      1-q.testCredit V p + q.bond q.F U V := by
  by_cases hm : U ∈ (q.neighbors V).erase p
  · obtain ⟨hne,hu'⟩ := mem_erase.mp hm
    have he : q.neighbors V \ ((q.neighbors V).erase p).erase U = {U,p} := by
      ext X
      rw [mem_sdiff,mem_erase,mem_erase,mem_insert,mem_singleton]
      by_cases h : X = U
      · simp [h,hu']
      by_cases h' : X = p
      · simp [h',hp]
      tauto
    rw [q.offers_value hv ((erase_subset _ _).trans (erase_subset _ _)),he,sum_pair hne,
      q.trim_ne hu hv (q.neighbors_mem hu').2.symm,testCredit,pairSum_comm x V U]
    exact le_of_eq (by ring)
  rw [erase_eq_of_notMem hm,q.test_fee hv hp]
  exact le_add_of_nonneg_right (q.bond_nn hx ..)

namespace EditJump
variable {q} (z : q.EditJump H J U)

def gain (G : Edges n) (p t V : Piece n) :=
  if V ∈ z.mask p t then 0 else q.trim H J G U V

theorem gain_info (hx : x ∈ subtourLP n) (h : 0 < z.gain G p t V) :
    V ∉ z.mask p t ∧ Even (crossings V G) ∧ 0 < q.prize H J V ∧
      z.gain G p t V = q.prize H J V - q.bond q.F U V := by
  have hm : V ∉ z.mask p t := fun he => by rw [gain,ite_eq_left he] at h; exact lt_irrefl _ h
  rw [gain,ite_eq_right hm,trim,eligibleAt] at h
  have hb := q.bond_nn hx q.F U V
  have he : Even (crossings V G) := by_contra fun hn => by
    rw [ite_eq_right hn,max_eq_left (sub_nonpos.mpr hb)] at h
    exact lt_irrefl _ h
  rw [ite_eq_left he] at h
  have hp := (lt_max_iff.mp h).resolve_left (lt_irrefl _)
  refine ⟨hm,he,by linarith only [hp,hb],?_⟩
  rw [gain,ite_eq_right hm,trim,eligibleAt,ite_eq_left he,max_eq_right hp.le]

end EditJump
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.weighted_choice
