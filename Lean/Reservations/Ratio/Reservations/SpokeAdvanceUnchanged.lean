import Reservations.SpokeAdvanceIntegrate
import Reservations.SiteTodayGeometry
import Reservations.JointPayment

/-! The unchanged components from the grid and the contacted pieces
are disjoint, even if their thresholds differ within one band. Thus their
two savings add in the same ordinary low-prefix comparison. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 2000000
set_option maxRecDepth 9200
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
namespace Persistence
variable {U V K : Piece n} {A B : Finset (Piece n)} {O Q : Piece n → Labels n}
  {hc : IsMetric c}

theorem separated (w : Band d j t) (v : Band d j s)
    (hu : U ∈ unchanged d hc t) (z : Located L j s K) : Disjoint U K := by
  obtain ⟨i,V,hi,hv,he⟩ := z
  obtain ⟨hm,hb,ha⟩ := mem_filter.mp hu
  obtain ⟨lo,up⟩ := L.active_price (w.active hi)
  rw [d.succ,Bands.factor] at up
  have cell : d.Cell (L.site i).level U :=
    (Grid.shifted_cell hc d (Grid.member_info hm).2).mpr
      ⟨hm,lt_of_mul_lt_mul_left (hb.trans_le up) (by linarith [mu_gt]),lo.le.trans ha⟩
  refine disjoint_left.mpr fun a au ak => ?_
  have child := (L.localPlan _).final_sub (final v hi hv he (mem_image_of_mem (vertex d j) ak))
  have off : Disjoint U (vertex d j a) := by
    apply cell.separate ((L.site i).mem_children.mp child).1
    intro eq
    rw [eq,(Grid.child_info hc (L.site i) child).2] at ha
    exact lo.not_ge ha
  exact disjoint_left.mp off au (spanAt_mem.mpr (SimpleGraph.Reachable.refl _))

theorem reached_all (hT : Bands.Greedy L.priorityKey T) (ht : 0 < t)
    (hu : U ∈ (L.clear t).image compVerts) : U ∈ L.reached T t univ := by
  obtain ⟨D,hD,rfl⟩ := mem_image.mp hu
  exact mem_image.mpr ⟨(compVerts_nonempty D).choose,mem_univ _,L.lift_eq hT ht hD⟩

theorem clear_prefix (hT : Bands.Greedy L.priorityKey T) (ht : 0 < t)
    (sub : A ⊆ (L.clear t).image compVerts) :
    L.PrefixPieces T t A (L.reachedTree T t) := by
  refine ⟨?_,?_,?_,fun _ _ => inter_subset_right,
    fun _ _ => (filter_subset _ _).trans inter_subset_left⟩
  · intro U hu V hv ne
    obtain ⟨C,_,rfl⟩ := mem_image.mp (sub hu)
    obtain ⟨D,_,rfl⟩ := mem_image.mp (sub hv)
    exact disjoint_left.mpr fun a h k => ne
      (congrArg compVerts ((mem_compVerts.mp h).symm.trans (mem_compVerts.mp k)))
  · intro U hu
    obtain ⟨a,_,eq⟩ := mem_image.mp (reached_all hT ht (sub hu))
    rw [← eq]
    exact spanAt_closed _ _
  intro i hi U hu
  obtain ⟨D,hD,rfl⟩ := mem_image.mp (sub hu)
  exact disjoint_union_left.mpr
    ⟨(L.clear_side hD hi (mem_insert_self _ _)).symm,
     (L.clear_side hD hi (mem_insert_of_mem (mem_singleton_self _))).symm⟩

def regular (d : Bands c x) (hc : IsMetric c) (t : ℝ) :=
  (∑ U ∈ unchanged d hc t, Grid.excess x U) / 2

theorem clear_rent (hT : Bands.Greedy L.priorityKey T) (ht : 0 < t)
    (sub : A ⊆ (L.clear t).image compVerts) (proper : ∀ U ∈ A, U ≠ univ) :
    (∑ U ∈ A, Grid.excess x U) / 2 ≤ prefixRent c x t A (L.reachedTree T t) := by
  rw [sum_div]
  refine sum_le_sum fun U hu => ?_
  have eq : (L.reachedTree T t U).filter (fun e => c e < t) = L.reachedTree T t U :=
    filter_true_of_mem fun _ he => (mem_filter.mp (mem_filter.mp
      (mem_inter.mp (mem_inter.mp he).1).2).1).2
  have cnt : ((L.reachedTree T t U).card : ℝ) + 1 = U.card := by
    exact_mod_cast reached_card hT (reached_all hT ht (sub hu))
  rw [eq,Grid.excess,ite_eq_right (proper U hu)]
  have le := mass_sub hx (show insideLow c t U ⊆ insideEdges U from filter_subset _ _)
  rw [sum_insideEdges_eq hx U] at le
  linarith only [le,cnt]

def Compatible (d : Bands c x) (hc : IsMetric c) (t : ℝ) (A : Finset (Piece n)) :=
  ∀ U ∈ unchanged d hc t, ∀ K ∈ A, Disjoint U K

def Covers (L : d.Schedules hx) (T : Labels n) (hc : IsMetric c) (f : ℝ → ℝ) :=
  ∀ t, 0 < t → ∃ A O, L.PrefixPieces T t A O ∧
    f t ≤ prefixRent c x t A O ∧ Compatible d hc t A

theorem add_pieces (first : L.PrefixPieces T t A O) (second : L.PrefixPieces T t B Q)
    (dis : ∀ U ∈ A, ∀ V ∈ B, Disjoint U V) (ne : ∀ U ∈ A, U.Nonempty) :
    ∃ Y, L.PrefixPieces T t (A ∪ B) Y ∧ prefixRent c x t (A ∪ B) Y =
      prefixRent c x t A O + prefixRent c x t B Q := by
  let Y := fun U => if U ∈ A then O U else Q U
  have sep : Disjoint A B := by
    refine disjoint_left.mpr fun U hu hv => ?_
    obtain ⟨a,h⟩ := ne U hu
    exact disjoint_left.mp (dis U hu U hv) h h
  have left (U) (h : U ∈ A) : Y U = O U := ite_eq_left h
  have right (U) (h : U ∈ B) : Y U = Q U := ite_eq_right fun k => disjoint_left.mp sep k h
  refine ⟨Y,⟨?_,?_,?_,?_,?_⟩,?_⟩
  · intro U hu V hv nd
    rcases mem_union.mp hu with h|h <;> rcases mem_union.mp hv with k|k
    · exact first.disj U h V k nd
    · exact dis U h V k
    · exact (dis V k U h).symm
    exact second.disj U h V k nd
  · exact fun U hu => (mem_union.mp hu).elim (first.closed U) (second.closed U)
  · exact fun i hi U hu => (mem_union.mp hu).elim (first.away i hi U) (second.away i hi U)
  · intro U hu
    rcases mem_union.mp hu with h|h
    · rw [left _ h]
      exact first.inside _ h
    rw [right _ h]
    exact second.inside _ h
  · intro U hu
    rcases mem_union.mp hu with h|h
    · rw [left _ h]
      exact first.before _ h
    rw [right _ h]
    exact second.before _ h
  unfold prefixRent
  rw [sum_union sep]
  exact congrArg₂ (· + ·) (sum_congr rfl fun U hu => by rw [left _ hu])
    (sum_congr rfl fun U hu => by rw [right _ hu])

theorem both {f : ℝ → ℝ} (hT : Bands.Greedy L.priorityKey T)
    (h : Covers L T hc f) (ht : 0 < t) :
    ∃ A O, L.PrefixPieces T t A O ∧ regular d hc t + f t ≤ prefixRent c x t A O := by
  obtain ⟨A,O,pr,bound,off⟩ := h t ht
  have sub : unchanged d hc t ⊆ (L.clear t).image compVerts := fun _ hu => L.persistent hc ht hu
  have paid : regular d hc t ≤ prefixRent c x t (unchanged d hc t) (L.reachedTree T t) :=
    clear_rent hT ht sub (fun _ hu => (Grid.member_info (mem_filter.mp hu).1).2)
  obtain ⟨Y,ok,eq⟩ := add_pieces (clear_prefix hT ht sub) pr off
    (fun U hu => (Grid.member_info (mem_filter.mp hu).1).1)
  exact ⟨_,Y,ok,eq.symm ▸ add_le_add paid bound⟩

end Persistence
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Persistence.both

