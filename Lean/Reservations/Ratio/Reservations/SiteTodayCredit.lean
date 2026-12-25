import Reservations.SiteTodayGeometry
/-!
# The reached-piece deficit is covered by the low-prefix margin (§11)

The prefix is allowed to pay for all contacted components at the
cutoff. Labels internal to a single child and above threshold can
only increase the available credit. Equal-cost ties are counted high.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes.PieceBudget
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {j : ℤ} {K U V : Piece n} {t : ℝ} {T : Labels n}

def highOnly (c x : Vec n) (t : ℝ) (e : Label n) : ℝ :=
  if e ∈ edgeFinset n ∧ t ≤ c e then x e else 0

theorem high_sum (c x : Vec n) (t : ℝ) (dis : Disjoint U V) :
    high c x t U V = pairSum (highOnly c x t) U V := by
  have eq : betweenEdges U V \ low c t =
      (betweenEdges U V).filter (fun e => e ∉ low c t) := by
    ext e
    rw [mem_sdiff,mem_filter]
  rw [←sum_betweenEdges _ dis,high,eq,sum_filter]
  refine sum_congr rfl fun e he => ?_
  have he' : e ∈ edgeFinset n := by
    obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp
      (fun h => disjoint_left.mp dis hu (h.symm ▸ hv))⟩
  simp only [low,mem_filter,he',true_and,not_lt,highOnly]

theorem square (c x : Vec n) (t : ℝ) (K : Piece n) :
    pairSum (highOnly c x t) K K = 2 * ∑ e ∈ insideEdges K, highOnly c x t e := by
  rw [← sum_offDiag_eq_two_mul,pairSum]
  rw [sum_finset_product' K.offDiag K (fun a => K.erase a)
    (f := fun a b => highOnly c x t s(a,b))]
  · refine sum_congr rfl fun a ha => ?_
    rw [←add_sum_erase _ _ ha]
    simp [highOnly,edgeFinset]
  intro p
  rw [mem_offDiag,mem_erase]
  tauto

theorem separate_cost (c x : Vec n) (t : ℝ) (K : Piece n) :
    (∑ e ∈ insideEdges K, highOnly c x t e) + (∑ e ∈ insideLow c t K, x e) =
      ∑ e ∈ insideEdges K, x e := by
  rw [insideLow,sum_filter,←sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have he' := insideEdges_subset K he
  simp only [highOnly,he',true_and]
  rcases lt_or_ge (c e) t with h|h
  · simp [h,h.not_ge]
  simp [h,h.not_gt]

theorem setting_discount (hx : x ∈ subtourLP n) (d : Bands c x) (j : ℤ) (t : ℝ)
    (K : Piece n) (cl : PrefixClosed (d.F j) K) (out : K ≠ univ) :
    (setting hx d j t K cl out).D / 2 ≤ (K.card:ℝ) - 1 - ∑ e ∈ insideLow c t K, x e := by
  let y := highOnly c x t
  have nn : ∀ e, 0 ≤ y e := fun e => ite_nonneg (hx.1 _) le_rfl
  have h : (∑ U ∈ shores d j K, ∑ V ∈ (shores d j K).erase U, high c x t U V) ≤
      pairSum y K K := by
    suffices (∑ U ∈ shores d j K, ∑ V ∈ (shores d j K).erase U, high c x t U V) ≤
        pairSum y (cities (shores d j K)) (cities (shores d j K)) by rwa [unite cl] at this
    rw [pairSum_cities_left (x:=y) (shore_disjoint d j K)]
    refine sum_le_sum fun U hu => ?_
    rw [pairSum_cities_right (x:=y) (shore_disjoint d j K)]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (erase_subset U _)
      (fun _ _ _ => pairSum_nonneg nn _ _))
    exact le_of_eq (sum_congr rfl fun V hv =>
      high_sum _ _ _ (shore_disjoint d j K U hu V (mem_erase.mp hv).2 (mem_erase.mp hv).1.symm))
  unfold y at h
  rw [square] at h
  change ((cutSum x (cities (shores d j K))-2) +
    (∑ U ∈ shores d j K, ∑ V ∈ (shores d j K).erase U, high c x t U V)) / 2 ≤ _
  rw [unite cl]
  linarith only [h,separate_cost c x t K,sum_insideEdges_eq hx K]

end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.setting_discount
