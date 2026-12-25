import Reservations.SoftTodayMass

/-!
# Paying the three-terminal remainder and closing the connected case

After shifting the skipped edges the two protected incidences at each
mark provide all of the remaining cost. With four failed links, equality
in the degree bound makes the third neighbor ordinary, so its surcharge
vanishes. With three failures the universal bound suffices.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule.PriceRun
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Paths.Global BlockTrees Exposure
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {B : q.BlockTrees} {S : q.PriceSeed} (P : PriceRun S B)
  (A : RegionalDirections B P.tree) (G : Edges n)

theorem three_credit (hx : x ∈ subtourLP n) (hq : q.Full)
    (h : P.PriceRemainder J) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1)
    {F : Labels q.final.card} {E : q.HeavyDirections J F (q.portion P.tree J)}
    (s : (A.blocks J h.shape.focused.rel.1).dirs.Shift E) :
    0.209*(P.failures J:ℝ)-0.430 ≤ q.hardLoss J - E.used := by
  have hj := h.shape.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hf := P.order.priority hx hq J hb
  have eq := P.connected_portion A hj hi hk
  have tree := q.portion_forest A.tree hb
  obtain ⟨ht,hm,hr⟩ := PriceRemainder.connected_last P A hx hq h hi hk
  by_cases he : P.failures J = 4
  · have hlarge : (q.largeEnds J).card ≤ (q.marked J).card := by omega
    have hcy : 2*q.cycles J = (q.marked J).card + 2 := by omega
    have t : Forest (B.heavy J) (q.blockEdges J) := eq ▸ tree
    have hzero (p) (hp : p ∈ q.marked J) (y) (hy : y ∈ usable R.graph J p) :
        surcharge x y ≤ 0 := by
      have ho := high_rank_exact hj hf.1 t hlarge hcy hp hy
      exact (surcharge_small (mem_filter.mp (mem_filter.mp ho).1).2.2.2.2.1).le
    refine le_trans ?_ (s.free_incidence hx hq hj hf tree eq ht hm hzero)
    norm_num [he,Column.f,Column.y]
  have hsmall : (P.failures J:ℝ) ≤ 3 := by exact_mod_cast (by omega : P.failures J ≤ 3)
  have any (p) (_ : p ∈ q.marked J) (y) (_ : y ∈ usable R.graph J p) :
      surcharge x y ≤ (Column.fH:ℝ)-Column.f := surcharge_le _
  refine le_trans ?_ (s.free_incidence hx hq hj hf tree eq ht hm any)
  norm_num [Column.fH,Column.f,Column.y]
  linarith only [hsmall]

theorem three_net (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hsat : A.Saturated) (h : P.PriceRemainder J) (hi : (q.isolates J).card = 0)
    (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    P.blockNet A G J ≤ 0 := by
  have hj := h.shape.focused.rel
  have hb := (mem_filter.mp hj.1).1
  have hf := P.order.priority hx hq J hb
  have t := q.portion_forest A.tree hb
  have keep := B.fixed_on A.extendsFixed hb
  let b := A.blocks J hj.1
  obtain ⟨F,E,s⟩ := b.dirs.shift_exists hj hf t keep (hsat J hj.1)
  have locked : B.locked J ⊆ F :=
    inter_subset_right.trans (q.pinned_inside hj hf s.preserve)
  have hd := (B.optimize.choose_spec.exchanged hb s.basis locked).trans
    (s.reprice G b.bypass hx hq hj hf (hsat J hj.1))
  rw [← b.shared_total G hx hj.1] at hd
  change B.optimize.choose.prescribedLoss J ≤ (b.bill G).shared + q.blockLosses J +
    E.used + q.overcharge J - (b.bill G).dPlus + (Column.f:ℝ)*(P.failures J:ℝ) at hd
  have save := P.three_credit A hx hq h hi hk s
  obtain ⟨ht,hm,_⟩ := PriceRemainder.connected_last P A hx hq h hi hk
  have hc := P.discount_count hs hj.1 hj.2.1
  have dc : (P.discounted J).card = 0 := by omega
  have h₀ : (b.bill G).beyond ≤ (Column.f:ℝ)*(P.failures J:ℝ) := by
    unfold failures
    refine le_trans (le_add_of_nonneg_right ?_) (b.not_tried hx hq hj.1 (hsat _ hj.1) G)
    exact mul_nonneg Incidence.paperPolicy.nonneg (Nat.cast_nonneg _)
  have hT : 0 ≤ Paths.Global.T := by
    norm_num [Paths.Global.T,Paths.Price.T,Column.rho,Column.v,Column.zeta,Column.mu]
  have mr := (mark_cost_le hx hq hj.1).trans
    (mul_le_mul_of_nonneg_right tariff_values.2.2.2.1 (Nat.cast_nonneg _))
  rw [hm,Nat.cast_ofNat] at mr
  unfold allMarks markValue at mr
  have hh := mul_le_mul_of_nonneg_right missed_rates.1
    (Nat.cast_nonneg (α:=ℝ) (P.failures J))
  unfold untestedRate at hh
  have hcap : 0 ≤ B.completionCap J := sum_nonneg fun _ _ => q.cap_nn hx _
  have bound := P.blockNet_bound A G (J:=J)
  rw [B.active_net hj.1 hj.2.1,hk,hi,dc,rankCost,ht,
    show (3:ℕ)-2=1 by decide,Nat.cast_one,Nat.cast_zero,RegionalDirections.blockBill,
    dite_eq_left hj.1] at bound
  dsimp only [b] at hd h₀
  linarith only [bound,hd,save,hh,mr,hcap,missed_rates.2.1,q.direct_nonneg hx hq hj.1,
    mul_le_mul_of_nonneg_left h₀ hT,mul_nonneg qe_nonneg (q.hard_nn hx J)]

theorem connected_full_paid (hx : x ∈ subtourLP n) (hq : q.Full) (hs : S.Ordinary)
    (hf : A.funded S.book) (hsat : A.Saturated) (hp : A.Parallel) (hj : J ∈ q.cyclic)
    (hi : (q.isolates J).card = 0) (hk : (q.heavyClasses (B.heavy J) J).card = 1) :
    P.localGap A G J ≤ 0 := by
  by_contra! h
  have hr := P.priceRemainder_of_pos A G hx hq hs hf hsat hp hj h
  have hn := P.xp_nn A G hx hq hf (mem_filter.mp hj).1
  rw [localGap,ite_eq_left hr.shape.focused.rel.2] at h
  linarith only [h,hn,q.pressureCredit_nn J,q.bridgeCreditAt_nn hx hj,
    P.three_net A G hx hq hs hsat hr hi hk]

end Reservations.Bands.Region.Schedule.PriceRun
#print axioms Reservations.Bands.Region.Schedule.PriceRun.connected_full_paid
