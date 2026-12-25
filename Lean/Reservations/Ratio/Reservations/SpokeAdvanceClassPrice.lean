import Reservations.SiteTodayResidual

/-! Integrate a local low-link count over the quotient classes of an
ordinary step. Using a larger rate saves at least (1-2rₚ) times its
increase, in addition to the full top price of each omitted attachment. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  (W : Realized L T) (D : Slot L i) {S : Labels n}
local notation "δ" => Windows.clipped d
local notation "μ" => unitAt L i

def rate := 1 - ∑ e ∈ cutEdges D.U \ betweenEdges D.U D.C, x e

def adjust := max 0 (min (δ D.mate) (δ D.link) - δ D.swap)

def charge (t : ℝ) :=
  1 + 2 * rate D + L.excess i/2 +
    (if c D.swap < t ∧ t ≤ min (c D.mate) (c D.link) then 1 else 0) -
    (if c D.mate < t then rate D else 0)

def Billed (S : Labels n) : Prop :=
  ∀ t : ℝ, (∑ e ∈ L.billing t i, x e) ≤ (S.filter (fun e => c e < t)).card +
    L.excess i/2 + charge D t

def old (L : d.Schedules hx) (T : Labels n) (i : Fin L.m) := T ∩ L.allBills i
def top (L : d.Schedules hx) (i : Fin L.m) := unitAt L i * (1+Bands.ratio)

theorem band_swap (cheap : c D.swap < L.topPrice i) :
    d.s (L.site i).level ≤ c D.swap ∧ c D.swap < d.s ((L.site i).level+1) :=
  ⟨(L.end_cell D.ends.mem.1).1.price D.left D.repair,cheap⟩

theorem reserve (cheap : c D.swap < L.topPrice i) (nn : 0 ≤ rate D) :
    μ * rate D + adjust D ≤ D.saving := by
  have ha := d.band_eq.mp D.mate_band
  have hb := d.band_eq.mp D.link_band
  have hp := band_swap D cheap
  have pay := Incidence.premium_lower nn (d.adjusted_window ha.1 ha.2).1
    (d.adjusted_window hb.1 hb.2).1 (d.adjusted_window hp.1 hp.2).1
  exact (add_comm _ _).le.trans (le_sub_iff_add_le.mp pay)

private theorem in_points {A B : Piece n} {e : Label n} (dis : Disjoint A B)
    (link : e ∈ betweenEdges A B) : c e ∈ L.points := by
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp link).2
  exact L.edge_point (mem_filter.mpr ⟨mem_univ _,mt Sym2.mk_isDiag_iff.mp
    (fun eq => disjoint_left.mp dis hu (eq.symm ▸ hv))⟩)

theorem integral (cheap : c D.swap < L.topPrice i)
    (w : Layers L) :
    (∑ t ∈ L.points, w.w t * (if i ∈ L.active t then charge D t else 0)) =
    (Column.ds:ℝ)*L.price i * (1+2*rate D + L.excess i/2) + adjust D -
      μ * rate D * (Bands.ratio - Bands.surcharge (L.price i) (c D.mate)) := by
  have ha := d.band_eq.mp D.mate_band
  have hb := d.band_eq.mp D.link_band
  have hp := band_swap D cheap
  simp only [active,mem_filter,mem_univ,true_and,Bands.Schedules.price,← d.succ,charge]
  have hl : d.s (L.site i).level ∈ L.points := L.lower_point i
  rw [d.layer_charge w.sum_eq _ _ hl (L.upper_point i) (in_points D.sep D.pair)
    (in_points D.right D.second) (in_points D.left D.repair) (d.positive _).le
    ⟨ha.1,ha.2.le⟩ ⟨hb.1,hb.2.le⟩ ⟨hp.1,hp.2.le⟩,
    d.compress_width,d.compress_min ha.1 ha.2 hb.1 hb.2,d.compress_edge hp.1 hp.2,
    sub_sub_sub_cancel_right,d.compress_tail ha.1 ha.2]
  unfold adjust unitAt Windows.clipped Windows.floorPrice
  ring

theorem slack (hc : IsMetric c) (cheap : c D.swap < L.topPrice i)
    (sub : S ⊆ L.allBills i) (low : Billed D S) :
    0 ≤ L.surplusMass S i + (Column.ds:ℝ)*L.price i * (L.excess i/2) +
      ((Column.ds:ℝ)*L.price i * (1+2*rate D + L.excess i/2) + adjust D -
      μ * rate D * (Bands.ratio - Bands.surcharge (L.price i) (c D.mate))) := by
  let w := layers L hc
  have constant : (∑ t ∈ L.points, w.w t * (if i ∈ L.active t then L.excess i/2 else 0)) =
      (Column.ds:ℝ)*L.price i*(L.excess i/2) := by
    have h := d.layer_interval w.sum_eq (L.lower_point i) (L.upper_point i)
      (show L.price i ≤ d.s ((L.site i).level+1) from d.monotone (by omega))
    unfold Bands.Schedules.price at h
    rw [d.compress_width] at h
    unfold Bands.Schedules.price
    rw [← h,sum_mul]
    exact sum_congr rfl fun t _ => by
      simp only [active,mem_filter,mem_univ,true_and,Bands.Schedules.price,← d.succ]
      split <;> simp
  rw [← surplus_eq S (Subset.refl L.points) w.sum_eq,← constant,← integral D cheap w,
    ← sum_add_distrib,← sum_add_distrib]
  apply sum_nonneg
  intro t ht
  rw [←mul_add,←mul_add]
  apply mul_nonneg (w.positive _ ht)
  split
  · have eq : L.bought S t i = S.filter fun e => c e < t := by
      rw [bought,bills_filter]
      ext e
      simp only [mem_inter,mem_filter]
      exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
    rw [eq]
    linarith only [low t]
  norm_num

private theorem surplus_expansion (T : Labels n) (i : Fin L.m) :
    L.surplusMass T i =
        (old L T i).card * top L i - (∑ e ∈ old L T i, δ e) -
        ∑ e ∈ L.allBills i, (d.compress (L.topPrice i)-d.compress (c e)) * x e := by
  unfold surplusMass difference
  simp_rw [mul_sub,mul_ite,mul_one,mul_zero]
  rw [sum_sub_distrib,←sum_filter,filter_mem_eq_inter,inter_comm]
  congr 1
  rw [←nsmul_eq_mul,←sum_const,←sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  have band := d.band_eq.mp (L.stage_spec (mem_filter.mp (mem_inter.mp he).2).2).1.1
  rw [d.compress_tail band.1 band.2,Windows.clipped,d.adjusted_edge band.1 band.2]
  unfold top unitAt Windows.floorPrice
  ring

theorem price (hc : IsMetric c) (cheap : c D.swap < L.topPrice i)
    (mate : D.mate = W.plan.a i) (gain : (L.trial i).z ≤ rate D)
    (sub : S ⊆ L.allBills i) (low : Billed D S) :
    (∑ e ∈ S, δ e) - D.saving + top L i * ((old L T i).card - (S.card:ℝ)) +
      μ * (1-2*Bands.ratio) * (rate D - (L.trial i).z) ≤
      (∑ e ∈ old L T i, δ e) - forfeited W i + W.balance i + W.unspent i := by
  have s := slack D hc cheap sub low
  have r := reserve D cheap ((L.nonnegative i).1.trans gain)
  have off : old L S i = S := inter_eq_left.mpr sub
  rw [surplus_expansion,off,mate] at s
  have fixed : W.unspent i = forfeited W i - μ * (L.trial i).z - W.extra i := by
    rw [Realized.unspent,forfeited,Slot.original_save,Incidence.premium,W.rate]
    rfl
  have width : (Column.ds:ℝ)*L.price i = μ * Bands.ratio := by
    unfold unitAt Windows.floorPrice Bands.ratio Bands.Schedules.price
    have nn : 1+(Column.u:ℝ) ≠ 0 := by norm_num [Column.u]
    field_simp
  have upper : W.pairPrice i ≤ Bands.ratio :=
    d.surcharge_le_ratio (W.prices i).1.1 (W.prices i).1.2
  have better := mul_nonneg (mul_nonneg (Windows.floor_pos d (L.site i).level).le
    (sub_nonneg.mpr upper)) (sub_nonneg.mpr gain)
  change 0 ≤ μ * (Bands.ratio - W.pairPrice i) * _ at better
  rw [width] at s
  rw [fixed,Realized.balance,Realized.debit,surplus_expansion,width]
  change _ ≤ _ - _ + (_ + _ + (_ + _ - μ * (L.trial i).z *
    (Bands.ratio - W.pairPrice i))) + _
  unfold Realized.pairPrice at better ⊢
  linarith only [s,r,better]

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.price
