import Reservations.CloudLayerThreePayment

/-!
# A sharper payment for rank-one cycle support

On parallel strings the uniform fractional basis is feasible. For
two strings, weight 0.1905 pays every incidence, including distinct
ordinary ends. With three or more strings the full low weight suffices,
giving an additional saving proportional to the cycle count.
-/
noncomputable section
namespace Reservations.Paths.Density
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Graphic Price Column
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {m : ℕ} {H E : Labels m} {D M X : Vec m}

def oneFee (z : ℕ) : ℝ := if z = 1 then 0.07787 else 0.06884 - 0.01323*(z:ℝ)

theorem one_uniform (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hl : Loopless H E) (hr : rank H E = 1) (hc : 2 ≤ (E.card:ℝ)) :
    Base E (rank H) (fun _ => 1 / (E.card:ℝ)) := by
  have pos : 0 < (E.card:ℝ) := by linarith only [hc]
  constructor
  · exact fun _ _ => ⟨by positivity,(div_le_iff₀ pos).mpr (by linarith only [hc])⟩
  · intro S hs
    rcases S.eq_empty_or_nonempty with rfl|⟨v,hv⟩
    · simp [rank]
    have sub := singleton_subset_iff.mpr hv
    obtain ⟨T,h₁,h₂⟩ := relative_pair ((union_subset_union_right hs).trans hf) (hd.mono_right hs) sub
    have low : 1 ≤ rank H S :=
      (hl v (hs hv)).trans (by rw [← h₁,← h₂]; exact Nat.cast_le.mpr (card_le_card (inter_subset_inter Subset.rfl sub)))
    rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one]
    exact le_trans ((div_le_one pos).mpr (Nat.cast_le.mpr (card_le_card hs))) low
  rw [sum_const,nsmul_eq_mul,← mul_div_assoc,mul_one,div_self pos.ne',hr]

private theorem one_weight {z : ℕ} (hz : 1 ≤ z) {u : ℝ} (hu : u = (z:ℝ)+1) :
    ∃ w : ℝ, 0 ≤ w ∧ w ≤ (w₀:ℝ) ∧
      w ≤ (1+(qE:ℝ)-1/u)/3 ∧ w ≤ (1+2*(qE:ℝ)-1/u)/4 ∧
      2*(f:ℝ)*(u-1) ≤ oneFee z + w*(2*(1-(f:ℝ))*u-2) := by
  subst u
  by_cases he : z = 1
  · subst z
    refine ⟨0.1905,?_⟩
    norm_num [oneFee,w₀,k,ded,qE,cQ,τ,B,h,fH,theta,R,Column.v,zeta,mu,rho,f]
  have high : 2 ≤ (z:ℝ) := by exact_mod_cast (by omega : 2 ≤ z)
  have top : 1 / ((z:ℝ)+1) ≤ 1/3 := (div_le_iff₀ (by positivity)).mpr (by linarith only [high])
  have tests : 0 ≤ (w₀:ℝ) ∧ (w₀:ℝ) ≤ (1+(qE:ℝ)-1/3)/3 ∧
      (w₀:ℝ) ≤ (1+2*(qE:ℝ)-1/3)/4 ∧
      2*(w₀:ℝ)*f ≤ 0.06884 ∧ 2*(f:ℝ)+0.01323 ≤ 2*(w₀:ℝ)*(1-f) := by
    norm_num [w₀,k,ded,qE,cQ,τ,B,h,fH,theta,R,Column.v,zeta,mu,rho,f]
  obtain ⟨nn,a,b,c,d⟩ := tests
  refine ⟨w₀,nn,le_rfl,by linarith only [a,top],by linarith only [b,top],?_⟩
  rw [oneFee,ite_eq_right he]
  linarith only [c,mul_le_mul_of_nonneg_right d (Nat.cast_nonneg (α:=ℝ) z)]

theorem one_density (hf : H ∪ E ⊆ TSPGap.edgeFinset m) (hd : Disjoint H E)
    (hl : Loopless H E) (hb : Bridgeless H E) (hr : rank H E = 1)
    {z : ℕ} (hz : (E.card:ℝ)-rank H E = (z:ℝ))
    (ch : Charges E D M X) (nn : ∀ e ∈ E, 0 ≤ D e) :
    ∃ S ⊆ E, ∃ p, Base E (rank H) p ∧
      2*(f:ℝ)*((E.card:ℝ) - rank H E) ≤ oneFee z +
      (w₀:ℝ)*pressure (rank H) D S + ∑ e ∈ E, bill M X p e := by
  have hu : (E.card:ℝ) = (z:ℝ)+1 := by linarith only [hr,hz]
  have pos : 1 ≤ z := by
    by_contra! small
    rw [show z = 0 by omega,Nat.cast_zero,zero_add] at hu
    obtain ⟨e,rfl⟩ := card_eq_one.mp (by exact_mod_cast hu : E.card = 1)
    have bad := hb e (mem_singleton_self e)
    rw [hr,erase_singleton] at bad
    simp [rank] at bad
  have hc : 2 ≤ (E.card:ℝ) := by
    have p := (Nat.cast_le (α:=ℝ)).mpr pos
    rw [Nat.cast_one] at p
    linarith only [hu,p]
  obtain ⟨w,hw,hb,w₁,w₂,raw⟩ := one_weight pos hu
  obtain ⟨S,hs,_,hp⟩ := solid_max hf hd nn
  have np : 0 ≤ pressure (rank H) D S := by simpa [pressure,rank] using hp ∅ (empty_subset E)
  refine ⟨S,hs,_,one_uniform hf hd hl hr hc,?_⟩
  let p : Vec m := fun _ => 1/(E.card:ℝ)
  have cap : w*(∑ e ∈ E, D e) ≤ ∑ e ∈ E, bill M X p e := by
    rw [mul_sum]
    refine sum_le_sum fun e he => ?_
    obtain ⟨hm,hx,h⟩ := ch e he
    rw [bill]
    dsimp only [p]
    rcases h with ⟨eq,h⟩|⟨a,b⟩
    · rw [eq]
      linarith only [mul_le_mul_of_nonneg_left h hw,mul_le_mul_of_nonneg_right w₁ hm]
    linarith only [mul_le_mul_of_nonneg_left b hw,mul_le_mul_of_nonneg_right w₂ hx,
      mul_le_mul_of_nonneg_left a (show 0 ≤ 1-1/(E.card:ℝ) by
        refine sub_nonneg.mpr ((div_le_one (by linarith only [hc])).mpr ?_)
        linarith only [hc])]
  have bound := (mul_le_mul_of_nonneg_left (hp E Subset.rfl) hw).trans
    (mul_le_mul_of_nonneg_right hb np)
  conv_lhs at bound => rw [pressure]
  unfold p at cap
  linarith only [bound,cap,raw,hr,congrArg (fun r : ℝ => w*r) hr,
    congrArg (fun r : ℝ => (f:ℝ)*r) hr]

end Reservations.Paths.Density

namespace Reservations.Bands.Region.Schedule.RimSelection
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Reservations.Bands.Residual SimpleGraph Paths.Graphic Paths.Density Paths.Price Column
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J : Finset (Piece n)}
  {H T : Labels q.final.card} (L : q.RimSelection J T)

theorem rank_one_payment (hx : x ∈ subtourLP n) (hj : q.relevant J) (h : q.First H J)
    (t : Forest T (q.blockEdges J)) (hk : H ⊆ T) (hr : rank L.base L.active = 1) :
    ∃ (C : q.CutPool J) (F : Labels q.final.card), Forest F (q.heavyPool J) ∧ L.base ∪ L.fixed ⊆ F ∧
      2*(f:ℝ)*q.cycles J ≤ oneFee (q.cycles J) +
        (w₀:ℝ)*(C.benefit + q.overcharge J) +
        (qE:ℝ)*(∑ e ∈ L.E, L.activeX e) +
        (w₀:ℝ)*(∑ e ∈ L.E, L.activeMiddle e) +
        ∑ e ∈ (L.E \ F) ∪ L.fixed, L.activeM e := by
  have hf := (union_subset_union_right L.active_sub).trans L.base_edges
  have hd := L.base_disjoint.mono_right L.active_sub
  obtain ⟨S,hs,p,b,cost⟩ := one_density hf hd (fun e he => L.loopless hj e (L.active_sub he))
    L.active_bridgeless hr (L.active_eq hj (L.base_acyclic hj h t hk))
    (fun e he => L.active_charges hx hj e (L.active_sub he))
    (fun e he => L.activeD_nn hx hj e (L.active_sub he))
  exact L.payment_of_support hx hj h t hk hs b cost

end Reservations.Bands.Region.Schedule.RimSelection
#print axioms Reservations.Paths.Density.one_density
#print axioms Reservations.Bands.Region.Schedule.RimSelection.rank_one_payment
