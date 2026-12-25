import Reservations.SpokeAdvanceEarlyWitness
import Reservations.SpokeAdvanceEarlyLayers
import Reservations.SiteNextPremium
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! A positive balance shortfall on a primary pair forces two distinct
components among its inexpensive positive contacts. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 650000
set_option maxRecDepth 8400
section General
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def Split (L : d.Schedules hx) (i : Fin L.m) : Prop :=
  ∃ A ∈ neighbors L i, 0 < (L.site i).load (L.step i) A ∧
    ∃ B ∈ neighbors L i, 0 < (L.site i).load (L.step i) B ∧
      part L (base L i) A ≠ part L (base L i) B

theorem base_band (L : d.Schedules hx) (i : Fin L.m) : Band d (L.site i).level (base L i) :=
  ⟨(Windows.floor_ge _ _).trans_lt
    (lt_mul_of_one_lt_right (Windows.floor_pos _ _) (by norm_num : (1:ℝ) < 1 + 0.025)),
    (Windows.inside_band _ _ (by norm_num : (0.025:ℝ) ≤ 0.07204)).le⟩

theorem part_at (hA : U ∈ neighbors L i) {a : Fin n} (ha : a ∈ U) :
    part L (base L i) U = spanAt (L.lowPrefix (base L i)) a :=
  part_eq (base_band L i) (i:=i) rfl
    (((L.site i).mem_children.mp ((L.localPlan _).final_sub (mem_filter.mp hA).1)).1) ha

theorem mass_cluster (hg : 0 < gap L i) (hs : ¬Split L i) : Together L i := by
  obtain ⟨A,hA,p⟩ : ∃ A ∈ neighbors L i, 0 < (L.site i).load (L.step i) A := by
    by_contra! emp
    have h : mass L i ≤ 0 := sum_nonpos emp
    exact hg.not_ge (max_le le_rfl (by linarith only [h]))
  obtain ⟨hA',u,hu,v,hv,ne,pr⟩ := mem_filter.mp hA
  refine ⟨A,hA',u,hu,v,hv,ne,pr,?_⟩
  intro B hB p' w hw
  have he : part L (base L i) A = part L (base L i) B :=
    Classical.byContradiction fun h => hs ⟨A,hA,p,B,hB,p',h⟩
  rw [← part_at hA hu,he,part_at hB hw]
  exact spanAt_mem.mpr (SimpleGraph.Reachable.refl _)

theorem apart (h : Split L i) : ¬ Together L i := by
  obtain ⟨A,hA,p,B,hB,p',ne⟩ := h
  rintro ⟨V,_,u,_,_,_,_,_,sub⟩
  apply ne
  have eq (V : Piece n) (hv : V ∈ neighbors L i) (hp : 0 < (L.site i).load (L.step i) V) :
      part L (base L i) V = spanAt (L.lowPrefix (base L i)) u := by
    obtain ⟨w,hw,_⟩ := (mem_filter.mp hv).2
    rw [part_at hv hw]
    exact congrArg compVerts
      (SimpleGraph.ConnectedComponent.sound (spanAt_mem.mp (sub V hv hp hw)).symm)
  exact (eq A hA p).trans (eq B hB p').symm

end General

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {i : Fin L.m}

theorem early_split (W : Realized L T) (hc : IsMetric c) (hT : Bands.Greedy L.priorityKey T)
    (hp : L.Principal i) (hz : (L.trial i).z < (Column.k0:ℝ))
    (pos : 18.55 * funds L i + 0.70 * (L.price i * Grid.retained W i) +
        19.66 * W.balance i <
      L.price i * (0.062563 - 0.519 * (L.localPlan (L.site i)).deficit (L.step i))) :
    Split L i ∧ 0.05 ≤ W.pairPrice i ∧ W.balance i < L.price i * 0.00319 := by
  have hq := (L.localPlan _).bounded hx (L.in_plan i)
  have h0 := hq.1.trans hq.2
  have hn : 0 ≤ L.price i := (d.positive _).le
  have hδ := mul_nonneg hn h0
  have hf := funds_nn L i
  have hb := W.balance_nonneg hc hT i
  have hr := mul_nonneg hn (Grid.retained_nn W i)
  have hh : 0.05 ≤ W.pairPrice i := by
    by_contra! h
    have h' := cheap_retention (i:=i) W (hz.trans_le Incidence.paperPolicy.ordered') h
    linarith only [pos,hδ,hf,hb,hn,mul_le_mul_of_nonneg_left h' hn]
  have hl : W.balance i < L.price i * 0.00319 := by linarith only [pos,hδ,hf,hr,hn]
  refine ⟨?_,hh,hl⟩
  by_contra hs
  have h := pool_gap W hc hT hp ((by norm_num : (0.025:ℝ) ≤ 0.05).trans hh)
    (hl.trans_le (mul_le_mul_of_nonneg_left (by norm_num) hn))
  have hlo : L.price i * 0.0105 * (mass L i - 2) ≤ funds L i := by
    rcases le_or_gt (gap L i) 0 with ge|gt
    · refine le_trans ?_ hf
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hn (by norm_num))
        ((le_max_right ..).trans ge)
    rw [funds,ite_eq_left (mass_cluster gt hs)]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (mul_nonneg hn (by norm_num))).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Windows.floor_ge d _) (by norm_num)) gt.le)
  have h₁ := mul_le_mul_of_nonneg_left
    (show (0.166:ℝ) ≤ Column.f by norm_num [Column.f]) hn
  linarith only [pos,hδ,hlo,h,hr,hb,h₁,hn]

end Reservations.Assembly.Discount.Cutoff.Early
