import Reservations.SpokeAdvanceMatchedStrong
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Every subfamily admits a row with at most four conflicts. The
sole degree pattern that could prevent this is 2 versus 5. In that
pattern every vertex of degree two receives two reinforced terminals,
which violates the levy bound. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Matching
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Grid Incidence Incidence.Plan Attachments Attachments.Connectors Ranked
open Route
set_option maxHeartbeats 850000
set_option maxRecDepth 7200
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T} {i j : Fin L.m}
  {S : Finset (Fin L.m)} {h : ℝ} {e : Label (n+1)} {u v : Fin (n+1)}
  {a b : Fin L.m → Fin (n+1)} {A K : Piece (n+1)}
open Bypass
variable {pay : Fin L.m → ℝ}
local notation "amt" => Early.Concentration.amount
local notation "raw" => Early.Concentration.totalAt
local notation "levy" => Early.Concentration.levy

open Bands.Region.Schedule

namespace Light
variable (R : Light L S)
include R

theorem raw_le (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i) :
    (∑ j ∈ incidentAt L S K, (amt) L j K) ≤ (raw) L (L.site i).level K := by
  have sub : incidentAt L S K ⊆ Early.Concentration.row L (L.site i).level := by
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨x,hx⟩ := ((R.anchor i hi).inside _ hk).1
    have eq := R.active.common hj hi (((R.anchor j hj).inside _ h).2 hx)
      (((R.anchor i hi).inside _ hk).2 hx)
    exact Early.Concentration.in_row.mpr (congrArg Bands.Region.level eq)
  exact sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Early.Concentration.amount_nn _ _ _)

theorem loaded (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (mass : 1 ≤ (amt) L i K) :
    (incidentAt L S K).card * (0.68:ℝ) + 0.32 ≤ (raw) L (L.site i).level K := by
  have inc : i ∈ incidentAt L S K := mem_filter.mpr ⟨hi,hk⟩
  have lower : (∑ _ ∈ (incidentAt L S K).erase i, (0.68:ℝ)) ≤
      ∑ j ∈ (incidentAt L S K).erase i, (amt) L j K := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,hk⟩ := mem_filter.mp (mem_erase.mp hj).2
    exact (R.anchor _ hj).heavy _ hk
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem inc,Nat.cast_sub (card_pos.mpr ⟨i,inc⟩)] at lower
  have bound := R.raw_le hi hk
  rw [← sum_erase_add _ _ inc] at bound
  push_cast at lower
  linarith only [bound,lower,mass]

theorem strong_loss (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (mass : 1 ≤ (amt) L i K) {r t : ℝ}
    (count : r ≤ ((incidentAt L S K).card:ℝ)) (hr : 2 < r*0.68 + 0.32)
    (ht : 0 ≤ t) (price : 2 ≤ (r*0.68+0.32)*t) :
    1 - t ≤ loss L i K := by
  let q := (raw) L (L.site i).level K
  have sum : r*0.68 + 0.32 ≤ q := by linarith only [count,R.loaded hi hk mass]
  have hq : 2 < q := hr.trans_le sum
  have k : Early.Concentration.kept q ≤ t := by
    rw [Early.Concentration.kept,ite_eq_right (not_le.mpr hq),
      div_le_iff₀ (lt_trans (by norm_num) hq),mul_comm]
    exact price.trans (mul_le_mul_of_nonneg_right sum ht)
  have nn := sub_nonneg.mpr (Early.Concentration.kept_range q).2
  calc
    _ ≤ 1 - Early.Concentration.kept q := sub_le_sub_left k _
    _ ≤ (amt) L i K * (1 - Early.Concentration.kept q) := le_mul_of_one_le_left nn mass
    _ = loss L i K := by rw [mul_sub,mul_one]; rfl

theorem high_five (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (count : 5 ≤ (incidentAt L S K).card) : 0.28 ≤ loss L i K := by
  have c : (5:ℝ) ≤ (incidentAt L S K).card := by exact_mod_cast count
  have sum : 3.40 ≤ (raw) L (L.site i).level K := by linarith only [c,R.load hi hk]
  have high := loss_bound ((R.anchor i hi).heavy _ hk) (by norm_num) sum
    (t:=10/17) (by norm_num) (by norm_num)
  linarith only [high]

theorem strong_pair (hi : i ∈ S) (big : Strong L i) :
    ∃ X Y, X ≠ Y ∧ sockets L 0.025 i = {X,Y} ∧ 1 ≤ (amt) L i X ∧
      (0.28 ≤ (levy) L i → 1.10 ≤ (amt) L i X) := by
  obtain ⟨X,Y,ne,eq⟩ := (R.anchor i hi).two
  obtain ⟨A,mem,one,plus⟩ := big
  rw [eq,mem_insert,mem_singleton] at mem
  rcases mem with rfl|rfl
  · exact ⟨_,_,ne,eq,one,plus⟩
  exact ⟨_,_,ne.symm,eq.trans (pair_comm _ _),one,plus⟩

theorem hard_pair (hi : i ∈ S) (big : Strong L i) (hard : 4 < (adjacent L S i).card) :
    ∃ X Y, X ≠ Y ∧ sockets L 0.025 i = {X,Y} ∧
      (incidentAt L S X).card = 2 ∧ (incidentAt L S Y).card = 5 ∧ 1.10 ≤ (amt) L i X := by
  obtain ⟨X,Y,ne,eq,one,plus⟩ := R.strong_pair hi big
  have x : X ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_self ..
  have y : Y ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have sub : adjacent L S i ⊆ (incidentAt L S X).erase i ∪ (incidentAt L S Y).erase i := by
    intro j hj
    obtain ⟨hj,share⟩ := mem_filter.mp hj
    obtain ⟨ji,hj⟩ := mem_erase.mp hj
    obtain ⟨K,hk,hK⟩ := not_disjoint_iff.mp share
    rw [eq,mem_insert,mem_singleton] at hk
    rcases hk with rfl|rfl
    · exact mem_union_left _ (mem_erase.mpr ⟨ji,mem_filter.mpr ⟨hj,hK⟩⟩)
    exact mem_union_right _ (mem_erase.mpr ⟨ji,mem_filter.mpr ⟨hj,hK⟩⟩)
  have bound := (card_le_card sub).trans (card_union_le _ _)
  have xm : i ∈ incidentAt L S X := mem_filter.mpr ⟨hi,x⟩
  have ym : i ∈ incidentAt L S Y := mem_filter.mpr ⟨hi,y⟩
  rw [card_erase_of_mem xm,card_erase_of_mem ym] at bound
  have x0 := card_pos.mpr ⟨i,xm⟩
  have y0 := card_pos.mpr ⟨i,ym⟩
  have fee := paid_loss (R.anchor _ hi) eq ne
  have paid := fee.trans_lt (R.small _ hi)
  have v := R.at_most_five hi y (by linarith only [paid,loss_nn L i X])
  have x3 : (incidentAt L S X).card ≤ 3 := by
    by_contra! d
    have n : (4:ℝ) ≤ (incidentAt L S X).card := by
      exact_mod_cast (show 4 ≤ (incidentAt L S X).card by omega)
    have h := R.strong_loss hi x one n (by norm_num) (t:=0.66) (by norm_num) (by norm_num)
    linarith only [h,paid,loss_nn L i Y]
  have x2 : (incidentAt L S X).card ≤ 2 := by
    by_contra! d
    have n : (3:ℝ) ≤ (incidentAt L S X).card := by
      exact_mod_cast (show 3 ≤ (incidentAt L S X).card by omega)
    have h := R.strong_loss hi x one n (by norm_num) (t:=0.848) (by norm_num) (by norm_num)
    have other := R.expensive hi y (by omega)
    linarith only [h,paid,other]
  refine ⟨X,Y,ne,eq,by omega,by omega,plus ?_⟩
  exact (R.high_five hi y (by omega)).trans ((le_add_of_nonneg_left (loss_nn L i X)).trans fee)

theorem peel (big : ∀ i ∈ S, Strong L i) (ne : S.Nonempty) :
    ∃ i ∈ S, (adjacent L S i).card ≤ 4 := by
  by_contra! hard
  obtain ⟨i,hi⟩ := ne
  obtain ⟨X,Y,xy,eq,x2,y5,_⟩ := R.hard_pair hi (big _ hi) (hard _ hi)
  have x : X ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_self ..
  have y : Y ∈ sockets L 0.025 i := by rw [eq]; exact mem_insert_of_mem (mem_singleton_self _)
  have le : (∑ _ ∈ incidentAt L S X, (1.10:ℝ)) ≤ ∑ j ∈ incidentAt L S X, (amt) L j X := by
    refine sum_le_sum fun j hj => ?_
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨A,B,_,e,_,b5,plus⟩ := R.hard_pair hj (big _ hj) (hard _ hj)
    rw [e,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · exact plus
    omega
  rw [sum_const,nsmul_eq_mul,x2] at le
  have sum : 2.20 ≤ (raw) L (L.site i).level X := by
    have h := le.trans (R.raw_le hi x)
    norm_num at h
    linarith only [h]
  have more := loss_bound ((R.anchor i hi).heavy _ x) (by norm_num) sum
    (t:=0.91) (by norm_num) (by norm_num)
  linarith only [more,R.high_five hi y y5.ge,paid_loss (R.anchor _ hi) eq xy,R.small i hi]

end Light
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Light.peel
