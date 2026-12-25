import Reservations.SpokeAdvanceMatchedCredit
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Seven colors suffice, regardless of top-component multiplicity.
An anchor with six incident demands would consume at least 0.34
of the local levy. Two anchors with four incidences each would consume
at least 0.34. Both are impossible on a surviving demand. -/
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

def incidentAt (L : d.Schedules hx) (S : Finset (Fin L.m)) (K : Piece (n+1)) :=
  S.filter fun i => K ∈ sockets L 0.025 i

def loss (L : d.Schedules hx) (i : Fin L.m) (K : Piece (n+1)) :=
  (amt) L i K - Early.Concentration.share L i K

theorem loss_nn (L : d.Schedules hx) (i : Fin L.m) (K : Piece (n+1)) :
    0 ≤ loss L i K := by
  rw [loss,Early.Concentration.share]
  exact sub_nonneg.mpr (mul_le_of_le_one_right (Early.Concentration.amount_nn L i K)
    (Early.Concentration.kept_range _).2)

theorem paid_loss {Y : Piece (n+1)} (ha : AnchorSets L i)
    (eq : sockets L 0.025 i = {K,Y}) (ne : K ≠ Y) :
    loss L i K + loss L i Y ≤ (levy) L i := by
  have sub : sockets L 0.025 i ⊆ Early.Concentration.group L i := by
    intro A hA
    by_contra no
    have h := ha.heavy _ hA
    rw [Early.Concentration.amount_zero no] at h
    norm_num at h
  have le := sum_le_sum_of_subset_of_nonneg sub (f:=loss L i)
    (fun _ _ _ => loss_nn L i _)
  rw [eq,sum_pair ne] at le
  rw [Early.Concentration.levy,← Early.Concentration.amount_total,Early.Concentration.usable,
    ← sum_sub_distrib]
  exact le

theorem loss_bound (mass : 0.68 ≤ (amt) L i K) {r t : ℝ}
    (hr : 2 < r) (sum : r ≤ (raw) L (L.site i).level K)
    (ht : 0 ≤ t) (price : 2 ≤ r*t) :
    0.68 * (1 - t) ≤ loss L i K := by
  let q := (raw) L (L.site i).level K
  have hq : 2 < q := hr.trans_le sum
  have k : Early.Concentration.kept q ≤ t := by
    rw [Early.Concentration.kept,ite_eq_right (not_le.mpr hq),
      div_le_iff₀ (lt_trans (by norm_num) hq),mul_comm]
    exact price.trans (mul_le_mul_of_nonneg_right sum ht)
  have nn := sub_nonneg.mpr (Early.Concentration.kept_range q).2
  calc
    _ ≤ 0.68 * (1 - Early.Concentration.kept q) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left k _) (by norm_num)
    _ ≤ (amt) L i K * (1 - Early.Concentration.kept q) :=
      mul_le_mul_of_nonneg_right mass nn
    _ = loss L i K := by rw [mul_sub,mul_one]; rfl

structure Light (L : d.Schedules hx) (S : Finset (Fin L.m)) : Prop where
  active : Active L S 0.025
  anchor : ∀ i ∈ S, AnchorSets L i
  small : ∀ i ∈ S, (levy) L i < 0.322

namespace Light
variable (R : Light L S)
include R

theorem load (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i) :
    (incidentAt L S K).card * (0.68:ℝ) ≤ (raw) L (L.site i).level K := by
  have sub : incidentAt L S K ⊆ Early.Concentration.row L (L.site i).level := by
    intro j hj
    obtain ⟨hj,h⟩ := mem_filter.mp hj
    obtain ⟨x,hx⟩ := ((R.anchor i hi).inside _ hk).1
    have eq := R.active.common hj hi (((R.anchor j hj).inside _ h).2 hx)
      (((R.anchor i hi).inside _ hk).2 hx)
    exact Early.Concentration.in_row.mpr (congrArg Bands.Region.level eq)
  have le : (∑ _j ∈ incidentAt L S K, (0.68:ℝ)) ≤
      ∑ j ∈ incidentAt L S K, (amt) L j K :=
    sum_le_sum fun j hj => (R.anchor j (mem_filter.mp hj).1).heavy _ (mem_filter.mp hj).2
  rw [sum_const,nsmul_eq_mul] at le
  exact le.trans (sum_le_sum_of_subset_of_nonneg sub
    (fun _ _ _ => Early.Concentration.amount_nn _ _ _))

theorem at_most_five (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (low : loss L i K < 0.322) : (incidentAt L S K).card ≤ 5 := by
  by_contra! many
  have count : (6:ℝ) ≤ (incidentAt L S K).card := by
    exact_mod_cast (show 6 ≤ (incidentAt L S K).card by omega)
  have sum : 4.08 ≤ (raw) L (L.site i).level K := by linarith only [count,R.load hi hk]
  have high := loss_bound ((R.anchor i hi).heavy _ hk) (by norm_num) sum
    (t:=0.5) (by norm_num) (by norm_num)
  linarith only [low,high]

theorem expensive (hi : i ∈ S) (hk : K ∈ sockets L 0.025 i)
    (many : 4 ≤ (incidentAt L S K).card) : 0.17 ≤ loss L i K := by
  have count : (4:ℝ) ≤ (incidentAt L S K).card := by exact_mod_cast many
  have sum : 2.72 ≤ (raw) L (L.site i).level K := by linarith only [count,R.load hi hk]
  have high := loss_bound ((R.anchor i hi).heavy _ hk) (by norm_num) sum
    (t:=0.75) (by norm_num) (by norm_num)
  linarith only [high]

def adjacent (L : d.Schedules hx) (S : Finset (Fin L.m)) (i : Fin L.m) :=
  (S.erase i).filter fun j => ¬Disjoint (sockets L 0.025 i) (sockets L 0.025 j)

theorem degree (hi : i ∈ S) : (adjacent L S i).card ≤ 6 := by
  obtain ⟨X,Y,ne,eq⟩ := (R.anchor i hi).two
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
  rw [card_erase_of_mem (show i ∈ incidentAt L S X from mem_filter.mpr ⟨hi,x⟩),
      card_erase_of_mem (show i ∈ incidentAt L S Y from mem_filter.mpr ⟨hi,y⟩)] at bound
  have paid := (paid_loss (R.anchor _ hi) eq ne).trans_lt (R.small _ hi)
  have u := R.at_most_five hi x (by linarith only [paid,loss_nn L i Y])
  have v := R.at_most_five hi y (by linarith only [paid,loss_nn L i X])
  by_cases hx : 4 ≤ (incidentAt L S X).card
  · by_cases hy : 4 ≤ (incidentAt L S Y).card
    · linarith only [paid,R.expensive hi x hx,R.expensive hi y hy]
    omega
  omega

end Light
end Reservations.Assembly.Discount.Cutoff.Matching
#print axioms Reservations.Assembly.Discount.Cutoff.Matching.Light.degree
