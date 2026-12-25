import Reservations.AdditionalTrees

/-!
# Integrating the switch schedule (S4)

Finite sums over price levels make both ties and open endpoints
explicit. Contact indices may be arbitrary labels. The forest, each
scheduled piece and the price of each switch are separate data.
-/
noncomputable section
namespace Reservations.Spokes
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1500000
variable {ι κ : Type*} {k : ℕ} {h : ℝ}

def lowWeight (f p : ι → ℝ) (t : ℝ) (i : ι) := if p i < t then f i else 0

structure Network (ι κ : Type*) (k : ℕ) (h : ℝ) where
  contacts : Finset ι
  pieces : Finset κ
  forest : Finset ι
  part : ι → κ
  v : ι → ℝ
  premium : ι → ℝ
  loss : κ → ℝ
  scheduled : Fin k → κ
  time : Fin k → ℝ
  width : 0 ≤ h
  parent : ∀ i ∈ contacts, part i ∈ pieces
  among : forest ⊆ contacts
  weights : ∀ i ∈ contacts, 0 ≤ v i
  nonnegative : ∀ i ∈ contacts, 0 ≤ premium i
  low : ∀ i ∈ forest, premium i < h
  events : ∀ j, scheduled j ∈ pieces
  start : ∀ j, 0 ≤ time j
  stop : ∀ j, time j < h
  degree : ∀ j, ∃ i ∈ forest, part i = scheduled j ∧ premium i ≤ time j

namespace Network
variable (N : Network ι κ k h)

def mass (K : κ) (t : ℝ) :=
  ∑ i ∈ N.contacts.filter (fun i => N.part i = K), lowWeight N.v N.premium t i

def deg (K : κ) (t : ℝ) :=
  ∑ i ∈ N.forest.filter (fun i => N.part i = K), lowWeight (fun _ => 1) N.premium t i

def switches (K : κ) (t : ℝ) :=
  ∑ j ∈ univ.filter (fun j => N.scheduled j = K), lowWeight (fun _ => 1) N.time t j

def Timely : Prop :=
  ∀ K ∈ N.pieces, ∀ t ≤ h, 0.734*N.deg K t + N.loss K < N.mass K t →
    ∃ j, N.scheduled j = K ∧ N.time j < t

def Bounded : Prop :=
  ∀ K ∈ N.pieces, (∑ i ∈ N.contacts.filter (fun i => N.part i = K), N.v i) ≤ 2 + N.loss K

theorem at_piece (hs : N.Timely) (hc : N.Bounded) {K : κ} (hK : K ∈ N.pieces)
    {t : ℝ} (ht : t ≤ h) : N.mass K t ≤
    0.734*N.deg K t + N.loss K + (2-0.734)*N.switches K t := by
  have nn : 0 ≤ N.switches K t :=
    sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
  rcases le_or_gt (N.mass K t) (0.734*N.deg K t + N.loss K) with h₀|h₀
  · exact h₀.trans (le_add_of_nonneg_right (mul_nonneg (by norm_num) nn))
  have cap : N.mass K t ≤ 2 + N.loss K := by
    exact (sum_le_sum (fun i hi => show lowWeight N.v N.premium t i ≤ N.v i by
      unfold lowWeight
      split
      · exact le_rfl
      exact N.weights i (mem_filter.mp hi).1)).trans (hc K hK)
  obtain ⟨j,hj,hjt⟩ := hs K hK t ht h₀
  obtain ⟨i,hi,hi',hip⟩ := N.degree j
  have hd : 1 ≤ N.deg K t := by
    have hm : i ∈ N.forest.filter (fun u => N.part u = K) := mem_filter.mpr ⟨hi,hi'.trans hj⟩
    exact le_trans (le_of_eq (ite_eq_left (hip.trans_lt hjt)).symm) (single_le_sum
      (f:=lowWeight (fun _ => 1) N.premium t) (fun _ _ => ite_nonneg zero_le_one le_rfl) hm)
  have he : 1 ≤ N.switches K t := by
    exact le_trans (le_of_eq (ite_eq_left hjt).symm) (single_le_sum
      (f:=lowWeight (fun _ => 1) N.time t) (fun _ _ => ite_nonneg zero_le_one le_rfl)
      (mem_filter.mpr ⟨mem_univ j,hj⟩))
  linarith only [hd,he,cap]

theorem at_level (hs : N.Timely) (hc : N.Bounded) {t : ℝ} (ht : t ≤ h) :
    (∑ i ∈ N.contacts, lowWeight N.v N.premium t i) ≤
    0.734*(∑ i ∈ N.forest, lowWeight (fun _ => 1) N.premium t i) +
    (∑ K ∈ N.pieces, N.loss K) +
    (2-0.734)*(∑ j, lowWeight (fun _ => 1) N.time t j) := by
  have hh := sum_le_sum (fun K hK => N.at_piece hs hc hK ht)
  simp only [sum_add_distrib,← mul_sum,mass,deg,switches] at hh
  rw [← sum_fiberwise_of_maps_to N.parent,
      ← sum_fiberwise_of_maps_to (t:=N.pieces) (g:=N.part) (s:=N.forest)
        (fun i hi => N.parent i (N.among hi)),
      ← sum_fiberwise_of_maps_to (t:=N.pieces) (g:=N.scheduled) (s:=univ)
        (fun j _ => N.events j)]
  exact hh

end Network
end Reservations.Spokes
