import Reservations.WallShares
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


noncomputable section
namespace Reservations.Review.Initial.Access.LowWalls
open TSPGap RecursiveTSP RecursiveTSP.Pricing Assembly Finset Classical
  Column Grid Bands.Schedules Laminar Reservations.Directed HeadPole
open Laminar.HeadSite.Access Laminar.HeadSite Laminar.HeadT1 Reservations.Exterior.Proposals
open Reservations.Exterior.Exchange Reservations.Exterior.Trees
set_option maxHeartbeats 4500000
set_option maxRecDepth 7500
variable {n : ℕ} {c x : Vec (n+1)} (hc : IsMetric c) (hx : x ∈ subtourLP (n+1))
variable {s : ℚ} {hs : (s:ℝ) ∈ Set.Ioo (1:ℝ) (mu:ℝ)}
  (C : ChildTrees (ProjectionBound.band c x s hs))
  {K₀ : Finset (Label (n+1))} (ht : IsKruskal (-c) K₀)
local notation "𝔇" => ProjectionBound.band c x s hs
local notation "𝕃" => provided (𝔇) hx
local notation "𝕟" => Nat.succ_pos n
local notation "𝕣" => Fin.last n
local notation "𝔼" => everyEdge 𝔇 hx
local notation "𝕗" => portionAt (T:=K₀) C 𝔼 hc ht
local notation "𝕄" => shares C 𝔼 hc ht (T:=K₀) 𝕣
variable (en : Piece (n+1) → Prop) (m a : Piece (n+1) → ℝ)
variable (P : (ProjectionBound.band c x s hs).Region)
local notation "D" => actual 𝕟 C 𝕃 hc ht (T:=K₀) en P
local notation "E" => Grid.excess x P.P
local notation "G" => edgeGraph (C.tree P)
local notation "J" => site_rowShare 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P
local notation "F" => Child.distribution E
variable (K : Piece (n+1) → Prop)
local notation "𝕂" => aboveKeep K P.P
local notation "𝔸" => HeadTripod.active (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕆" => HeadTripod.observed (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P
local notation "𝕋" => flexTotal 𝕟 C 𝕗 𝕣 𝕂 P.P P
local notation "𝕧" => HeadTripod.Witness.amount (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 𝕂 P
local notation "𝔹₀" => flexAmount 𝕟 C 𝕃 hc ht (T:=K₀) en P

theorem share_eq (r : HeadTripod.Rows C) (v : Fin P.children.card) :
    (D).share r v = J r (P.kid v) / F := by
  unfold actual
  split <;> rfl

theorem mass_le (r : HeadTripod.Rows C) :
    (D).mass r ≤ J r P.P / F := by
  have h := div_le_div_of_nonneg_right (share_whole 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P r)
    (F_nn (parent_excess_nn P hx))
  rw [← rem_sum 𝕃 P (J r),sum_div] at h
  unfold actual
  split <;> exact h

theorem mass_raw (r : HeadTripod.Rows C) :
    (D).mass r ≤ 𝕄 r.1 r.2 P.P :=
  (mass_le hc hx C ht en P r).trans (wall_share 𝕟 C 𝕃 hc ht 𝕣 P r P.P)

variable {p q : Fin P.children.card} {r : HeadTripod.Rows C}

theorem seen_positive (hr : r ∈ (D).live) (vis : (D).sees G p q r) :
    0 < J r P.P / F := by
  obtain ⟨v,hv,_,pos⟩ := vis.1
  exact pos.trans_le ((single_le_sum (fun u hu => (D).nonneg r hr u hu) hv).trans
    (((D).row r hr).trans (mass_le hc hx C ht en P r)))

/-- An omitted row in a normalized split must be a continuing direction
at a remaining cell. In particular this is impossible for a removal. -/
theorem missed (hr : r ∈ (D).live) (vis : (D).sees G p q r) (miss : r ∉ 𝔸) :
    P.P ∉ (𝕃).removals ∧ destination C r ≠ P.P ∧
      reached 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P r ∧ 0 < J r P.P / F := by
  have nd : destination C r ≠ P.P :=
    fun e => miss (direct_active (T:=K₀) (hx:=hx) 𝕟 C hc ht 𝕣 P K r e)
  have pos := seen_positive hc hx C ht en P hr vis
  refine ⟨?_,nd,reached_of_positive 𝕟 C 𝕃 hc ht 𝕣 P r P.P pos,pos⟩
  intro h
  have cap := share_cap 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P h r
  rw [ite_eq_right nd,zero_mul] at cap
  apply pos.not_ge
  simpa only [zero_div] using div_le_div_of_nonneg_right cap (F_nn (parent_excess_nn P hx))

/-- Only directions with positive shares on *both* sides are needed. -/
theorem seen_flex (vis : (D).sees G p q r) (ha : r ∈ 𝔸) :
    r ∈ flexDirs 𝕟 C 𝕗 𝕣 𝕂 P.P P p q := by
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2,?_⟩
  apply (HeadTripod.observed_flag (T:=K₀) 𝕟 C 𝔼 hc ht 𝕣 K P p q r).mp
  obtain ⟨⟨v,_,hv,hv'⟩,⟨w,_,hw,hw'⟩⟩ := vis
  rw [Sym2.eq_swap] at hw
  rw [share_eq hc hx C ht en P] at hv' hw'
  exact ⟨(𝕆).side_pos G ha hv (hv'.trans_le (wall_share 𝕟 C 𝕃 hc ht 𝕣 P r _)),
    (𝕆).side_pos G ha hw (hw'.trans_le (wall_share 𝕟 C 𝕃 hc ht 𝕣 P r _))⟩

/-- The part of the normalized flexible sum absent from the current
live directions. Its source set is kept, including on the complement side. -/
def omitted (p q : Fin P.children.card) (A : Piece (n+1)) :=
  ∑ i ∈ (D).live, if (D).sees G p q i ∧ source C i ⊆ A ∧ i ∉ 𝔸 then (D).mass i else 0
local notation "𝕦" => omitted hc hx C ht en P K

theorem amount_le (p q : Fin P.children.card) (A : Piece (n+1)) :
    𝔹₀ p q A ≤ 𝕧 p q A + 𝕦 p q A := by
  let S := (D).live.filter (fun i => (D).sees G p q i ∧ source C i ⊆ A ∧ i ∈ 𝔸)
  have le : (∑ i ∈ S, (D).mass i) ≤ 𝕧 p q A := by
    rw [HeadTripod.Witness.amount_original]
    refine (sum_le_sum (fun i _ => mass_raw hc hx C ht en P i)).trans ?_
    change (∑ i ∈ S, 𝕄 i.1 i.2 P.P) ≤
      ∑ i ∈ (flexDirs 𝕟 C 𝕗 𝕣 𝕂 P.P P p q).filter (fun i => source C i ⊆ A), 𝕄 i.1 i.2 P.P
    apply sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨_,vis,src,act⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨seen_flex hc hx C ht en P K vis act,src⟩
    exact fun i _ _ => shares_nn C 𝔼 hc ht 𝕣 _ _ _
  apply le_trans _ (add_le_add le (le_refl _))
  unfold S omitted flexAmount
  rw [sum_filter,←sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  by_cases a : (D).sees G p q i <;> by_cases b : source C i ⊆ A <;>
    by_cases t : i ∈ 𝔸 <;> simp [a,b,t]

theorem total_left (p q : Fin P.children.card) :
    𝔹₀ p q univ = (D).splitMass G p q := by
  simp [flexAmount,HeadTripod.Cell.splitMass]

theorem total_right (p q : Fin P.children.card) :
    𝕧 p q univ = 𝕋 p q := by
  rw [HeadTripod.Witness.amount_original]
  unfold flexTotal
  refine sum_congr ?_ (fun i _ => rfl)
  ext i
  simp

/-- If the normalized matrix overstates a live split, the missing part
comes from a strict ancestor. This cannot occur at a removed member. -/
def Short : Prop :=
  ∃ p q A, (G).Adj p q ∧ 𝕧 p q A < 𝔹₀ p q A

theorem short_row (h : Short hc hx C ht en P K) :
    P.P ∉ (𝕃).removals ∧
    ∃ p q A, (G).Adj p q ∧ 𝕧 p q A < 𝔹₀ p q A ∧
      𝔹₀ p q A - 𝕧 p q A ≤ 𝕦 p q A ∧
      ∃ i ∈ (D).live, (D).sees G p q i ∧ source C i ⊆ A ∧ i ∉ 𝔸 ∧
        destination C i ≠ P.P ∧ reached 𝕟 C 𝕃 hc ht (T:=K₀) 𝕣 P i ∧ 0 < J i P.P / F := by
  obtain ⟨p,q,A,adj,lt⟩ := h
  have le : 𝔹₀ p q A - 𝕧 p q A ≤ 𝕦 p q A := by
    linarith only [amount_le hc hx C ht en P K p q A]
  have pos := (sub_pos.mpr lt).trans_le le
  have ex : ∃ i ∈ (D).live, (D).sees G p q i ∧ source C i ⊆ A ∧ i ∉ 𝔸 := by
    by_contra h
    apply pos.not_ge
    unfold omitted
    apply sum_nonpos
    intro i hi
    by_cases hv : (D).sees G p q i ∧ source C i ⊆ A ∧ i ∉ 𝔸
    · exact (h ⟨i,hi,hv⟩).elim
    rw [ite_eq_right hv]
  obtain ⟨i,hi,vis,src,miss⟩ := ex
  obtain ⟨nr,nd,orig,hit⟩ := missed hc hx C ht en P K hi vis miss
  exact ⟨nr,p,q,A,adj,lt,le,i,hi,vis,src,miss,nd,orig,hit⟩

end Reservations.Review.Initial.Access.LowWalls
#print axioms Reservations.Review.Initial.Access.LowWalls.short_row
