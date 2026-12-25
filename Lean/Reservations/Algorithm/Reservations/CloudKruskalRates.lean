import Reservations.CloudKruskalPairs

/-! # Summing the local premium reduction over a block

At a terminal that supports a skipped string, the two incident edges
funded by its omitted mate fit the degree count at the smaller rate.
Every other referral receives the uniform rate.
-/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
variable {r z : Label q.final.card}
open Paths.Polygon.Problem (ρ rho_nn)
variable {Q : Book q.F q.U}

namespace RimPairs
variable (b : q.RimPairs Q J H)

theorem site_rate (hx : x ∈ subtourLP n) (hq : q.Full) (hh : H ⊆ q.heavyPool J)
    {S : Labels q.final.card} {D E : Finset (Piece n)} (sub : S ⊆ q.linksAt H V)
    (count : S.card + (if V ∈ D then 2 else 0) ≤
      (if V ∈ E then 2 else 0) + (if V ∈ q.terminals J then 2*q.valence H V else 0)) :
    (∑ e ∈ S, q.cycleRate Q J e) + (if V ∈ D then 2*ρ else 0) +
      (∑ _ ∈ b.omittedAt V, 2*ρ) ≤
      (if V ∈ E then 2*ρ else 0) + (if V ∈ q.terminals J then 2*ρ*(q.valence H V:ℝ) else 0) +
        2*(∑ p ∈ b.omittedAt V, Q.average x p) := by
  have nn := rho_nn
  rcases (b.omittedAt V).eq_empty_or_nonempty with empty|ne
  · rw [empty,sum_empty,sum_empty]
    have h := sum_le_sum (s:=S) fun e he =>
      (cycleRate_range Q hx hq (hh (mem_filter.mp (sub he)).1)).2
    rw [sum_const,nsmul_eq_mul] at h
    have ht := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr count) nn
    split_ifs at ht ⊢ <;> push_cast at ht <;> linarith only [h,ht]
  have vt : V ∈ q.terminals J := by
    obtain ⟨p,hp⟩ := ne
    obtain ⟨hp',eq⟩ := mem_filter.mp hp
    exact eq ▸ b.terminal _ hp'
  rw [ite_eq_left vt,sum_const,nsmul_eq_mul]
  have h := b.price_at hx hq ne sub hh
  split_ifs <;> linarith only [h,nn]

include b in
theorem charge (hx : x ∈ subtourLP n) (hq : q.Full) (hh : H ⊆ q.heavyPool J)
    {K : Piece n → Labels q.final.card} {S : Labels q.final.card}
    {D E : Finset (Piece n)} (hD : D ⊆ J) (hE : E ⊆ J)
    (cover : S ⊆ J.biUnion K) (sub : ∀ V ∈ J, K V ⊆ q.linksAt H V)
    (count : ∀ V ∈ J, (K V).card + (if V ∈ D then 2 else 0) ≤
      (if V ∈ E then 2 else 0) + (if V ∈ q.terminals J then 2*q.valence H V else 0)) :
    (∑ e ∈ S, q.cycleRate Q J e) + 2*ρ*D.card + 2*ρ*(q.poolOmitted H J).card ≤
      2*ρ*E.card + 2*ρ*(∑ V ∈ q.terminals J, (q.valence H V:ℝ)) +
        2*(∑ p ∈ q.poolOmitted H J, Q.average x p) := by
  choose! location site localize using fun e (he : e ∈ S) => mem_biUnion.mp (cover he)
  have h := sum_le_sum (s:=J) (fun V hv =>
    b.site_rate (D:=D) (E:=E) hx hq hh (sub V hv) (count V hv))
  have lower : (∑ e ∈ S, q.cycleRate Q J e) ≤
      ∑ V ∈ J, ∑ e ∈ K V, q.cycleRate Q J e := by
    rw [← sum_fiberwise_of_maps_to (g:=location) site (q.cycleRate Q J)]
    refine sum_le_sum fun V hv => sum_le_sum_of_subset_of_nonneg ?_
      (fun e he _ => (cycleRate_range Q hx hq (hh (mem_filter.mp (sub V hv he)).1)).1)
    intro e he
    obtain ⟨hem,eq⟩ := mem_filter.mp he
    exact eq ▸ localize e hem
  have f (I : Finset (Piece n)) (hi : I ⊆ J) :
      (∑ V ∈ J, if V ∈ I then 2*ρ else 0) = 2*ρ*I.card := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hi,sum_const,nsmul_eq_mul,mul_comm]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,
    f D hD,f E hE,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (q.terminal_sub J),
    ← mul_sum,← mul_sum,b.omitted_total,b.omitted_total,sum_const,nsmul_eq_mul] at h
  linarith only [h,lower]

end RimPairs
end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.RimPairs.charge
