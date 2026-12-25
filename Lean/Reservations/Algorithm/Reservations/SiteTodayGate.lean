import Reservations.SiteTodayClock
/-!
# Every lower-level fixed edge has been restored (§11)

The proof uses the prices of the two ordinary labels and the exact
band of the reserved piece edge. No hypothesis on the location of a
lower fixed label inside the restoration frame is needed.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan Incidence.Plan.Interleaved SpokeSchedule
set_option maxHeartbeats 1300000
set_option maxRecDepth 7500
variable {n m k : ℕ} {c x : Vec n} {d : Bands c x}
  {Q : Plan n m} {E : Interleaved Q k}

structure Chronology (E : Interleaved Q k) (d : Bands c x) (q : Fin m → ℤ) (u : Fin k → ℤ) : Prop where
  ordinary : Monotone q
  pieces : Monotone u
  a : ∀ j, d.band (Q.a j) = d.s (q j)
  b : ∀ j, d.band (Q.b j) = d.s (q j)
  price : ∀ i, d.band (E.edge i) = d.s (u i)
  pos : ∀ i, E.pos i = clock q (u i)

namespace Chronology
variable {q : Fin m → ℤ} {u : Fin k → ℤ} (R : Chronology E d q u)
include R

theorem piece_links (i : Fin k) : Placement.lowerLinks E d (u i) (pieceFrame E i) := by
  intro a ha hb
  simp only [fixedLinks,pieceFrame,Multiset.mem_add,mem_copies,mem_univ,mem_Iio,
    mem_filter,true_and] at ha ⊢
  rcases ha with ((⟨l,rfl⟩|⟨j,rfl⟩)|⟨j,rfl⟩)
  · rw [R.price,d.strict_price.lt_iff_lt] at hb
    exact .inl (.inl ⟨l,lt_of_not_ge (fun h => hb.not_ge (R.pieces h)),rfl⟩)
  · rw [R.a,d.strict_price.lt_iff_lt] at hb
    exact .inl (.inr ⟨j,by rw [R.pos,before_clock q R.ordinary];exact hb,rfl⟩)
  rw [R.b,d.strict_price.lt_iff_lt] at hb
  exact .inr ⟨j,by rw [R.pos,before_clock q R.ordinary];exact hb,rfl⟩

theorem ordinary_links (j : Fin m) : Placement.lowerLinks E d (q j) (ordinaryFrame E j) := by
  intro a ha hb
  simp only [fixedLinks,ordinaryFrame,Multiset.mem_add,mem_copies,mem_univ,mem_Iio,
    mem_filter,true_and] at ha ⊢
  rcases ha with ((⟨l,rfl⟩|⟨i,rfl⟩)|⟨i,rfl⟩)
  · rw [R.price,d.strict_price.lt_iff_lt] at hb
    exact .inl (.inl ⟨l,by rw [R.pos,after_clock q R.ordinary];exact hb.le,rfl⟩)
  · rw [R.a,d.strict_price.lt_iff_lt] at hb
    exact .inl (.inr ⟨i,lt_of_not_ge (fun h => hb.not_ge (R.ordinary h)),rfl⟩)
  rw [R.b,d.strict_price.lt_iff_lt] at hb
  exact .inr ⟨i,lt_of_not_ge (fun h => hb.not_ge (R.ordinary h)),rfl⟩

end Chronology
end Reservations.Assembly.Discount.Cutoff
#print axioms Reservations.Assembly.Discount.Cutoff.Chronology.ordinary_links
#print axioms Reservations.Assembly.Discount.Cutoff.Chronology.piece_links
