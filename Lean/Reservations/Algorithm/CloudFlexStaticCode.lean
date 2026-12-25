import CloudFlexStatic
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Extending compressed occupied level numbers to a total embedding -/
noncomputable section
namespace Reservations.Paper.Cable.OldRows
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff Orient.Timed
set_option maxHeartbeats 900000
variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  (L : d.Schedules hx)

def levelNumber (z : ℤ) :=
  if h : ∃ i, (L.site i).level = z then bandNum L h.choose
  else L.m + 1 + Encodable.encode z

theorem band_bounded (i : Fin L.m) : bandNum L i ≤ L.m := by
  unfold bandNum
  exact (card_filter_le _ _).trans (by simp)

theorem level_injective : Function.Injective (levelNumber L) := by
  intro a b eq
  unfold levelNumber at eq
  split at eq <;> split at eq
  · rename_i p q
    rcases lt_trichotomy (L.site p.choose).level (L.site q.choose).level with lt|e|gt
    · exact False.elim ((band_lt (L:=L) lt).ne eq)
    · exact p.choose_spec.symm.trans (e.trans q.choose_spec)
    exact False.elim ((band_lt (L:=L) gt).ne eq.symm)
  · rename_i p _
    have := band_bounded L p.choose
    omega
  · rename_i _ q
    have := band_bounded L q.choose
    omega
  exact Encodable.encode_injective (Nat.add_left_cancel eq)

def code : ℤ ↪ ℕ := ⟨levelNumber L,level_injective L⟩

theorem code_eq (i : Fin L.m) : code L (L.site i).level = bandNum L i := by
  change levelNumber L _ = _
  have p : ∃ j, (L.site j).level = (L.site i).level := ⟨i,rfl⟩
  rw [levelNumber,dif_pos p]
  exact le_antisymm (band_le p.choose_spec.le) (band_le p.choose_spec.ge)

end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.code_eq

