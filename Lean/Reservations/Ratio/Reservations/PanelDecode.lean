import Reservations.PanelCount

/-!
# Realizing the keys accepted by the table checker

All valid decimal keys occur for every compatible choice of own bit
and orientation. Hence a valid table contains no spurious mass.
-/
noncomputable section
namespace Reservations.Selection
open Finset Parity Signed.Table
open scoped Classical
set_option maxHeartbeats 750000

def first (u : ℕ) : F := if Signed.Table.bit u then 1 else 0
def toggle (u : ℕ) : F := if u ≤ 2 then 1 else 0

theorem decode_digit (u : ℕ) (lo : 1 ≤ u) (hi : u ≤ 6) :
    digit (first u) (toggle u) (positive u) = u := by
  interval_cases u <;> decide

theorem partner_first (u : ℕ) (lo : 1 ≤ u) (hi : u ≤ 6) :
    first (partner u) = first u + toggle u := by
  interval_cases u <;> decide

theorem decode_pair {u v : ℕ} {m : F} (h : validPair u v (decide (m=1)) = true) :
    1 ≤ u ∧ u ≤ 6 ∧ 1 ≤ v ∧ v ≤ 6 ∧ first u + first v = m := by
  simp [validPair] at h
  obtain ⟨⟨⟨⟨lu,hu⟩,lv⟩,hv⟩,eq⟩ := h
  refine ⟨lu,hu,lv,hv,?_⟩
  unfold first
  rcases binary m with rfl|rfl <;>
    cases a : Signed.Table.bit u <;> cases b : Signed.Table.bit v <;>
    simp [a,b] at eq ⊢
  decide

theorem decode_single {L : ℕ} (pos : 0 < L) (small : L < 300)
    (r : Readout) (h : validKey L (decide (r.mark=1)) r.key = true) :
    ∃ t : SBits × SCoins, singleRead t.1 t.2 = r := by
  simp [validKey,pos.ne',small] at h
  obtain ⟨lu,hu,lv,hv,eq⟩ := decode_pair h
  let u := r.key/10
  let v := r.key%10
  let w : SBits := System.adjoin r.own ![first u,toggle u,first v,toggle v]
  let s : SCoins := ![r.orientation,positive u,positive v]
  refine ⟨(w,s),read_eq.mpr ⟨rfl,eq,rfl,?_⟩⟩
  change 10 * digit (first u) (toggle u) (positive u) + digit (first v) (toggle v) (positive v) = _
  rw [decode_digit u lu hu,decode_digit v lv hv]
  unfold u v
  omega

theorem decode_double {L : ℕ} (large : 300 ≤ L)
    (r : Readout) (h : validKey L (decide (r.mark=1)) r.key = true) :
    ∃ t : DBits × DCoins, doubleRead t.1 t.2 = r := by
  have h0 : L ≠ 0 := by omega
  simp [validKey,h0,large.not_gt] at h
  obtain ⟨⟨h₁,h₂⟩,hp⟩ := h
  obtain ⟨lu,hu,lv,hv,eq⟩ := decode_pair h₁
  obtain ⟨_,_,lz,hz,eq'⟩ := decode_pair h₂
  let u := r.key/1000
  let v := r.key/100%10
  let z := r.key%10
  have hm : first u + toggle u + first z = r.mark := by
    rw [← partner_first u lu hu,hp]
    exact eq'
  have hsum : first v + first z = toggle u := by
    have he : toggle u + first z = first v := by
      apply add_left_cancel (a := first u)
      rw [← add_assoc,hm]
      exact eq.symm
    rw [← he,add_assoc,double_zero,add_zero]
  let w : DBits := System.adjoin r.own
    (System.adjoin (first u) ![first v,toggle v,first z,toggle z])
  let s : DCoins := ![r.orientation,positive u,positive v,positive z]
  refine ⟨(w,s),read_eq.mpr ⟨rfl,eq,rfl,?_⟩⟩
  change 1000 * digit (first u) (first v + first z) (positive u) +
    100 * digit (first v) (toggle v) (positive v) +
    10 * digit (first u + (first v + first z)) (first v + first z) (!(positive u)) +
    digit (first z) (toggle z) (positive z) = _
  rw [hsum,← digit_partner,decode_digit u lu hu,decode_digit v lv hv,decode_digit z lz hz,hp]
  unfold u v z
  omega

end Reservations.Selection
