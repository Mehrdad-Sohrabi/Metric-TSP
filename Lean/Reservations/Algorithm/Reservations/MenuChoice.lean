import Reservations.HalfMixed
import Reservations.LedgerPayment

/-!
# Choosing the regional tariff

The authority to use a half weight requires neither two draws nor
two exchanges in the same region. The comparison uses the better of
the two conditional means.
-/
noncomputable section
namespace Reservations.Exterior.Controls.Region.Stage
open Finset TSPGap RecursiveTSP.Pricing Exchange Trees Score Trees.Count Trees.RegionList
open scoped Classical
set_option maxHeartbeats 2900000
set_option maxRecDepth 4000

inductive Split where
  | plain
  | full
  | half
  deriving DecidableEq

def Split.fraction : Split → ℝ
  | .plain => 0
  | .full => 1
  | .half => 1/2

def Split.allowed (m : Split) (e : ℝ) : Prop :=
  match m with
  | .plain => True
  | .full => e ≤ 0.4
  | .half => e ≤ (Column.y:ℝ)+0.0735

def Split.liability (m : Split) (a w : ℝ) : ℝ :=
  match m with
  | .plain => (Column.cQ:ℝ)*a
  | .full => (Column.cStar:ℝ)*w
  | .half => ((Column.cStar:ℝ)*w+(Column.cQ:ℝ)*a)/2

def Split.penalty (m : Split) (e t u z : ℝ) : ℝ :=
  match m with
  | .plain => (Column.cQ:ℝ)*(phiBill e+t)
  | .full => (Column.cStar:ℝ)*(mixedBill e+mixedExtra e z+u)
  | .half => ((Column.cStar:ℝ)*(mixedBill e+u)+(Column.cQ:ℝ)*(φ*e+t))/2

variable {n : ℕ} {x c : Vec (n+1)} {D : Finset (Shore (n+1))}
    {P U : Shore n} (L : RegionList c x D) (hx : x ∈ subtourLP (n+1))
    (ν : TreeDist n (internal x))

def Test (m : Split) (P : Shore n) (hp : 0 < ν.probEvent (InducesTreeOn P)) :=
  match m with
  | .plain => DenseTest L hx ν (nonmixed (excess x P)) P hp
  | .full => DenseTest L hx ν .combined P hp
  | .half => DenseTest L hx ν .combined P hp ∧ DenseTest L hx ν .ordinary P hp

def net (m : Split) (P : Shore n) :=
  m.liability (demandAt L .ordinary P) (demandAt L .combined P) -
    m.penalty (excess x P) (tollAt L false P) (tollAt L true P) (added L P)

def award (m : Split) (P : Shore n) := L.price (castShore P) * (net L m P / (Column.extCost:ℝ))

theorem exists_tariff (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {m : Split} (ha : m.allowed (excess x P))
    (test : Test L hx ν m P hp) :
    ∃ s, s.allowed (excess x P) ∧ DenseTest L hx ν s P hp ∧
      net L m P ≤ (Column.extCost:ℝ)*scoreAt L hx ν s P hp := by
  cases m with
  | plain =>
    refine ⟨nonmixed (excess x P),?_,test,?_⟩
    · unfold nonmixed
      split
      · assumption
      · rename_i h1
        exact ⟨(lt_of_not_ge h1).le,he.le⟩
    · exact sub_le_iff_le_add.mpr (tariff_payment L hx ν hν h hP hp he)
  | full =>
    have hs : Stage.combined.allowed (excess x P) := ha
    refine ⟨.combined,hs,test,?_⟩
    have h0 := score_nn L hx ν hν h hP hp he hs
    have hc : 0 ≤ (Column.cStar:ℝ) :=
      by exact_mod_cast (by decide +kernel : (0:ℚ) ≤ Column.cStar)
    have h1 := mul_le_mul_of_nonneg_left (mixed_payment L hx ν hν h hP hp ha) hc
    dsimp only [net,Split.liability,Split.penalty]
    linarith only [h1,mul_le_mul_of_nonneg_right common_rate.2.2 h0]
  | half =>
    have ht : excess x P ≤ (Column.y:ℝ)+0.0735 := ha
    have hs : Stage.combined.allowed (excess x P) := ht.trans (by norm_num [Column.y])
    have hl : Stage.ordinary.allowed (excess x P) := ht.trans (by norm_num [Column.y])
    have h0 := score_nn L hx ν hν h hP hp he hs
    have h1 := score_nn L hx ν hν h hP hp he hl
    have hm := half_mixed L hx ν hν h hP hp hs
    have hq := half_plain L hx ν hν h hP hp ht
    dsimp only at hm hq
    have hb := combined_max h0 h1 (sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr hm))
      (sub_le_iff_le_add.mpr (sub_le_iff_le_add.mpr hq))
    rcases le_total (scoreAt L hx ν .combined P hp) (scoreAt L hx ν .ordinary P hp) with hh|hh
    · rw [max_eq_right hh] at hb
      refine ⟨.ordinary,hl,test.2,?_⟩
      dsimp only [net,Split.liability,Split.penalty]
      linarith only [hb]
    · rw [max_eq_left hh] at hb
      refine ⟨.combined,hs,test.1,?_⟩
      dsimp only [net,Split.liability,Split.penalty]
      linarith only [hb]

theorem paid_row (hν : IsMaxEntropyLimit ν) (h : eligible L P)
    (hP : P.Nonempty) (hp : 0 < ν.probEvent (InducesTreeOn P))
    (he : excess x P < 2) {m : Split} (ha : m.allowed (excess x P))
    (test : Test L hx ν m P hp) :
    L.Row hx lam_nn δ ν (castShore P) (award L m P) := by
  obtain ⟨s,a,t,h1⟩ := exists_tariff L hx ν hν h hP hp he ha test
  have hext : 0 < (Column.extCost:ℝ) :=
    by exact_mod_cast (by decide +kernel : (0:ℚ) < Column.extCost)
  have bound : award L m P ≤ L.price (castShore P) * scoreAt L hx ν s P hp :=
    mul_le_mul_of_nonneg_left ((div_le_iff₀ hext).mpr (h1.trans_eq (mul_comm _ _))) h.2.1.le
  exact .inr ⟨P,rfl,hP,he,hp,_,_,_,threshold_valid L hx s _ h.1,
    dense_suffices L hx ν hν h.1 hP hp he a t,
    bound.trans_eq (charge_form L hx ν hν h.1 hP hp h.2.1 s)⟩

end Reservations.Exterior.Controls.Region.Stage
