import Reservations.PaperSlotGeometry
import Reservations.PaperPositiveCounts

/-!
# The gains of 35/256 and 36/256 from test-list geometry in §13

The slot sum supplies the special test for a complementary pair.
For the stronger entry an oriented test at the lower index is
required only when the upper pair is noncomplementary.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

theorem special_price (hh : D.Distinct) (g : D.Regular)
    (T : PaperTests J A) (P : D.DescentA T) {j : J} (q : D.SinglePair j)
    (hl : D.height (D.mark q.k) < D.ht q.i)
    (p : D.SinglePair q.k) (hS : D.SingleShapesP T p q.c)
    (special : D.mark p.k + D.mark p.i ∈ T.opp q.k q.c) :
    ∃ W, D.AntiPrice T q W (22/256) := by
  have rep := p.pair.trans (add_comm _ _)
  have top := D.repr_top p.c p.b p.earlier rep
  have mk : D.ht p.k < D.ht q.i :=
    (D.unique_top top (D.height_top g (hh.nz q.k))).trans_lt hl
  obtain ⟨hw,hex,slots⟩ := hS
  have adj := P.hadj q.k p.k p.i p.c p.b p.earlier rep p.single q.c
  have cas : ∀ c ∈ T.opp q.k q.c,
      (∃ t e, D.ht p.k < D.ht t ∧ D.ht t < D.ht q.k ∧ c = D.value t e) ∨
      (D.mark q.k + c = D.value p.k p.c ∨ D.mark q.k + c = D.value p.i p.b) ∨
      c = D.value p.k (!p.c) ∨
      (∃ t e, D.ht t < D.ht p.k ∧ c = D.value t e) := by
    intro c hc
    obtain ⟨t,e,htj,rfl⟩ := slots c hc
    rcases lt_trichotomy (D.ht p.k) (D.ht t) with hlt|heq|hgt
    · exact Or.inl ⟨t,e,hlt,htj,rfl⟩
    · obtain rfl := D.inj heq
      by_cases he : e = p.c
      · subst he
        exact Or.inr (Or.inl (Or.inr (sum_cancelP rep)))
      · rw [bool_neP he]
        exact Or.inr (Or.inr (Or.inl rfl))
    exact Or.inr (Or.inr (Or.inr ⟨t,e,hgt,rfl⟩))
  obtain ⟨t,e,_,ht⟩ := slots _ special
  have eq := ht.symm
  have mem : D.value t e ∈ T.opp q.k q.c := ht ▸ special
  have high := D.side_specialP hh g.complete T P.toDescentM P.hopp q.k q.c p.earlier
    rep p.single adj eq mem (fun c hc _ => cas c hc)
  let W := fun x s => D.SpecW x s p.k p.i p.c p.b
  have price : D.HighPrice T q W (22/256) := by
    refine ⟨?_,?_,?_,?_⟩
    · exact fun _ _ => D.specW_flip (D.ht_ne mk).symm (D.ht_ne (p.earlier.trans mk)).symm
    · exact D.excl_designP T P.toDescentM P.hopp q.k q.c p.earlier
        rep hw hex W (fun _ _ => D.specW_of)
    · exact D.spec_opposite hh g.complete p.c p.b (D.ht_ne p.earlier)
        (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below)) q.i
    · have eq := D.specW_cost hh g.complete p.c p.b (D.ht_ne p.earlier)
        (D.ht_ne p.below) (D.ht_ne (p.earlier.trans p.below))
      unfold W
      linarith only [eq,high]
  exact ⟨W,(price.net_price le_rfl).anti⟩

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

def SlotTests {j : J} (q : D.SinglePair j) (e : ℝ) : Prop :=
  (∃ t f, D.mark q.k + D.mark q.i = D.value t f) ∧ M.Supplement q.i q.k q.b ∧
  (e ≤ 70 ∨ (e ≤ 105 ∧ M.Supplement q.k q.i q.c ∧
    (¬D.Complementary q → ∀ ω, D.Oriented q (M.tests ω))))

theorem slot_gain (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hl : D.height (D.mark q.k) < D.ht q.i)
    (early : M.EarlyTests q) (hr : D.Represented (D.mark q.k))
    (lower : D.Represented (D.mark q.i)) {e : ℝ} (tests : M.SlotTests q e) (b : Bool) :
    33/256 + e/(4*16384*(Signed.T:ℝ)) ≤ M.gain j b := by
  obtain ⟨slot,low,ex⟩ := tests
  have hz := M.slot_Z hh g S (D.ht_ne q.earlier).symm lower hr (by rw [add_comm]; exact slot) low
  by_cases post : ∃ ω, D.hgG (M.tests ω) q.k q.i q.c ≠ 0
  · rcases ex with le|⟨le,upper,orient⟩
    · apply count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
      by_cases comp : D.Complementary q
      · have prices := M.oriented_prices hh g S q hl hr post
          (fun ω => D.complementary_oriented hh q comp (M.tests ω)) (r:=21/256) (Or.inl le_rfl)
        linarith only [M.anti_sharp_avg hh g S q hz prices b]
      exact M.sharp_late hh g S q hl hr post comp hz b
    apply count_shiftP le (g₀:=36/256) (by norm_num [Signed.T])
    have prices : ∀ ω, ∃ V, D.AntiPrice (M.tests ω) q V (22/256) := by
      by_cases comp : D.Complementary q
      · have nc := fun h => (D.no_comp_iff q).mp h comp
        obtain ⟨p,hp⟩ := S.singles q.k q.c (D.noncomp_or_single hh g slot lower nc) hr
        exact fun ω => D.special_price hh g _ (M.descent ω) q hl p (hp ω)
          (by rw [D.slot_special_eq hh slot nc p]; exact upper nc ω)
      exact M.oriented_prices hh g S q hl hr post (orient comp) (Or.inr ⟨le_rfl,comp⟩)
    linarith only [M.anti_sharp_avg hh g S q hz prices b]
  push Not at post
  have avg := M.sharp_free hh g S q hl early post hz b
  rcases ex with le|⟨le,upper,_⟩
  · obtain ⟨_,hY⟩ := D.hg_hom_pair hh g.complete M.w M.tests M.nonnegative M.unit
      M.descent S.singles S.doubles S.unrep q
    obtain ⟨_,Y⟩ := D.hg_XY_avg M.w M.tests M.nonnegative q (M.accepted hh g S) hY
    apply count_shiftP le (g₀:=35/256) (by norm_num [Signed.T])
    linarith only [avg,Y]
  have hY := M.slot_Z hh g S (D.ht_ne q.earlier) hr lower slot upper
  apply count_shiftP le (g₀:=36/256) (by norm_num [Signed.T])
  linarith only [avg,D.sharp_Y_avg M.w M.tests M.nonnegative q hY]

end SelectiveScan
end Reservations.Selection.System
