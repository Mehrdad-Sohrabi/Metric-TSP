import Reservations.PaperOverrides

/-!
# The count 35 when the upper mark has the larger top

The upper mask equation is fresh for the witnesses of the lower
represented mark. This proof uses just one mandatory witness of the
specified designation. It applies also when that mark is double.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1800000
variable {I J A Ω : Type} [AddCommGroup A] [Module F A] (D : System I J A)
variable [Fintype J]

def Stops (T : PaperTests J A) (j : J) (b : Bool) (t : J) (c : Bool) : Prop :=
  ({D.value t c} : Finset A) ∈ T.excl j ∨ D.value t c ∈ T.wit j b

theorem stop_slot (T : PaperTests J A) {j t : J} {b c : Bool} (ht : D.ht t < D.ht j)
    (h : D.Stops T j b t c) (x : Mask A) :
    2 * D.massR (D.paperRule T) x (D.value j b) ≤
      miss (D.mark j) x * (samples J - D.massR (D.paperRule T) x (D.value t c)) := by
  rw [D.mass_pairR _ x _ j,massR,←sum_oneP,←sum_sub_distrib,mul_sum]
  apply sum_le_sum
  intro s _
  rw [D.slot_pairedR]
  by_cases hw : D.FallsR (D.paperRule T) x s (D.value t c)
  · have no : ¬D.AllowedAt (D.paperRule T) x s j b := by
      rcases h with h|h
      · exact D.blocks_out T ⟨ht,h⟩ x s b hw
      intro acc
      have low : D.Below (D.ht j) (D.value t c) := fun l hl => (D.top t c).1 l (ht.trans_le hl)
      exact acc.2.2.2.1 _ h ((D.stableR _ x s low (D.bound j).le).mp hw)
    rw [ind_oneP hw,sub_self,mul_zero,ind_zeroP no]
  rw [ind_zeroP hw,sub_zero,mul_one]
  exact ind_imp fun h => h.1

namespace SelectiveScan
variable {D} [Fintype Ω] (M : D.SelectiveScan Ω)

theorem blocker (hh : D.Distinct) (g : D.Regular) (S : M.Shapes) {j : J}
    (hr : D.Represented (D.mark j)) (b : Bool) :
    ∃ t c, D.ht t ≤ D.height (D.mark j) ∧ ∀ ω, D.Stops (M.tests ω) j b t c := by
  by_cases hd : D.Double j
  · obtain ⟨p⟩ := D.doubled hh hd
    obtain ⟨t,_,c,_,ht,_,wit,-⟩ := S.witness j p b
    have eq := D.unique_top (D.repr_top p.d p.b p.lt p.left) (D.height_top g (hh.nz j))
    exact ⟨t,c,ht.trans_eq eq,fun ω => Or.inr (wit ω).1⟩
  obtain ⟨p,-⟩ := S.singles j b hd hr
  have eq := D.unique_top (D.repr_top p.c p.b p.earlier (p.pair.trans (add_comm _ _)))
    (D.height_top g (hh.nz j))
  exact ⟨p.k,p.c,eq.le,fun ω => Or.inl (S.upper j p ω)⟩

theorem lower_fixed (hh : D.Distinct) (g : D.Regular) {j t : J} {c : Bool}
    (q : D.SinglePair j) (hi : D.height (D.mark q.i) < D.height (D.mark q.k))
    (ht : D.ht t ≤ D.height (D.mark q.i)) (ω : Ω) (h : D.Stops (M.tests ω) q.i q.b t c) :
    16 * D.collapseR (D.paperRule (M.tests ω)) j +
      D.pickedR (D.paperRule (M.tests ω)) t c ≤ 1 := by
  let ok := D.paperRule (M.tests ω)
  let P := M.descent ω
  have hn := D.height_top g (hh.nz q.i)
  have hm := D.height_top g (hh.nz q.k)
  have nn := D.lower_top hn (D.mark_below q.i)
  have mn := D.lower_top hm (D.mark_below q.k)
  have low := ht.trans_lt (D.lower_top hn (D.mark_lower q.i))
  let free := fun x => samples J - D.massR ok x (D.value t c)
  have early : D.Earlier (D.height (D.mark q.i)) free := by
    intro l hl x
    exact congrArg (samples J - ·) (D.earlier_massR ok t (D.top t c) l (ht.trans hl) x)
  have early' : D.Earlier (D.height (D.mark q.k)) (fun x => miss (D.mark q.i) x * free x) := by
    intro l hl x
    dsimp only
    rw [D.earlier_miss hn.1 l (by omega),early l (hi.le.trans hl)]
  have ha := q.pair.trans (add_comm _ _)
  have hr : D.value q.k q.c + D.value q.i q.b ∈ P.H := ha ▸ P.marks j
  have E : D.E 0 (fun x => 4 * D.massR ok x (D.mark j)) ≤
      D.E 0 (fun x => miss (D.mark q.k) x * (miss (D.mark q.i) x * free x)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := D.mass_productM x P.toDescentM _ P.hopp q.c q.b q.earlier hr
    have h2 := mul_le_mul_of_nonneg_left (D.stop_slot _ low h x) (miss_bounds (D.mark q.k) x).1
    rw [ha]
    unfold free ok
    linarith only [h1,h2]
  rw [D.E_mul,D.fair_draw hm mn early',D.fair_draw hn nn early] at E
  have top := D.repr_top q.c q.b q.earlier ha
  have hS := samples_pos (J := J)
  unfold collapseR lossR pickedR
  rw [D.fair_draw top (D.bound q.k) (D.earlier_massR _ q.k top)]
  unfold free ok at E
  rw [D.E_sub,D.E_const] at E
  field_simp
  linarith only [E]

theorem count35 (hh : D.Distinct) (g : D.Regular) (S : M.Shapes)
    {j : J} (q : D.SinglePair j) (hi : D.height (D.mark q.i) < D.height (D.mark q.k))
    (hr : D.Represented (D.mark q.i)) :
    M.loss j ≤ 1/16 - 35/(4*16384*(Signed.T:ℝ)) := by
  obtain ⟨t,c,ht,stop⟩ := M.blocker hh g S hr q.b
  have total : 16 * M.loss j + M.picked t c ≤ 1 := by
    rw [loss,picked,mul_sum,← sum_add_distrib]
    refine le_trans ?_ M.unit.le
    apply sum_le_sum
    intro ω _
    linarith only [mul_le_mul_of_nonneg_left (M.lower_fixed hh g q hi ht ω (stop ω)) (M.nonnegative ω)]
  have lower : 15/128 ≤ M.picked t c := M.accepted hh g S t c
  norm_num [Signed.T]
  linarith only [total,lower]

end SelectiveScan
end Reservations.Selection.System
