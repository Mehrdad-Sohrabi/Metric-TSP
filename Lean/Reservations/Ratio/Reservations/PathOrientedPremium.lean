import Reservations.PathGroupedMass

/-!
# Section 6.4, premium charge on a prescribed adjacency

The predecessor saving uses the same label premium as the prescribed
purchase. At grouped edges the f term is priced by the average rather
than the universal multiplier. This is the amount recovered from an
omitted edge of the skipped string.
-/
noncomputable section
namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Paths.Polygon.Problem Paths.Search
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

namespace Paths.Search.Book
variable {m n : ℕ} {F : Labels m} {U : Fin m → Piece n} (Q : Book F U)
  {x : Vec n} {e : Label m}

theorem average_range (hx : x ∈ subtourLP n) (he : e ∈ F)
    (hz : threshold ≤ Incidence.mass x U e) : 0 ≤ Q.average x e ∧ Q.average x e ≤ ρ := by
  have hm := threshold_pos.trans_le hz
  rw [average]
  refine ⟨div_nonneg (sum_nonneg fun b hb => mul_nonneg (hx.1 b) (Q.range _ he b hb).1)
    hm.le, (div_le_iff₀ hm).mpr ?_⟩
  rw [← Q.sum_mass x he,mul_comm, sum_mul]
  exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (Q.range _ he b hb).2.1 (hx.1 b)

theorem basic_available (hx : x ∈ subtourLP n) (he : e ∈ F)
    (hz : threshold ≤ Incidence.mass x U e) :
    Incidence.mass x U e * Q.average x e ≤ Q.available x e := by
  rw [average,mul_div_cancel₀ _ (threshold_pos.trans_le hz).ne']
  refine sum_le_sum fun b hb => mul_le_mul_of_nonneg_left ?_ (hx.1 b)
  exact le_add_of_nonneg_right (div_nonneg (Q.range _ he b hb).2.2 threshold_pos.le)

theorem two_f_available (hx : x ∈ subtourLP n) (he : e ∈ F)
    (hz : threshold ≤ Incidence.mass x U e) :
    2*(Column.f:ℝ) * Q.average x e ≤ Q.available x e := by
  have h : (2:ℝ)*Column.f ≤ threshold := by
    unfold threshold
    exact_mod_cast (by decide +kernel : 2*Column.f ≤ Column.h)
  exact (mul_le_mul_of_nonneg_right (h.trans hz) (Q.average_range hx he hz).1).trans
    (Q.basic_available hx he hz)

theorem grouped_algebra {a p δ : ℝ} (ha : 0 ≤ a) (hb : a ≤ ρ) (hd : 0 ≤ δ) :
    δ * min a p ≤ ρ * max 0 (δ - (Column.f:ℝ)) + (Column.f:ℝ)*a := by
  have h₀ := mul_le_mul_of_nonneg_left (min_le_left a p) hd
  rcases le_total δ (Column.f:ℝ) with h|h
  · rw [max_eq_left (sub_nonpos.mpr h),mul_zero,zero_add]
    exact h₀.trans (mul_le_mul_of_nonneg_right h ha)
  rw [max_eq_right (sub_nonneg.mpr h)]
  linarith only [h₀,mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr h)]

theorem predecessor_algebra {a p δ w : ℝ} (hb : a ≤ ρ) (hd : 0 ≤ δ) (hw : w ≤ δ) :
    δ * min a p + w * (ρ - min ρ p) ≤ ρ * δ := by
  have h := mul_le_mul_of_nonneg_left (min_le_min hb (le_refl p)) hd
  linarith only [h,mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr (min_le_left ρ p))]

end Paths.Search.Book

namespace Bands.Region.Schedule.OrientedBlock
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  {q : Schedule R R.children} {H T : Labels q.final.card} {J : Finset (Piece n)}
  (B : q.OrientedBlock J H T) (G : Edges n)
  (Q : Book q.F q.U) (l : Label q.final.card → Label n) {e : Label q.final.card}

def predecessorWeight (e : Label q.final.card) :=
  if Even (crossings (B.dirs.owner e) G) ∧ B.dirs.peer e ∈ B.dirs.tests (B.dirs.owner e)
  then max 0 (q.testCredit (B.dirs.owner e) (B.dirs.peer e)) else 0

def priorGain (e : Label q.final.card) :=
  B.predecessorWeight G e * (ρ - min ρ (Q.premium (l e)))

def preSaving := ∑ e ∈ H, B.priorGain G Q l e

theorem weight_limit (hx : x ∈ subtourLP n) (he : e ∈ H) :
    B.predecessorWeight G e ≤ face x (B.dirs.owner e) (B.dirs.peer e) := by
  have hs := q.loss_nn hx (q.ordinary_final (mem_inter.mp (B.dirs.ordinary _ he)).2)
  rw [predecessorWeight]
  split
  · refine max_le (face_nn ..) ?_
    rw [testCredit,face]
    linarith only [hs,min_le_right (1:ℝ) (pairSum x (B.dirs.owner e) (B.dirs.peer e))]
  exact face_nn ..

theorem no_group_weight (hg : e ∈ B.groupEdges) : B.predecessorWeight G e = 0 := by
  have h := (mem_filter.mp hg).2
  exact ite_eq_right (fun hh => (mem_sdiff.mp (mem_inter.mp h).1).2 (mem_inter.mp hh.2).2)

theorem link_price (hx : x ∈ subtourLP n) (hq : q.Full)
    (hH : H ⊆ q.heavyPool J) (he : e ∈ H) :
    Q.correction x e (l e) + B.priorGain G Q l e ≤
      ρ * B.effective e + (Column.f:ℝ)*(if e ∈ B.groupEdges then Q.average x e else 0) := by
  have h₁ := (mem_inter.mp (hH he)).1
  have hz := q.prescribed_bound hx hq e (mem_union_left _ h₁)
  obtain ⟨ha,hb⟩ := Q.average_range hx (mem_filter.mp h₁).1 hz
  have hd : max (1-Incidence.mass x q.U e) 0 =
      face x (B.dirs.owner e) (B.dirs.peer e) := by
    rw [face,← q.oriented_mass (B.dirs.actual e he)]
    rcases le_total 1 (Incidence.mass x q.U e) with h|h
    · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
    rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]
  rw [Book.correction,hd,priorGain,effective,HeavyDirections.effective]
  by_cases hg : e ∈ B.groupEdges
  · rw [B.no_group_weight G hg,zero_mul,add_zero,ite_eq_left (mem_filter.mp hg).2,ite_eq_left hg]
    exact Book.grouped_algebra ha hb (face_nn ..)
  have hn : B.dirs.peer e ∉ B.dirs.grouped B.group (B.dirs.owner e) :=
    fun hp => hg (mem_filter.mpr ⟨he,hp⟩)
  rw [ite_eq_right hn,ite_eq_right hg,mul_zero,add_zero]
  exact Book.predecessor_algebra hb (face_nn ..) (B.weight_limit G hx he)

end Bands.Region.Schedule.OrientedBlock
end Reservations
