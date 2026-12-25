import Reservations.PathBypassKit

/-! # Price of rerouting the neighbours of a blocked child -/

noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual SimpleGraph Paths.Graphic
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
  (q : Schedule R R.children) {H : Labels q.final.card} {J : Finset (Piece n)}
  {U V S W K : Piece n}

open Route RecursiveTSP.Pricing Paths.Search
variable {e : Label q.final.card} {l : Label q.final.card → Label n} {A : Piece n}
  {ok : Piece n → Prop} {w : Vec n} {G : Edges n}

def rate : ℝ := 0.2976
def toll : ℝ := 0.04945

theorem rate_pos : 0 < rate := by norm_num [rate]
theorem toll_pos : 0 < toll := by norm_num [toll]
theorem rate_toll : rate*Incidence.paperPolicy.f ≤ toll := by
  norm_num [rate,toll,Incidence.paperPolicy,Column.f]

structure Tariff {c x : Vec n} {d : Bands c x} (R : Region d) (w : Vec n) : Prop where
  high : ∀ i, c i ≤ w i
  low : ∀ i, w i ≤ c i + 2*toll*R.price

theorem bypass_sum (tree : q.OnTree H J l) (high : ∀ i, c i ≤ w i)
    {p t} (ne : p ≠ t) {a b : Label q.final.card} (ha : a ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U a = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    (∑ e ∈ q.restEdges H U, w (l e)) + w (l a) + w (l b) ≤ ∑ e ∈ H, w (l e) := by
  have sub : q.restEdges H U ⊆ H := filter_subset _ _
  have out : {a,b} ⊆ H \ q.restEdges H U := by
    rw [insert_subset_iff,singleton_subset_iff,mem_sdiff,mem_sdiff,q.rest_mem,q.rest_mem,ea,eb]
    simp [ha,hb]
  have diff : a ≠ b := by
    rintro rfl
    rw [ea] at eb
    rcases Sym2.eq_iff.mp eb with h|h
    · exact ne h.2
    exact ne (h.2.trans h.1)
  have h := sum_le_sum_of_subset_of_nonneg (f := fun e => w (l e)) out fun e he _ =>
    ((d.positive R.level).le.trans (tree.valid (mem_sdiff.mp he).1)).trans (high _)
  rw [sum_pair diff,sum_sdiff_eq_sub sub] at h
  linarith only [h]

namespace Bypass
variable {q} (z : q.Bypass H J U)

theorem paid (tree : q.OnTree H J l) (hw : Tariff R w) (ho : U ∈ q.ordinary)
    {p t} (ne : p ≠ t) {a b : Label q.final.card} (ha : a ∈ H) (hb : b ∈ H)
    (ea : Sym2.map q.U a = s(U,p)) (eb : Sym2.map q.U b = s(U,t)) :
    Charge w c x (z.kit l a) + 0.462*R.price ≤ ∑ e ∈ H, w (l e) := by
  have hu : U ∈ q.final := (mem_filter.mp (mem_filter.mp ho).1).1
  have hc := (mem_filter.mp ho).2.1
  have hs : 0 ≤ R.price := (d.positive R.level).le
  have ff : Rule.fee c x (rule q U (l a)) = c (l a)*q.loss U := by
    exact congrArg (c (l a) * ·) (q.all_fee hu)
  have fee := mul_le_mul_of_nonneg_left hc (hs.trans (tree.valid ha))
  have save := mul_le_mul_of_nonneg_right (tree.valid ha)
    (sub_nonneg.mpr Incidence.paperPolicy.theta_lt.le)
  have hj : (Column.mu:ℝ)+2*toll+Incidence.paperPolicy.θ+0.462 ≤ 2 := by
    norm_num [toll,Incidence.paperPolicy,Column.mu,Column.rho,Column.theta]
  have hit := mul_le_mul_of_nonneg_right hj hs
  rw [kit,Route.charge_eq,cost_add,cost_copies,show cost w {z.link} = w z.link from by simp [cost],
    Multiset.map_singleton,Multiset.sum_singleton,ff]
  linarith only [q.bypass_sum tree hw.high ne ha hb ea eb,z.price,hw.low z.link,fee,save,
    tree.valid hb,hw.high (l a),hw.high (l b),hit]

end Bypass

theorem blocked_option (hx : x ∈ subtourLP n) (hj : J ∈ q.cyclic) (tree : q.OnTree H J l)
    (hw : Tariff R w) (hp : 0 < q.prize H J U) (hodd : Odd (crossings U G)) :
    ∃ z : Kit n, q.BlockKit J G z ∧ Charge w c x z + 0.462*R.price ≤ ∑ e ∈ H, w (l e) := by
  obtain ⟨V,hV,_⟩ := q.positive_prize hx tree.member hp
  obtain ⟨_,ho,S,a,_⟩ := q.options_mem.mp hV
  obtain ⟨z⟩ := q.arrange hj tree a
  obtain ⟨b,hb,eb⟩ := OnTree.realizes (a.matched tree.connect)
  obtain ⟨p,ha,ea⟩ := OnTree.realizes (a.flip.matched tree.connect)
  exact ⟨_,z.valid tree a ho hodd ha ea,z.paid tree hw ho a.different ha hb ea eb⟩

end Reservations.Bands.Region.Schedule
