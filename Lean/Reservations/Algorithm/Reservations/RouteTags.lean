import Reservations.RouteCollection
import Reservations.RouteLeaders

/-! # Charging endpoint marks on the kept edges only -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

abbrev Mark (n : ℕ) := Fin n → ℝ

namespace Mark
variable {m : Mark n} {v : Fin n}

def load (m : Mark n) (e : Label n) (v : Fin n) := if v ∈ e then m v else 0

def amount (m : Mark n) (e : Label n) := ∑ v, load m e v

def adjust (c : Vec n) (m : Mark n) (e : Label n) := c e + amount m e

def received (m : Mark n) (G : Edges n) (v : Fin n) := (G.map (fun e => load m e v)).sum

theorem load_nn (h : ∀ v, 0 ≤ m v) (e : Label n) (v : Fin n) : 0 ≤ load m e v :=
  ite_nonneg (h _) le_rfl

theorem received_nn (h : ∀ v, 0 ≤ m v) (G : Edges n) (v : Fin n) : 0 ≤ received m G v := by
  apply Multiset.sum_nonneg
  intro a ha
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
  exact load_nn h i v

theorem receive (h : ∀ v, 0 ≤ m v) (he : e ∈ G) (hv : v ∈ e) : m v ≤ received m G v := by
  refine Multiset.single_le_sum ?_ _ (Multiset.mem_map.mpr ⟨e,he,ite_eq_left hv⟩)
  intro a ha
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp ha
  exact load_nn h _ v

theorem amount_nn (h : ∀ v, 0 ≤ m v) (e : Label n) : 0 ≤ amount m e :=
  sum_nonneg fun _ _ => load_nn h e _

theorem ends (e : Label n) (m : Mark n) : amount m e = ∑ v ∈ e.toFinset, m v := by
  have eq : univ.filter (fun v => v ∈ e) = e.toFinset := by ext; simp
  rw [amount,← eq,sum_filter]
  rfl

theorem ends_card (e : Label n) : e.toFinset.card ≤ 2 := by
  induction e using Sym2.ind with
  | _ u v =>
    rw [Sym2.toFinset_mk_eq]
    exact card_le_two

theorem amount_le {t : ℝ} (hn : 0 ≤ t) (h : ∀ v, m v ≤ t) (e : Label n) :
    amount m e ≤ 2*t := by
  rw [ends]
  refine (sum_le_sum (fun i (_ : i ∈ e.toFinset) => h i)).trans ?_
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ends_card e) hn

theorem tariff (h : ∀ v, 0 ≤ m v) (ht : ∀ v, m v ≤ toll*R.price) : Tariff R (adjust c m) := by
  refine ⟨fun i => le_add_of_nonneg_right (amount_nn h i),fun i => add_le_add le_rfl ?_⟩
  rw [mul_assoc]
  exact amount_le (mul_nonneg toll_pos.le (d.positive R.level).le) ht i

theorem cost_eq (m : Mark n) (c : Vec n) (G : Edges n) :
    cost (adjust c m) G = cost c G + ∑ v, received m G v := by
  unfold cost adjust amount received
  rw [Multiset.sum_map_add,Multiset.sum_map_sum]

theorem charge (m : Mark n) (c x : Vec n) (a : Kit n) :
    Charge (adjust c m) c x a = Charge c c x a + ∑ v, received m a.1 v := by
  rw [Route.charge_eq,Route.charge_eq,cost_eq]
  ring

end Mark

end Reservations.Bands
