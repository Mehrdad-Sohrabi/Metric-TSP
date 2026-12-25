import Reservations.SoftTodayRate
import Reservations.SoftTodayLaw

/-!
# Witness disagreement probabilities

For an adjacency, the probability that both ends are chosen may be at most
H. On the hard edges H is zero. For each soft edge H is the LP discount per
unit of mass, divided by the maximum normalized cost. Triangle coverage
suffices for consistency on every three bits.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon
set_option maxHeartbeats 2500000
variable {V : Type} [DecidableEq V] {W : Finset V} {G : V → V → Prop}

structure Rates (W : Finset V) (G : V → V → Prop) where
  x : V → ℝ
  H : V → V → ℝ
  range : ∀ a, 1/5 ≤ x a ∧ x a ≤ 2/5
  sym : ∀ {a b}, G a b → G b a
  loop : ∀ a, ¬ G a a
  nn : ∀ a ∈ W, ∀ b ∈ W, G a b → 0 ≤ H a b
  fee : ∀ a ∈ W, ∀ b ∈ W, G a b → H a b = H b a
  triangle : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, G a b → G a c → G b c →
    x a+x b+x c ≤ 1 + (H a b + H a c + H b c)

namespace Rates
variable (p : Rates W G)

def distance (a b : V) := if a = b then 0 else
  if a ∈ W ∧ b ∈ W ∧ G a b then max (2/5) (p.x a+p.x b-2*p.H a b) else 2/5

theorem bounds (a b : V) (ne : a ≠ b) :
    2/5 ≤ p.distance a b ∧ p.distance a b ≤ p.x a + p.x b ∧ p.distance a b ≤ 4/5 := by
  have ha := p.range a
  have hb := p.range b
  rw [distance,ite_eq_right ne]
  split
  next h =>
    have hh := p.nn _ h.1 _ h.2.1 h.2.2
    exact ⟨le_max_left _ _,max_le (by linarith) (by linarith),max_le (by norm_num) (by linarith)⟩
  exact ⟨le_rfl,by linarith,by norm_num⟩

theorem large {a b : V} (ne : a ≠ b) (h : 2/5 < p.distance a b) :
    (a ∈ W ∧ b ∈ W ∧ G a b) ∧ p.distance a b = p.x a+p.x b-2*p.H a b := by
  rw [distance,ite_eq_right ne] at h ⊢
  split_ifs at h ⊢
  · exact ⟨by assumption,max_eq_right ((lt_max_iff.mp h).resolve_left (lt_irrefl _)).le⟩
  exact (lt_irrefl _ h).elim

theorem metric : MetricBits p.x p.distance := by
  constructor
  · intro a b
    by_cases he : a = b
    · subst b; rfl
    rw [distance,distance,ite_eq_right he,ite_eq_right (Ne.symm he)]
    by_cases h : a ∈ W ∧ b ∈ W ∧ G a b
    · rw [ite_eq_left h,ite_eq_left ⟨h.2.1,h.1,p.sym h.2.2⟩,p.fee _ h.1 _ h.2.1 h.2.2,add_comm]
    rw [ite_eq_right h,ite_eq_right (fun h' => h ⟨h'.2.1,h'.1,p.sym h'.2.2⟩)]
  · intro a b ne
    obtain ⟨h₁,h₂,h₃⟩ := p.bounds _ _ ne
    have ha := p.range a
    have hb := p.range b
    exact ⟨by linarith,by linarith,h₂,by linarith⟩
  · intro a b c ab ac bc
    have h₁ := p.bounds _ _ ab
    have h₂ := p.bounds _ _ ac
    have h₃ := p.bounds _ _ bc
    refine ⟨by linarith,by linarith,by linarith,?_⟩
    rcases le_or_gt (p.distance a b) (2/5) with h|h
    · linarith
    rcases le_or_gt (p.distance a c) (2/5) with h'|h'
    · linarith
    rcases le_or_gt (p.distance b c) (2/5) with h''|h''
    · linarith
    obtain ⟨⟨ha,hb,hab⟩,hA⟩ := p.large ab h
    obtain ⟨⟨_,hc,hac⟩,hB⟩ := p.large ac h'
    obtain ⟨⟨_,_,hbc⟩,hD⟩ := p.large bc h''
    rw [hA,hB,hD]
    linarith only [p.triangle _ ha _ hb _ hc hab hac hbc]
  · intro a
    have hp := p.range a
    constructor <;> linarith
  · intro a
    rw [distance,ite_eq_left rfl]

theorem bound {a b : V} (ha : a ∈ W) (hb : b ∈ W) (he : G a b) :
    (p.x a + p.x b - p.distance a b)/2 ≤ p.H a b := by
  have ne : a ≠ b := by rintro rfl; exact p.loop _ he
  rw [distance,ite_eq_right ne,ite_eq_left ⟨ha,hb,he⟩]
  linarith only [le_max_right ((2:ℝ)/5) (p.x a + p.x b - 2*p.H a b)]

end Rates
end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.Rates.metric
