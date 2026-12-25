import Reservations.StageRead

/-!
# Exact conditional frequencies of donor and child events
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1400000

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J}

theorem Profile.atStage_state (p : D.Profile j) (b C pos : Bool) :
    state (p.atStage b C pos) = (if C then 2 else 1) ∧
    rightBit (p.atStage b C pos) = ((p.zero ^^ b) ^^ pos) := by
  cases C <;> simp [state,rightBit,atStage]

theorem type1_keys (k : ℕ) (h : identical k = true) (C s : Bool) :
    k ∈ ((entries .l100 (if C then 2 else 1) s).map Cell.key).toFinset ∧
    Signed.Table.multiplicity 100 k = 1 := by
  simp [identical] at h
  rcases h with ((rfl|rfl)|rfl)|rfl <;> cases C <;> cases s <;> decide

theorem type31_keys (k : ℕ) (h : k = 3343 ∨ k = 4333 ∨ k = 5565 ∨ k = 6555)
    (L : Layout) (hl : number L / 10 = 31) (C s : Bool) :
    k ∈ ((entries L (if C then 2 else 1) s).map Cell.key).toFinset ∧
    Signed.Table.multiplicity (number L) k = 1 := by
  cases L <;> norm_num [number] at hl
  all_goals
    rcases h with rfl|rfl|rfl|rfl <;> cases C <;> cases s <;> decide

def Profile.event (p : D.Profile j) (k : ℕ) (x : Mask A) (s : J → Bool) : ℝ :=
  ind ((p.item x s).key = k)

variable [Fintype J] (p : D.Profile j) (reg : D.Regular) (hh : D.Distinct)
include reg hh

theorem Profile.type1_freq (p : D.Profile j) (hl : number p.code = 100)
    (b C pos : Bool) (k : ℕ) (hk : identical k = true) :
    D.stageMean j b C pos (p.event k) = 1/32 := by
  have he : p.code = .l100 := by cases h : p.code <;> rw [h] at hl <;> first | rfl | contradiction
  obtain ⟨e,r⟩ := p.atStage_state b C pos
  have h := type1_keys k hk C ((p.zero ^^ b) ^^ pos)
  unfold event
  rw [p.stage_key reg hh b C pos k,hl,h.2]
  · norm_num [assignmentCount]
  · rw [Checked.keys,table,e,r,he]
    exact h.1

theorem Profile.type31_freq (p : D.Profile j) (hl : number p.code / 10 = 31)
    (b C pos : Bool) (k : ℕ) (hk : k = 3343 ∨ k = 4333 ∨ k = 5565 ∨ k = 6555) :
    D.stageMean j b C pos (p.event k) = 1/128 := by
  obtain ⟨e,r⟩ := p.atStage_state b C pos
  have h := type31_keys k hk p.code hl C ((p.zero ^^ b) ^^ pos)
  unfold event
  rw [p.stage_key reg hh b C pos k,h.2]
  · have hn : number p.code ≠ 0 := by omega
    have ho : ¬number p.code < 300 := by omega
    norm_num [assignmentCount,hn,ho]
  · rw [Checked.keys,table,e,r]
    exact h.1

def Profile.eligible (p : D.Profile j) (x : Mask A) (s : J → Bool) : ℝ :=
  ind (identical (p.item x s).key ≠ true)

theorem Profile.eligible_mean (p : D.Profile j) (hl : number p.code = 100) (b C pos : Bool) :
    D.stageMean j b C pos p.eligible = 7/8 := by
  have eq : p.eligible = fun x s => 1-(p.event 33 x s+p.event 44 x s+
      p.event 55 x s+p.event 66 x s) := by
    funext x s
    simp only [eligible,event,ind,identical]
    generalize (p.item x s).key = k
    by_cases e : k = 33
    · norm_num [e]
    by_cases f : k = 44
    · norm_num [f]
    by_cases g : k = 55
    · norm_num [g]
    by_cases h : k = 66 <;> norm_num [e,f,g,h]
  rw [eq,D.stage_sub,D.stage_add,D.stage_add,D.stage_add,p.stage_const reg hh]
  rw [p.type1_freq reg hh hl _ _ _ 33 (by decide),p.type1_freq reg hh hl _ _ _ 44 (by decide),
    p.type1_freq reg hh hl _ _ _ 55 (by decide),p.type1_freq reg hh hl _ _ _ 66 (by decide)]
  norm_num

end Reservations.Selection.System
#print axioms Reservations.Selection.System.Profile.type31_freq
#print axioms Reservations.Selection.System.Profile.eligible_mean
