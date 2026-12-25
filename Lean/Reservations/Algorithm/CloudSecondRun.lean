import CloudSecondPolicy
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! The literal ascending fold exactly implements the pass on a triangular basis. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
set_option maxHeartbeats 1800000
set_option maxRecDepth 9500

open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}

variable {S : Finset I} {P v d : Bits} {x : Mask A} {s : J → Bool} {f : Policy}
    {ok : J → Bool → Finset I → Prop}

theorem runR_full (D : System I J A) (ok : J → Bool → Finset I → Prop)
    (x : Mask A) (s : J → Bool) (k : ℕ) (hk : D.n ≤ k) :
    D.runR ok x s k = D.runR ok x s D.n := by
  induction k,hk using Nat.le_induction with
  | base => rfl
  | succ k le ih =>
    have hn : D.owner k = none := by
      cases h : D.owner k with
      | none => rfl
      | some j => exact ((D.bound j).not_ge (le.trans ((D.owner_eq _ _).mp h).ge)).elim
    rw [D.runR_empty ok x s hn,ih]

namespace Reads
variable (h : Reads p D e B edge w r row own)
    (hc : D.Coordinates) (hb : ∀ i,D.Below D.n (D.raw i))
    (hx : ∀ i, eval p.1.1 v (row i).2.1 = true ↔ x (D.raw i) = 1)
    (hsd : ∀ j, d.contains (own j).1.1 = s j)
include h hc hb hx hsd

theorem policyRun_spec
    (hf : ∀ {P : Bits} {S : Finset I}, (∀ i, (row i).1 ∈ P ↔ i ∈ S) → Separated D S →
      ∀ j b, f p P (own j) b = true ↔ ok j b S)
    (k : ℕ) (i : I) : (row i).1 ∈ policyRun f p v d k ↔ i ∈ D.runR ok x s k := by
  induction k generalizing i with
  | zero => simp [policyRun,runR]
  | succ k ih =>
    have hs := separated_runR D ok x s k
    have accepts (j : J) : qualifies f ((p,v),d) (policyRun f p v d k) k (own j) = true ↔
        D.ht j = k ∧ (x (D.mark j) = 0 ∧ D.mark j ∉ pins D.raw (D.runR ok x s k) ∧
          ok j (s j) (D.runR ok x s k)) := by
      have ha : D.Below D.n (D.mark j) := below_sum (hb _) (hb _)
      simp only [qualifies,Bool.and_eq_true,Bool.not_eq_true',h.head_layer hb,h.inactive hx,
        hsd,hf ih hs,h.markWord_eq hb]
      rw [← Bool.not_eq_true,h.divides_iff hc hb ih hs ha]
      tauto
    have eq : policyRun f p v d (k+1) =
        addPins f ((p,v),d) (policyRun f p v d k) k := by
      simp only [policyRun,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [eq,addPins,List.mem_append,ih,runR_mem]
    apply or_congr_right
    simp only [List.mem_map,List.mem_filter,h.owners.mem_iff,List.mem_map,
      mem_toList,mem_univ,true_and]
    constructor
    · rintro ⟨_,⟨⟨j,rfl⟩,q⟩,he⟩
      rw [h.chosen hsd] at he
      exact ⟨j,((accepts _).mp q).1,((accepts _).mp q).2,h.unique he⟩
    rintro ⟨j,hk,hq,rfl⟩
    exact ⟨_,⟨⟨j,rfl⟩,(accepts j).mpr ⟨hk,hq⟩⟩,h.chosen hsd _⟩

theorem clearRun_spec (k : ℕ) (i : I) :
    (row i).1 ∈ clearRun p v d k ↔ i ∈ D.run x s k := by
  rw [D.run_eq_runR]
  exact h.policyRun_spec hc hb hx hsd (f:=clearPolicy)
    (fun hq hs => h.clearPolicy_eq hc hb hq hs) k i

theorem clearRun_final (i : I) :
    (row i).1 ∈ clearRun p v d p.1.1 ↔ i ∈ D.run x s D.n := by
  rw [h.clearRun_spec hc hb hx hsd,D.run_eq_runR,D.run_eq_runR,
    runR_full D _ x s p.1.1 (by rw [h.width]; omega)]

end Reads
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Reads.clearRun_final

