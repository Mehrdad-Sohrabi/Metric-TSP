import CloudSecondJobs
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! One split and reduction gives the exact refresh on all valid local observations. -/
noncomputable section
namespace Reservations.Paper.Fair.Search
open Finset Selection Selection.System TSPGap Parity DirectedLP SignedJoin
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 10000
set_option linter.unusedSectionVars false

namespace Select


theorem branch_total (a : Job) (L : Pool) (g : Seed → ℝ) :
    total (branch a L) g =
    (copies a false:ℝ) * total L (fun s => g (operate a false s)) +
    (copies a true:ℝ) * total L (fun s => g (operate a true s)) := by
  induction L with
  | nil => simp [total,branch]
  | cons s L ih =>
    simp only [branch,total,List.flatMap_cons,duplicate,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,Nat.cast_mul] at ih ⊢
    rw [ih]
    ring

theorem branch_mass (a : Job) (L : Pool) :
    mass (branch a L) = ((copies a false:ℝ) + (copies a true:ℝ)) * mass L := by
  have h := branch_total a L (fun _ => 1)
  simpa only [total_const,mul_one,add_mul] using h

theorem branch_pos (a : Job) {L : Pool} (hm : 0 < mass L) : 0 < mass (branch a L) := by
  rw [branch_mass]
  refine mul_pos ?_ hm
  unfold copies
  split_ifs <;> norm_num

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] [Fintype I] {X E : Type} [Fintype X] [Fintype E]
    {G : MGraph X E} {edge : E ↪ I} {n m l : ℕ} {B : Layout G n l}
    {e : J ≃ Fin m} {p : Book} {w : I → ℝ} {r : J → ℝ}
    {row : I → Row} {own : J → Owner}
    {π : Reduction} {C : Source D} {f : Compression} {L : Pool}

structure Translates (D : System I J A) (own : J → Owner) (a : Job) (u : Pulse J) : Prop where
  move : ∀ b s, unpack D own (operate a b s) = u.move D b (unpack D own s)
  ratio : ∀ x y : ℝ, ((copies a false:ℝ) * x + (copies a true:ℝ) * y) /
      ((copies a false:ℝ) + (copies a true:ℝ)) = blend u x y

theorem translates_mask (k : ℕ) (hk : k < D.n) :
    Translates D own (maskJob k) (.mask k) := by
  refine ⟨job_mask k hk,?_⟩
  intro x y
  norm_num [maskJob,copies,blend]

theorem translates_flag (h : Reads p D e B edge w r row own) (j : J) (d : Bool) :
    Translates D own (flagJob (own j).1.1 d) (.flag j d) := by
  refine ⟨job_flag h j d,?_⟩
  intro x y
  norm_num [flagJob,copies,blend]

theorem translates_coin (h : Reads p D e B edge w r row own) (j : J) :
    Translates D own (coinJob (own j).1.1) (.coin j) := by
  refine ⟨job_coin h j,?_⟩
  intro x y
  norm_num [coinJob,copies,blend]

theorem branch_mean {a : Job} {u : Pulse J} (ht : Translates D own a u) (g : Price J A) :
    distribution D own (branch a L) g = refresh D u (distribution D own L) g := by
  simp only [distribution,mean,branch_total,branch_mass,ht.move,refresh,pull,← ht.ratio]
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,div_div, mul_comm (mass L)]

theorem advance (h : Reads p D e B edge w r row own) (hc : D.Coordinates)
    (hb : ∀ i, D.Below D.n (D.raw i)) (hπ : Reflects π D own C.δ) (hf : CompressionExact f)
    (hm : 0 < mass L) {a : Job} {u : Pulse J} (ht : Translates D own a u) :
    0 < mass (process f p π (catalog p) L a) ∧
      Advances C u (distribution D own L)
        (distribution D own (process f p π (catalog p) L a)) := by
  have hb' := branch_pos a hm
  refine ⟨(compression_shares hf p π (catalog p) _ hb').1,?_⟩
  intro g hg
  exact (compact h hc hb hπ hf hb' hg).trans (branch_mean ht g)

end Select
end Reservations.Paper.Fair.Search
#print axioms Reservations.Paper.Fair.Search.Select.advance
