import CloudSecondMeanMask
import CloudAwardBase
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! At time zero every observable of the mask and designation coins alone
has its old product expectation. No independence of later span events
is used in this transfer. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2200000
set_option maxRecDepth 10500
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {n : ℕ}
    {f : Mask A → (J → Bool) → ℝ}

theorem local_read {L : List (Test J A)} (hv : ∀ t ∈ L, Valid D 0 t)
    {u v : Outcome J A} (h : ∀ t ∈ L, C.read u t = C.read v t)
    (g : J → Bool → Bool) :
    ∀ t ∈ L, C.read {u with s := fun j => g j (u.s j)} t =
      C.read {v with s := fun j => g j (v.s j)} t := by
  intro t ht
  specialize h t ht
  cases t with
  | span a =>
    rw [Bool.eq_iff_iff]
    simp only [Source.read,decide_eq_true_eq]
    exact C.span_eq (Nat.zero_le _) (hv _ ht).2 (by simp) (by simp) (by simp)
  | bit j => exact congrArg (g j) h
  | _ => exact h

theorem Knows.designations (hf : Knows C 0 n (fun z => f z.x z.s))
    (g : J → Bool → Bool) : Knows C 0 n (fun z => f z.x (fun j => g j (z.s j))) := by
  obtain ⟨L,hl,hv,e⟩ := hf
  exact ⟨L,hl,hv,fun _ _ h => e _ _ (local_read hv h g)⟩

theorem Knows.designation_sum (hf : Knows C 0 n (fun z => f z.x z.s)) :
    Knows C 0 n (fun z => ∑ s, f z.x s) := by
  obtain ⟨L,hl,hv,e⟩ := hf
  exact ⟨L,hl,hv,fun _ _ h => sum_congr rfl (fun s _ => e _ _ (local_read hv h (fun j _ => s j)))⟩

namespace FairLaw
variable (H : FairLaw C μ)
include H

theorem translate (hf : Knows C 0 n (fun z => f z.x z.s)) (hn : n ≤ lengthLimit)
    (w : J → Bool) :
    μ (fun z => f z.x (fun j => w j ^^ z.s j)) = μ (fun z => f z.x z.s) := by
  let twist := fun (u : Finset J) j b => if j ∈ u then w j ^^ b else b
  have eq (u : Finset J) : μ (fun z => f z.x (fun j => twist u j (z.s j))) = μ (fun z => f z.x z.s) := by
    induction u using Finset.induction with
    | empty => simp [twist]
    | @insert j u hj ih =>
      rw [←ih]
      cases h : w j with
      | false =>
        refine congrArg μ (funext fun z => congrArg (f z.x) (funext fun i => ?_))
        by_cases e : i = j
        · simp [e,twist,h]
        simp [twist,e]
      | true =>
        rw [H.coin_flip (j:=j) ((hf.designations (twist u)).mono (Nat.zero_le _) le_rfl) hn]
        refine congrArg μ (funext fun z => congrArg (f z.x) (funext fun i => ?_))
        by_cases e : i = j
        · simp [e,twist,h,hj,Selection.flip]
        simp [twist,e,Selection.flip]
  simpa [twist] using eq univ

theorem local_mean (g : D.Regular) (hb : ∀ i, D.Below D.n (D.raw i))
    (hf : Knows C 0 n (fun z => f z.x z.s)) (hn : n ≤ lengthLimit) :
    μ (fun z => f z.x z.s) = D.E 0 (fun x => ∑ s, f x s) / samples J := by
  have h := H.sum univ (fun (w : J → Bool) z => f z.x (fun j => w j ^^ z.s j))
  have e (z : Outcome J A) :
      ∑ w : J → Bool, f z.x (fun j => w j ^^ z.s j) = ∑ s, f z.x s := by
    let σ := fun (w : J → Bool) j => w j ^^ z.s j
    have inv : Function.Involutive σ := by
      intro y
      funext i
      simp [σ]
    exact Equiv.sum_comp inv.toPerm (f z.x)
  simp only [H.translate hf hn,e,sum_const,card_univ,nsmul_eq_mul] at h
  rw [←H.mask_eq g hb (f:=fun x => ∑ s, f x s) hf.designation_sum hn]
  exact (eq_div_iff samples_pos.ne').mpr ((mul_comm _ _).trans h.symm)
end FairLaw
end Reservations.Paper.Fair.Search.Select
#print axioms Reservations.Paper.Fair.Search.Select.FairLaw.local_mean
