import CloudAwardEmpty
import Reservations.PaperPositiveUnrep
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Homogeneous slot acceptance at an unrepresented mark

A high opposite test saves a further 1/32. If there is no owner at
the top of the mark, all common exclusions are impossible.
-/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
set_option maxHeartbeats 2400000
set_option maxRecDepth 11000
set_option linter.unusedSectionVars false
open scoped Classical
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A} {j i k t : J} {b e : Bool}
    {d : A} {m : ℕ}

variable (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))
include H

theorem homogeneous_split (d : A) (E : Event J A) :
    μ (fun z => miss d z.x * ind (E z)) = cost μ none E - cost μ (some d) E / 2 := by
  rw [cost_none,cost_some H]
  simp only [sub_mul,one_mul,H.sub]
  ring

include g hb
theorem homogeneous_slot (b : Bool) (hd : Short D 6 d) (h : D.ZeroRow j d)
    (loss : μ (fun z => miss d z.x * ind (lost C j b z)) ≤ 3/16) :
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b))) := by
  have good : Good D (some d) := by
    intro a he
    obtain rfl := Option.some.inj he
    exact hd.mono (by decide)
  have ok : ValidAt D j (some d) := by
    intro a he
    obtain rfl := Option.some.inj he
    exact ⟨h.nz,h.diff _ le_rfl⟩
  have f := slot_id H g hb (narrow_none D).good (j:=j) (by simp [ValidAt]) b
  have u := slot_id H g hb good ok b
  rw [homogeneous_split H] at loss
  change 1/32 ≤ μ (fun z => miss d z.x * ind (pass C j b z))
  rw [homogeneous_split H]
  linarith only [f,u,loss]

theorem cheap_loss (b : Bool) (hu : ¬D.Represented (D.mark j)) (hm : D.Top m (D.mark j))
    (cheap : D.owner m = none ∨
      ∃ a ∈ C.δ.red j b, cost μ none (oppLoss C j a) ≤ 1/32) :
    cost μ none (lost C j b) ≤ 3/16 := by
  have split := loss_split H none (C.δ.red j b) (loss_parts hu)
  have cap : ((C.δ.red j b).card : ℝ) ≤ 2 := by exact_mod_cast C.δ.red_two j b
  rcases cheap with no|⟨a,ha,low⟩
  · have zero := bare_none H g hb hm hu no none
    have tot := opp_total H g hb (narrow_none D) hm hu _ (Subset.refl (C.δ.red j b))
    linarith only [split,zero,tot,cap]
  have bare := bare_price H g hb (residual_price H g hb) (narrow_none D) hm hu
  have hs := opp_total H g hb (narrow_none D) hm hu _ (erase_subset a (C.δ.red j b))
  have n : (((C.δ.red j b).erase a).card : ℝ) ≤ 1 := by
    have h := C.δ.red_two j b
    have u : ((C.δ.red j b).erase a).card ≤ 1 := by rw [card_erase_of_mem ha];omega
    exact_mod_cast u
  have eq := sum_erase_add (C.δ.red j b) (fun z => cost μ none (oppLoss C j z)) ha
  linarith only [split,bare,hs,n,eq,low]

theorem zero_cheap (b : Bool) (hd : Short D 6 d) (h : D.ZeroRow j d)
    (hu : ¬D.Represented (D.mark j)) (hm : D.Top m (D.mark j))
    (cheap : D.owner m = none ∨
      ∃ a ∈ C.δ.red j b, cost μ none (oppLoss C j a) ≤ 1/32) :
    1/32 ≤ μ (fun z => miss d z.x * ind (C.inSpan z (D.value j b))) := by
  apply homogeneous_slot H g hb b hd h
  rw [homogeneous_split H]
  exact (sub_le_self _ (div_nonneg (nonneg H _ _) (by norm_num))).trans
    (cheap_loss H g hb b hu hm cheap)

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.zero_cheap
