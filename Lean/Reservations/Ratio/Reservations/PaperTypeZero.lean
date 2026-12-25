import Reservations.PaperBridge
import Reservations.PaperExposure

/-!
# The type zero joint price in §13

If a mark collapses, a translate by the slot chosen at its top has
already collapsed below that top. Both designations therefore incur the
agreement test, while at most one of them can collapse the mark.
This gives a nonnegative joint gain for *each* later designation.
-/
noncomputable section
namespace Reservations.Selection.System
open Finset Parity TSPGap Classical
set_option maxHeartbeats 1050000
variable {I J A : Type} [AddCommGroup A] [Module F A] (D : System I J A)

def ZeroTests (T : PaperTests J A) : Prop :=
  ∀ i j, ¬D.Represented (D.mark j) → D.Top (D.ht i) (D.mark j) →
    ∀ c, ({D.mark j + D.value i c} : Finset A) ∈ T.excl j

theorem type0_excluded (T : PaperTests J A) (tests : D.ZeroTests T)
    (x : Mask A) (s : J → Bool) {i j : J} (hu : ¬D.Represented (D.mark j))
    (ht : D.Top (D.ht i) (D.mark j)) (b : Bool) :
    ind (D.FallsR (D.paperRule T) x s (D.mark j)) +
      ind (D.FallsR (D.paperRule T) x (flip i s) (D.mark j)) ≤
      ind (D.ExclAt (D.paperRule T) x s j b) := by
  have hij := D.lower_top ht (D.mark_lower j)
  have rule : (∃ c, D.mark j + D.value i c ∈ D.LR (D.paperRule T) x s (D.ht i)) →
      D.ExclAt (D.paperRule T) x s j b := by
    rintro ⟨c,hc⟩
    right
    intro ok
    apply ok.1 _ (tests i j hu ht c)
    rw [Finset.coe_singleton,Set.singleton_subset_iff]
    exact D.LR_mono _ x s hij.le hc
  by_cases h : D.ExclAt (D.paperRule T) x s j b
  · refine (D.pair_capR _ x s i ht).trans (ind_imp fun _ => h)
  have h1 : ¬D.FallsR (D.paperRule T) x s (D.mark j) := by
    rw [D.entryR _ x s i ht]
    exact fun eq => h (rule ⟨_,eq.2⟩)
  have h2 : ¬D.FallsR (D.paperRule T) x (flip i s) (D.mark j) := by
    rw [D.entryR _ x _ i ht]
    intro eq
    apply h
    apply rule
    refine ⟨flip i s i,?_⟩
    have e := eq.2
    simp only [LR,D.flip_runR] at e
    exact e
  simp [ind,h1,h2,h]

variable [Fintype J]

theorem type0_gain (hh : D.Distinct) (complete : D.Coordinates)
    (T : PaperTests J A) (tests : D.ZeroTests T) {j : J}
    (hu : ¬D.Represented (D.mark j)) (b : Bool) :
    0 ≤ D.gainRb (D.paperRule T) j b := by
  obtain ⟨k,hk⟩ := complete _ (hh.nz j)
  have claim (x : Mask A) : 2*D.massR (D.paperRule T) x (D.mark j) ≤
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b) := by
    cases ho : D.owner k with
    | none =>
      rw [D.massR_zero_of_unowned _ hk ho,mul_zero]
      exact sum_nonneg fun _ _ => ind_nonneg _
    | some i =>
      obtain rfl := (D.owner_eq _ _).mp ho
      rw [D.mass_pairR _ x _ i]
      exact sum_le_sum fun s _ => D.type0_excluded T tests x s hu hk b
  have he : D.E 0 (fun x => 2*(miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j))) ≤
      D.E 0 (fun x => miss (D.mark j) x *
      ∑ s : J → Bool, ind (D.ExclAt (D.paperRule T) x s j b)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (claim x) (miss_bounds _ x).1
  rw [D.E_mul] at he
  rw [gainRb,D.picked_exclR _ hh complete,collapseR,lossR]
  have hS := samples_pos (J := J)
  field_simp
  linarith only [he]

end Reservations.Selection.System
