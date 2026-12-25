import Reservations.DonorAdvanceSkyPeer
import Reservations.DonorAdvanceSkyCell

/-! # §13. The remaining edge count is within the high-panel tariff -/
noncomputable section
namespace Reservations.Selection.System.Transfer.UpperPanel.Sky
open Finset Parity Classical LocalBits FixedShares FixedShares.PortLaw
  DonorTickets DonorGeometry SharedBits PartnerCharge
open Cover.CycleTree (Represents)
set_option maxHeartbeats 6500000
set_option maxRecDepth 18500
set_option linter.unusedSectionVars false
variable {I J A V : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {j k i : J} {b : Bool} {Z : D.Family}
    {p : D.SinglePair j} {q : D.SinglePair k} {x : Mask A} {s : J → Bool}
    {P : ResidualPair D (row q)} {t : Option Shape} {raw : J → ℕ}
    (reg : D.Regular) (hh : D.Distinct)

theorem cert_swap (t : Option Shape) : certifiedAt (flipped t) = certifiedAt t := by
  cases t with
  | none => rfl
  | some u => cases u <;> rfl

theorem swap_accepted : ∀ cert : Bool, ∀ u c h k d : F, ∀ p a w b g : Bool,
    accepted cert false true u c k c h d p a (!w) g b =
      accepted cert false true u c h c k d p a w b g := by
  decide +kernel

theorem turn_request {v : A} (a : request Z P.swap (flipped t) v x s) :
    request Z P t v x s := by
  obtain ⟨h,act,no,off,live,req⟩ := a
  change x (D.mark P.k) = 0 at live
  have back : P.swap.swap = P := by cases P; simp [ResidualPair.swap]
  refine ⟨?_,act,no,off,live,?_⟩
  · obtain ⟨u,m,y⟩ := (seen ..).mp h
    refine (seen ..).mpr ⟨u,m,?_⟩
    have eq : x (D.value P.t P.e) = x (D.value P.z P.f) := by
      rw [P.owner,map_add] at live
      exact add_right_cancel (live.trans (double_zero _).symm)
    simp only [occurs,ResidualPair.swap,←D.mark_partner P.k P.d,map_add,
      live,add_zero,eq,cert_swap] at y ⊢
    erw [flip_flag,swap_accepted] at y
    exact y
  rcases req with up|d|d
  · left
    have z : x (D.value P.k (!P.d)) = 0 := up.1
    rw [←D.mark_partner,map_add,live,add_zero] at z
    exact ⟨z,up.2⟩
  · exact .inr (.inr d)
  rw [back] at d
  exact .inr (.inl d)

include reg hh
theorem balance {up : Bool} (a : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b) (g : Good q) (fit : Fits P t) (pos : At P p i b up) :
    edgeCount Z j k ≤ (fee t up : ℝ) +
      (ticks D (toll Z p q i b) + ticks D (request Z P t (singletonRow D k j))) := by
  have lim : ticks D (inc P t up 0) + ticks D (inc P t up 1) ≤ (fee t up : ℝ) := by
    apply le_trans _ (Nat.cast_le.mpr (fee_check t (not_fu g fit) up))
    rw [Nat.cast_add]
    exact add_le_add
      (count reg hh g fit (charge (certifiedAt t) up 0) (fun _ => 0))
      (count reg hh g fit (charge (certifiedAt t) up 1) (fun _ => 1))
  rw [edgeCount_ticks hh a e.slot]
  apply le_trans _ (add_le_add_left lim _)
  unfold ticks
  rw [←mul_add,←mul_add,←mul_add,←D.mean_add,←D.mean_add,←D.mean_add]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases ev : live Z j k i b x s
  swap
  · rw [ind_zeroP ev]
    exact add_nonneg (add_nonneg (ind_nonneg _) (ind_nonneg _))
      (add_nonneg (ind_nonneg _) (ind_nonneg _))
  rw [ind_oneP ev]
  by_cases z : toll Z p q i b x s
  · rw [ind_oneP z]
    exact le_add_of_nonneg_of_le (add_nonneg (ind_nonneg _) (ind_nonneg _))
      (le_add_of_nonneg_right (ind_nonneg _))
  by_cases h : paid P t x s
  · rw [ind_oneP (asked a hp e pos ev h)]
    exact le_add_of_nonneg_of_le (add_nonneg (ind_nonneg _) (ind_nonneg _))
      (le_add_of_nonneg_left (ind_nonneg _))
  apply le_add_of_le_of_nonneg _ (add_nonneg (ind_nonneg _) (ind_nonneg _))
  have u := due hp hq e pos ev z h
  rcases binary (x (D.value q.i q.b)) with y|y <;> rw [y] at u <;> rw [ind_oneP u]
  · exact le_add_of_nonneg_right (ind_nonneg _)
  exact le_add_of_nonneg_left (ind_nonneg _)

end Reservations.Selection.System.Transfer.UpperPanel.Sky
#print axioms Reservations.Selection.System.Transfer.UpperPanel.Sky.balance
