import Reservations.ZeroNextRDoubleGrid
/-! # §13. Exact ordinary charge before the extra triples from double representations -/
noncomputable section
namespace Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
open Finset Parity Classical LocalBits DonorTickets DonorGeometry UpperPanel OneHigh OneLow
  RSingle SharedBits PartnerCharge
set_option maxHeartbeats 5200000
set_option maxRecDepth 25000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i : J} {b : Bool} {M : J → Menu (A:=A)}
    {p : D.SinglePair j} {q : D.SinglePair k} {B : RowPair D (row p)}
    {x : Mask A} {s : J → Bool}
    (reg : D.Regular) (hh : D.Distinct)
    (adj : Adj Z j k) (hp : Z j = .single p) (hq : Z k = .single q)
    (e : Edge p q i b)

variable {R : Type} (lt : D.ht p.i < D.ht B.u) (ht : D.ht B.u < D.ht p.k)
    (ne : B.t ≠ p.i) (up : Bool)
include lt ht ne reg
theorem panel_count [Fintype R] [DecidableEq R] {r : R → A}
    (fr : D.Fresh r) (lo : ∀ i, D.Below (D.ht B.u) (r i))
    (z : (R → F) → Bits) (d : (R → F) → F)
    (he : ∀ x, z (observe r x) = observe (OneLow.basis B) x)
    (hd : ∀ x, d (observe r x) = x (D.mark B.u))
    (c : ℕ) (n : 32768 / (2:ℝ)^(Fintype.card R+6) = c) :
    ticks D (panel B up) =
      ((c * ∑ w : Option R → F, ∑ s : Signs, grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℕ) : ℝ) := by
  let v := fun w : Option R → F => z (w ∘ some) 0
  let g := fun (w : Option R → F) s => (grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℝ)
  have f := D.adjoin_fresh fr (D.top B.u B.a) (D.bound _) lo
  have f' := D.adjoin_fresh f (D.top p.k p.c) (D.bound _) (by
    rintro (_|i)
    · exact value_below_of_lt _ ht
    exact fun l hl => lo i l (ht.le.trans hl))
  have h := D.oriented_table reg.complete f' (ids B) (injective lt ht ne)
    (tags B) (QSingle.liftCell v g)
  change _ = tally (QSingle.liftCell v g) / _ at h
  rw [QSingle.total_lift] at h
  simp only [Fintype.card_option,Fintype.card_fin,add_assoc] at h
  have eq : 32768 * (tally g / (2:ℝ)^(Fintype.card R+6)) =
      ((c * ∑ w : Option R → F, ∑ s : Signs, grid up (z (w ∘ some)) (d (w ∘ some)) (w none) s : ℕ) : ℝ) := by
    rw [←mul_div_assoc,mul_div_right_comm,n]
    simp only [tally,g,Nat.cast_mul,Nat.cast_sum]
    apply congrArg (fun t : ℝ => (c:ℝ) * t)
    refine sum_congr (by ext i; simp) fun w _ => ?_
    exact sum_congr (by ext i; simp) (fun _ _ => rfl)
  rw [←eq]
  erw [←h,ticks]
  apply congrArg (fun v : ℝ => 32768*v)
  apply congrArg D.mean
  funext x s

  let w := observe (adjoin (D.value B.u B.a) r) x
  change ind (panel B up x s) = if x (D.value p.k p.c) = v w then g w (OneHigh.read B s) else 0
  have hv : v w = x (D.value p.i p.b) := by
    change z (observe r x) 0 = _
    rw [he];rfl
  rw [hv]
  have hg : g w (OneHigh.read B s) =
      (grid up (observe (OneLow.basis B) x) (x (D.mark B.u)) (x (D.value B.u B.a))
        (OneHigh.read B s) : ℝ) := by
    change (grid up (z (observe r x)) (d (observe r x)) (x (D.value B.u B.a))
      (OneHigh.read B s) : ℝ) = _
    rw [he,hd]
  rw [hg]
  by_cases topbit : x (D.value p.k p.c) = x (D.value p.i p.b)
  · simp only [panel,ind,topbit,true_and,↓reduceIte]
    unfold grid
    split <;> split <;> simp
  simp [panel,ind,topbit]
  
include hh
theorem exact_count {r : HighExact.Form} (rel : fits B r) :
    ticks D (panel B up) = (tariff r up:ℝ) := by
  unfold fits at rel
  split at rel
  next er =>
    subst r
    have h : tariff .free up = RSingle.freeCount up := (RSingle.free up).symm
    rw [h]
    exact panel_count reg lt ht ne up rel (by
      rintro (_|i)
      · exact D.mark_lower _
      exact OneLow.basis_low B lt i)
      (fun v => v ∘ some) (fun v => v Option.none) (fun _ => rfl) (fun _ => rfl) 16 (by norm_num)
  next er =>
    rw [←dep r up er]
    have fr : D.Fresh (OneLow.basis B) := D.pair_fresh hh ne.symm _ _
    exact panel_count reg lt ht ne up fr (OneLow.basis_low B lt) id
      (lin (r.bits 0) (r.bits 1) (r.bits 2) (r.bits 3))
      (fun _ => rfl) (fun x => by rw [rel,OneLow.two_planes]) 32 (by norm_num)

end Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble
#print axioms Reservations.Selection.System.Transfer.FixedShares.PortLaw.RDouble.exact_count
