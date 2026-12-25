import Reservations.TransferCategory

/-!
# Free lower-panel payments before adding the upper source

The lower donor is unrestricted. Keep the table contribution separate
from the clipped sum to add a further payment when the upper donor pays.
The conditional law follows TransferLower's independent-row calculation.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 2000000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]

theorem meanC_free_table (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    {j : J} (q : D.SinglePair j) (hpc : ¬ D.pairedChild j) (G : FreeRead (Z q.i))
    (hcode : number (Z q.i).code ≠ 0)
    {m : ℕ} (top : D.Top m (D.mark q.k)) (hm : D.ht q.i < m)
    (b C : Bool) :
    lowC (Z q.i).code / 32 ≤ D.stageMean j b C (!C)
      (fun x s => (Profile.single q).event 55 x s *
        tableSource (Z q.i).code ((Z q.i).read x s)) := by
  have e3 : D.ht q.i < D.ht q.k := q.earlier
  have e4 : D.ht q.k < D.ht j := q.below
  have nm : m < D.n := by
    by_contra h
    push Not at h
    have h0 := D.mark_below q.k m h
    rw [top.2] at h0
    exact one_ne_zero h0
  have fresh : D.Fresh (Sum.elim G.rows ![D.mark q.k, D.value q.k q.c, D.value j b]) := by
    apply D.fresh_sum3 G.fresh top (D.top q.k q.c) (D.top j b) nm (D.bound q.k) (D.bound j)
      (G.low m hm) (G.low _ e3) (G.low _ (e3.trans e4))
    · intro l hl
      exact D.mark_lower q.k l hl
    · intro l hl
      exact D.mark_lower q.k l (by omega)
    · intro l hl
      exact (D.top q.k q.c).1 l (by omega)
  have inj : Function.Injective (Sum.elim G.coins ![q.k, j]) := by
    intro a c hac
    rcases a with a | a <;> rcases c with c | c
    · exact congrArg Sum.inl (G.coin_inj hac)
    · have h1 := G.coin_le a
      have h2 := congrArg D.ht hac
      fin_cases c <;> simp at h2 <;> omega
    · have h1 := G.coin_le c
      have h2 := congrArg D.ht hac
      fin_cases a <;> simp at h2 <;> omega
    · have h2 := congrArg D.ht hac
      fin_cases a <;> fin_cases c <;> simp at h2 ⊢ <;> omega
  set σ : Data := ((0:F), (0:F), (Z q.i).zero != q.b)
  let T : Draw J A := fun x s => tableSource (Z q.i).code ((Z q.i).read x s)
  let lowerG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then tableSource (Z q.i).code (G.rd v t) else 0
  let indG : (G.R → F) → (G.U → Bool) → ℝ := fun v t =>
    if (encode (G.rd v t)).1 = σ then 1 else 0
  have lowerObs : ∀ x s, (if (Z q.i).addr x s = σ then T x s else 0) =
      lowerG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [T, lowerG, Profile.addr, G.read_eq]
  have indObs : ∀ x s, (if (Z q.i).addr x s = σ then (1:ℝ) else 0) =
      indG (observe G.rows x) (s ∘ G.coins) := by
    intro x s
    simp only [indG, Profile.addr, G.read_eq]
  have hmean : D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s) =
      8 * (D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) *
        D.mean (fun x s => ownerFun q b C
          (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))) := by
    unfold stageMean
    rw [show (fun x s => D.stage j b C (!C) x s * ((Profile.single q).event 55 x s * T x s)) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          rw [stage_e55_gen q (Z q.i) b C T x s, ownerPart_observe, mul_comm, lowerObs]]
    rw [D.mean_mul_sum reg.complete fresh inj]
  have hown : D.mean (fun x s => ownerFun q b C
      (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j])) = 1/32 := by
    have freq := (Profile.single q).type1_freq reg hh (code_single q hpc) b C (!C) 55 (by decide)
    unfold stageMean at freq
    rw [show (fun x s => D.stage j b C (!C) x s * (Profile.single q).event 55 x s) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins) *
          ownerFun q b C (observe ![D.mark q.k, D.value q.k q.c, D.value j b] x) (s ∘ ![q.k, j]))
        from funext fun x => funext fun s => by
          have h := stage_e55_gen q (Z q.i) b C (fun _ _ => 1) x s
          simp only [mul_one] at h
          rw [h, ownerPart_observe, mul_comm, indObs]] at freq
    rw [D.mean_mul_sum reg.complete fresh inj] at freq
    have hind := (Z q.i).mean_addr reg hh σ
    rw [show (fun x s => if (Z q.i).addr x s = σ then (1:ℝ) else 0) =
        (fun x s => indG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => indObs x s] at hind
    rw [hind] at freq
    linarith
  have hlow' : lowC (Z q.i).code / 8 ≤
      D.mean (fun x s => lowerG (observe G.rows x) (s ∘ G.coins)) := by
    have u := (Z q.i).unrestricted_C reg hh hcode ((Z q.i).zero != q.b)
    rw [show (fun x s => if (Z q.i).addr x s = ((0:F), (0:F), (Z q.i).zero != q.b) then
          tableSource (Z q.i).code ((Z q.i).read x s) else 0) =
        (fun x s => lowerG (observe G.rows x) (s ∘ G.coins))
        from funext fun x => funext fun s => lowerObs x s] at u
    linarith
  change _ ≤ D.stageMean j b C (!C) (fun x s => (Profile.single q).event 55 x s * T x s)
  rw [hmean, hown]
  linarith

theorem event_lower_table (Z : D.Family) (w : OwnerPlan Z) {j : J}
    (q : D.SinglePair j) (x : Mask A) (s : J → Bool)
    (act : ((Profile.single q).item x s).key = 55) :
    tableSource (Z q.i).code ((Z q.i).read x s) ≤ w.src j q.i q.b x s := by
  obtain ⟨lo,_,hs⟩ := symbol_five.mp ((key55_iff q x s).mp act).1
  have ji := q.earlier.trans q.below
  have blind : (Z q.i).read x (flip j s) = (Z q.i).read x s := by
    apply (readable_read (Z q.i)).2
    intro t ht
    have ne : t ≠ j := by intro eq; rw [eq] at ht; omega
    simp only [flip,ne,↓reduceIte]
  exact src_ge_table_all Z w (D.ht_ne ji) lo hs blind
    (w.floor_nonneg _ _ _ _) (w.floor_nonneg _ _ _ _)

theorem jc_table_baseline (Z : D.Family) (w : OwnerPlan Z) {j : J}
    (q : D.SinglePair j) (x : Mask A) (s : J → Bool) :
    (Profile.single q).event 55 x s * tableSource (Z q.i).code ((Z q.i).read x s) ≤
      panelExcess (Profile.single q) 55 (w.src j q.k q.c) (w.src j q.i q.b) x s := by
  by_cases he : ((Profile.single q).item x s).key = 55
  · apply mul_le_mul_of_nonneg_left _ (ind_nonneg _)
    exact le_min (tableSource_range _ _).2
      ((event_lower_table Z w q x s he).trans (le_add_of_nonneg_left (w.src_range _ _ _ _ _).1))
  simp [panelExcess,Profile.event,ind,he]

/-- Exchange both lower-panel witness signs. -/
def orbit_sum {k : J} (p : D.SinglePair k) (f : Draw J A) : Draw J A :=
  fun x s => f x s + f x (flip p.i s) + f x (flip p.k s) + f x (flip p.i (flip p.k s))

theorem orbit_stage {j k : J} (p : D.SinglePair k) (hj : D.ht k < D.ht j)
    (b C d : Bool) (f : Draw J A) :
    D.stageMean j b C d (orbit_sum p f) = 4 * D.stageMean j b C d f := by
  have ik := (D.ht_ne (p.earlier.trans (p.below.trans hj))).symm
  have kk := (D.ht_ne (p.below.trans hj)).symm
  unfold orbit_sum
  rw [D.stage_add,D.stage_add,D.stage_add,stage_flip kk b C d (fun x s => f x (flip p.i s)),
    stage_flip ik b C d f, stage_flip kk b C d f]
  ring

theorem jc_flip {j : J} (q : D.SinglePair j) {t : J} (ht : D.ht t < D.ht q.i)
    (x : Mask A) (s : J → Bool) (a : ((Profile.single q).item x s).key = 55) :
    ((Profile.single q).item x (flip t s)).key = 55 := by
  apply (key55_iff q x _).mpr
  simpa only [symbol,flip,D.ht_ne ht,D.ht_ne (ht.trans q.earlier),↓reduceIte] using
    (key55_iff q x s).mp a

end Reservations.Selection.System.Transfer
