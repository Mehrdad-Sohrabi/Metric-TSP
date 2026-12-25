import Reservations.PaperGainUnion

/-!
# Homogeneous estimates as finite families of terms

`HomEstP` (PaperClaim3.lean) keys its coefficients by the finite set of vectors of a product, so
two terms with the same set must be merged. Here a homogeneous estimate is a finite family of
terms `coef t · ∏_{v ∈ vecs t} miss v`, with `vecs t` a **list** (duplicates are harmless, since
`miss v` is idempotent). This is closed under sums (`add`), nonnegative scaling (`smul`) and
multiplication by one more indicator (`mulMiss`), and converts to `HomEstP` with the same value
(`toP`, `toP_val`).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A)

/-- The product of the mask indicators of a list of vectors. -/
def mprodP (L : List A) (x : Mask A) : ℝ := (L.map (fun v => miss v x)).prod

theorem mprodP_nil (x : Mask A) : mprodP ([] : List A) x = 1 := by simp [mprodP]

theorem mprodP_cons (v : A) (L : List A) (x : Mask A) :
    mprodP (v :: L) x = miss v x * mprodP L x := by simp [mprodP]

theorem mprodP_nonneg (L : List A) (x : Mask A) : 0 ≤ mprodP L x := by
  induction L with
  | nil => rw [mprodP_nil]; norm_num
  | cons v L ih => rw [mprodP_cons]; exact mul_nonneg (miss_bounds v x).1 ih

theorem miss_mul_selfP (v : A) (x : Mask A) : miss v x * miss v x = miss v x := by
  unfold miss ind
  split <;> norm_num

theorem mprodP_toFinset (L : List A) (x : Mask A) :
    mprodP L x = ∏ v ∈ L.toFinset, miss v x := by
  induction L with
  | nil => simp [mprodP]
  | cons a L ih =>
    rw [mprodP_cons, ih, List.toFinset_cons]
    by_cases ha : a ∈ L.toFinset
    · rw [Finset.insert_eq_of_mem ha, ← Finset.mul_prod_erase _ _ ha, ← mul_assoc,
        miss_mul_selfP]
    · rw [Finset.prod_insert ha]

/-- A homogeneous estimate below `K`, as a finite family of terms. -/
structure HomEstF (K : ℕ) where
  N : ℕ
  coef : Fin N → ℝ
  vecs : Fin N → List A
  nonneg : ∀ t, 0 ≤ coef t
  below : ∀ t, ∀ v ∈ vecs t, D.Below K v

variable {D}

/-- The value of a family estimate at a mask. -/
def HomEstF.val {K : ℕ} (G : D.HomEstF K) (x : Mask A) : ℝ :=
  ∑ t, G.coef t * mprodP (G.vecs t) x

theorem HomEstF.val_nonneg {K : ℕ} (G : D.HomEstF K) (x : Mask A) : 0 ≤ G.val x :=
  sum_nonneg fun t _ => mul_nonneg (G.nonneg t) (mprodP_nonneg _ _)

/-- Merge the terms with the same set of vectors. -/
def HomEstF.toP {K : ℕ} (G : D.HomEstF K) : D.HomEstP K where
  supp := Finset.univ.image (fun t => (G.vecs t).toFinset)
  coef S := ∑ t ∈ Finset.univ.filter (fun t => (G.vecs t).toFinset = S), G.coef t
  nonneg S _ := Finset.sum_nonneg fun t _ => G.nonneg t
  below S hS v hv := by
    obtain ⟨t,-,rfl⟩ := Finset.mem_image.mp hS
    exact G.below t v (List.mem_toFinset.mp hv)

theorem HomEstF.toP_val {K : ℕ} (G : D.HomEstF K) (x : Mask A) : G.toP.val x = G.val x := by
  unfold HomEstP.val HomEstF.val HomEstF.toP
  dsimp only
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ)
    (t := Finset.univ.image fun t => (G.vecs t).toFinset) (g := fun t => (G.vecs t).toFinset)
    (fun t _ => Finset.mem_image_of_mem _ (Finset.mem_univ t))
    (fun t => G.coef t * mprodP (G.vecs t) x)]
  refine Finset.sum_congr rfl fun S _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [mprodP_toFinset, (Finset.mem_filter.mp ht).2]

variable (D) in
/-- The zero estimate. -/
def HomEstF.zero (K : ℕ) : D.HomEstF K :=
  ⟨0, Fin.elim0, Fin.elim0, fun t => t.elim0, fun t => t.elim0⟩

theorem HomEstF.val_zero (K : ℕ) (x : Mask A) : (HomEstF.zero D K).val x = 0 := by
  show ∑ t : Fin 0, _ = 0
  exact Fin.sum_univ_zero _

/-- One term `c · ∏_{v ∈ L} miss v`. -/
def HomEstF.term {K : ℕ} (c : ℝ) (hc : 0 ≤ c) (L : List A) (hL : ∀ v ∈ L, D.Below K v) :
    D.HomEstF K :=
  ⟨1, fun _ => c, fun _ => L, fun _ => hc, fun _ => hL⟩

theorem HomEstF.val_term {K : ℕ} (c : ℝ) (hc : 0 ≤ c) (L : List A)
    (hL : ∀ v ∈ L, D.Below K v) (x : Mask A) :
    (HomEstF.term c hc L hL).val x = c * mprodP L x := by
  show ∑ t : Fin 1, c * mprodP L x = c * mprodP L x
  rw [Fin.sum_univ_one]

/-- The sum of two estimates. -/
def HomEstF.add {K : ℕ} (G₁ G₂ : D.HomEstF K) : D.HomEstF K where
  N := G₁.N + G₂.N
  coef := Fin.append G₁.coef G₂.coef
  vecs := Fin.append G₁.vecs G₂.vecs
  nonneg t := by
    refine Fin.addCases (motive := fun t => 0 ≤ Fin.append G₁.coef G₂.coef t)
      (fun i => ?_) (fun i => ?_) t
    · rw [Fin.append_left]; exact G₁.nonneg i
    · rw [Fin.append_right]; exact G₂.nonneg i
  below t := by
    refine Fin.addCases (motive := fun t => ∀ v ∈ Fin.append G₁.vecs G₂.vecs t, D.Below K v)
      (fun i => ?_) (fun i => ?_) t
    · rw [Fin.append_left]; exact G₁.below i
    · rw [Fin.append_right]; exact G₂.below i

theorem HomEstF.val_add {K : ℕ} (G₁ G₂ : D.HomEstF K) (x : Mask A) :
    (G₁.add G₂).val x = G₁.val x + G₂.val x := by
  show ∑ t : Fin (G₁.N + G₂.N), Fin.append G₁.coef G₂.coef t *
    mprodP (Fin.append G₁.vecs G₂.vecs t) x = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]
  rfl

/-- Nonnegative scaling. -/
def HomEstF.smul {K : ℕ} (c : ℝ) (hc : 0 ≤ c) (G : D.HomEstF K) : D.HomEstF K :=
  ⟨G.N, fun t => c * G.coef t, G.vecs, fun t => mul_nonneg hc (G.nonneg t), G.below⟩

theorem HomEstF.val_smul {K : ℕ} (c : ℝ) (hc : 0 ≤ c) (G : D.HomEstF K) (x : Mask A) :
    (G.smul c hc).val x = c * G.val x := by
  show ∑ t : Fin G.N, (c * G.coef t) * mprodP (G.vecs t) x =
    c * ∑ t : Fin G.N, G.coef t * mprodP (G.vecs t) x
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by ring

/-- Multiplication by one more homogeneous indicator. -/
def HomEstF.mulMiss {K : ℕ} (v : A) (hv : D.Below K v) (G : D.HomEstF K) : D.HomEstF K :=
  ⟨G.N, G.coef, fun t => v :: G.vecs t, G.nonneg, fun t w hw => by
    rcases List.mem_cons.mp hw with rfl|hw'
    · exact hv
    · exact G.below t w hw'⟩

theorem HomEstF.val_mulMiss {K : ℕ} (v : A) (hv : D.Below K v) (G : D.HomEstF K)
    (x : Mask A) : (G.mulMiss v hv).val x = miss v x * G.val x := by
  show ∑ t : Fin G.N, G.coef t * mprodP (v :: G.vecs t) x =
    miss v x * ∑ t : Fin G.N, G.coef t * mprodP (G.vecs t) x
  rw [mul_sum]
  exact sum_congr rfl fun t _ => by rw [mprodP_cons]; ring

/-- Raising the bound `K`. -/
def HomEstF.mono {K K' : ℕ} (hK : K ≤ K') (G : D.HomEstF K) : D.HomEstF K' :=
  ⟨G.N, G.coef, G.vecs, G.nonneg, fun t v hv l hl => G.below t v hv l (le_trans hK hl)⟩

theorem HomEstF.val_mono {K K' : ℕ} (hK : K ≤ K') (G : D.HomEstF K) (x : Mask A) :
    (G.mono hK).val x = G.val x := rfl

end System
end Reservations.Selection
