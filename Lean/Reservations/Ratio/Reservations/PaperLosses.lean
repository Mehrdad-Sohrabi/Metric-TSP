import Reservations.PaperDescent

/-!
# Layer 2 (start): losses, picks and gains of the paper's pass

The quantities of `Uniform.lean` (`loss`, `picked`, `collapse`, `gain`) for the pass `runR ok`.
Since the paper's tests depend on the designation, the pick is kept per slot (`pickedR j b`).
`picked_eq` (equal picks of the two slots) uses `flip_allowed` and has no analogue.

* `earlier_massR`: membership of a row of top `ht j` uses only mask bits below `ht j`.
* `picked_lossR`: the fresh top bit halves the pick, `pickedR j b = 2 * lossR (value j b)`
  (replaces `picked_loss`).
* `picked_quarterR`: `pickedR j b ≤ 1/4`, and `gainR` written in picks and collapse.
* `witness_gainR` (Layer 3 start): the analogue of `witness_gain`. If both witnesses `u, A` of a
  single representation `h_j = u + A` are among the exclusions of `R_j` (Draft 8207–8208), then
  `pickedR u + pickedR A - 3 * collapseR j ≤ gainR j`. It is proved from the paper's rule with
  fresh-bit averaging (`fair_draw`), with no product rule.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem earlier_runR (j : J) (k : ℕ) (hk : D.ht j ≤ k) (x : Mask A) (s : J → Bool) :
    D.runR ok (x+D.test k) s (D.ht j) = D.runR ok x s (D.ht j) := by
  apply D.agreeR
  · intro i hi
    rw [LinearMap.add_apply,D.mark_lower i k (by omega),add_zero]
  · exact fun _ _ => rfl

variable [Fintype J]

theorem earlier_massR (j : J) {a : A} (ht : D.Top (D.ht j) a) :
    D.Earlier (D.ht j) (fun x => D.massR ok x a) := by
  intro k hk x
  refine sum_congr rfl fun s _ => ?_
  have hr := D.earlier_runR ok j k hk x s
  have hm : (x+D.test k) (D.mark j) = x (D.mark j) := by
    rw [LinearMap.add_apply,D.mark_lower j k hk,add_zero]
  simp only [D.entryR _ _ _ j ht,AllowedR,LR,hr,hm]

def lossR (a : A) := D.E 0 (fun x => miss a x * D.massR ok x a) / samples J
def pickedR (j : J) (b : Bool) := D.E 0 (fun x => D.massR ok x (D.value j b)) / samples J
def collapseR (j : J) := 2*D.lossR ok (D.mark j)
def gainR (j : J) := 1-4*D.lossR ok (D.mark j)-8*D.lossR ok (D.value j true)

theorem picked_lossR (j : J) (b : Bool) : D.pickedR ok j b = 2*D.lossR ok (D.value j b) := by
  unfold pickedR lossR
  rw [D.fair_draw (D.top j b) (D.bound j) (D.earlier_massR ok j (D.top j b))]
  ring

theorem picked_quarterR (hh : D.Distinct) (complete : D.Coordinates) (j : J) (b : Bool) :
    D.pickedR ok j b ≤ 1/4 := by
  have h := D.collapse_quarterR ok hh complete j (D.top j b)
  unfold pickedR
  rw [div_le_iff₀ samples_pos]
  linarith only [h]

theorem gainR_eq (j : J) :
    D.gainR ok j = 1-2*D.collapseR ok j-4*D.pickedR ok j true := by
  rw [gainR,collapseR,D.picked_lossR]
  ring

omit [Fintype J] in
theorem earlier_mono {k k' : ℕ} {f : Mask A → ℝ} (hf : D.Earlier k f) (hk : k ≤ k') :
    D.Earlier k' f := fun l hl x => hf l (by omega) x

omit [Fintype J] in
/-- Acceptance of the designation `true` at a single `j` excludes both witnesses (the test
`R_j` of Draft 8207–8208); a collapsed pair of witnesses collapses the mark. -/
theorem witness_sR (T : PaperTests J A) (x : Mask A) (s : J → Bool) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    ind (D.AllowedAt (D.paperRule T) x s j true) ≤ miss (D.mark j) x *
      (1 - ind (D.FallsR (D.paperRule T) x s (D.value i b))
        - ind (D.FallsR (D.paperRule T) x s (D.value l d))
        + ind (D.FallsR (D.paperRule T) x s (D.mark j))) := by
  have hbu : D.Below (D.ht j) (D.value i b) := fun t ht => (D.top i b).1 t (by omega)
  have hbA : D.Below (D.ht j) (D.value l d) := fun t ht => (D.top l d).1 t (by omega)
  have hFu := D.stableR (D.paperRule T) x s hbu (D.bound j).le
  have hFA := D.stableR (D.paperRule T) x s hbA (D.bound j).le
  have hboth : D.FallsR (D.paperRule T) x s (D.value i b) →
      D.FallsR (D.paperRule T) x s (D.value l d) → D.FallsR (D.paperRule T) x s (D.mark j) := by
    intro h1 h2
    unfold FallsR at h1 h2 ⊢
    rw [ha]
    exact (D.LR (D.paperRule T) x s D.n).add_mem h1 h2
  by_cases hal : D.AllowedAt (D.paperRule T) x s j true
  · have hx := hal.1
    have hrule := hal.2.2
    have hnu : ¬D.FallsR (D.paperRule T) x s (D.value i b) := fun h =>
      hrule.1 _ hu (by rw [Finset.coe_singleton,Set.singleton_subset_iff]; exact hFu.mp h)
    have hnA : ¬D.FallsR (D.paperRule T) x s (D.value l d) := fun h =>
      hrule.1 _ hA (by rw [Finset.coe_singleton,Set.singleton_subset_iff]; exact hFA.mp h)
    have h1 : ind (D.AllowedAt (D.paperRule T) x s j true) = 1 := by simp [ind,hal]
    have h2 : miss (D.mark j) x = 1 := by simp [miss,ind,hx]
    have h3 : ind (D.FallsR (D.paperRule T) x s (D.value i b)) = 0 := by simp [ind,hnu]
    have h4 : ind (D.FallsR (D.paperRule T) x s (D.value l d)) = 0 := by simp [ind,hnA]
    rw [h1,h2,h3,h4]
    linarith only [ind_nonneg (D.FallsR (D.paperRule T) x s (D.mark j))]
  · rw [show ind (D.AllowedAt (D.paperRule T) x s j true) = 0 by simp [ind,hal]]
    apply mul_nonneg (miss_bounds _ x).1
    unfold ind
    split_ifs with h1 h2 h3 <;> first | exact absurd (hboth h1 h2) h3 | norm_num

omit [Fintype J] in
theorem witness_pairR (T : PaperTests J A) (x : Mask A) (s : J → Bool) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    ind (D.FallsR (D.paperRule T) x s (D.value j true)) +
      ind (D.FallsR (D.paperRule T) x (flip j s) (D.value j true)) ≤
      miss (D.mark j) x - miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.value i b))
        - miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.value l d))
        + miss (D.mark j) x * ind (D.FallsR (D.paperRule T) x s (D.mark j)) := by
  rw [D.slot_pairedR]
  have h := D.witness_sR T x s hij hlt ha hu hA
  linarith only [h]

theorem witness_massR (T : PaperTests J A) (x : Mask A) {j i l : J} {b d : Bool}
    (hij : D.ht i < D.ht j) (hlt : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    2*D.massR (D.paperRule T) x (D.value j true) ≤
      miss (D.mark j) x * samples J
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value i b)
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value l d)
        + miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j) := by
  rw [D.mass_pairR _ x _ j]
  refine (sum_le_sum fun s (_ : s ∈ (univ : Finset (J → Bool))) =>
    D.witness_pairR T x s hij hlt ha hu hA).trans (le_of_eq ?_)
  simp only [massR,sum_add_distrib,sum_sub_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul,
    samples]
  ring

/-- The analogue of `witness_gain` for the paper's pass: with both witnesses of a single
representation among the exclusions of `R_j`, the gain at `j` is at least the two witness picks
minus three times the mark collapse. -/
theorem witness_gainR (hh : D.Distinct) (complete : D.Coordinates) (T : PaperTests J A)
    {j i l : J} {b d : Bool} (hlt : D.ht l < D.ht i) (ha : D.mark j = D.value i b + D.value l d)
    (hu : ({D.value i b} : Finset A) ∈ T.excl j) (hA : ({D.value l d} : Finset A) ∈ T.excl j) :
    D.pickedR (D.paperRule T) i b + D.pickedR (D.paperRule T) l d
      - 3*D.collapseR (D.paperRule T) j ≤ D.gainR (D.paperRule T) j := by
  have hbA : D.Below (D.ht i) (D.value l d) := fun t ht => (D.top l d).1 t (by omega)
  have htop : D.Top (D.ht i) (D.mark j) := by
    rw [ha]
    constructor
    · intro t htt
      rw [map_add,(D.top i b).1 t htt,hbA t (by omega),zero_add]
    · rw [map_add,(D.top i b).2,hbA _ le_rfl,add_zero]
  have hij : D.ht i < D.ht j := D.lower_top htop (D.mark_lower j)
  have hk : D.ht i < D.n := lt_trans hij (D.bound j)
  have he : D.E 0 (fun x => 2*D.massR (D.paperRule T) x (D.value j true)) ≤
      D.E 0 (fun x => miss (D.mark j) x * samples J
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value i b)
        - miss (D.mark j) x * D.massR (D.paperRule T) x (D.value l d)
        + miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    exact D.witness_massR T x hij hlt ha hu hA
  rw [D.E_mul,D.E_add,D.E_sub,D.E_sub,D.E_mul',D.miss_mean,D.fair_mark hh complete j,
    D.fair_draw htop hk (D.earlier_massR _ i (D.top i b)),
    D.fair_draw htop hk (D.earlier_mono (D.earlier_massR _ l (D.top l d)) hlt.le)] at he
  have hS := samples_pos (J := J)
  rw [D.gainR_eq]
  unfold collapseR lossR pickedR
  set S := samples J
  set Ev := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value j true))
  set Eu := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value i b))
  set EA := D.E 0 (fun x => D.massR (D.paperRule T) x (D.value l d))
  set Eh := D.E 0 (fun x => miss (D.mark j) x * D.massR (D.paperRule T) x (D.mark j))
  have key : 4*Ev ≤ S - Eu - EA + 2*Eh := by linarith only [he]
  have key' := div_le_div_of_nonneg_right key hS.le
  rw [add_div,sub_div,sub_div,div_self hS.ne',mul_div_assoc,mul_div_assoc] at key'
  have e1 : Eu/S + EA/S - 3*(2*(Eh/S)) ≤ 1 - 2*(2*(Eh/S)) - 4*(Ev/S) := by
    linarith only [key']
  exact e1

end System
end Reservations.Selection
