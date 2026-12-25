import Reservations.TransferCategory
import Reservations.TransferUnmarked

/-!
# Uniform overlap bound on assigned singleton events

For a nonempty list, fix one ticket. Subtract its intersection with
each of the other tickets from the union bound. All but at most one
other ticket use different owners. Each such pair has conditional
probability at least 1/64, giving a 15/32 budget for four tickets.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer
open Finset Parity LocalBits Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1600000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}

theorem mask_four_half (reg : D.Regular) {a b c d e : A}
    (ha : D.Below D.n a) (hb : D.Below D.n b) (hc : D.Below D.n c)
    (hd : D.Below D.n d) (he : D.Below D.n e) :
    D.E 0 (fun x => miss a x * miss b x * miss c x * miss d x) / 2 ≤
      D.E 0 (fun x => miss a x * miss b x * miss c x * miss d x * miss e x) := by
  have f := D.E_halving reg.complete (univ : Finset (Fin 4)) ![a,b,c,d]
    (fun k _ => by fin_cases k <;> simpa) e he
  have eq (x : Mask A) : (∏ k : Fin 4, miss (![a,b,c,d] k) x) =
      miss a x * miss b x * miss c x * miss d x := by
    simp [Fin.prod_univ_succ, mul_assoc]
  simp_rw [eq] at f
  convert f using 2
  funext x
  ring

variable [Fintype J]
theorem ticket_intersection (reg : D.Regular) (hh : D.Distinct) {k : J}
    (r t : J × Bool) (hr : D.ht r.1 < D.ht k) (ne : r.1 ≠ t.1) :
    1/64 ≤ D.chargeMean k
      (fun x s => D.singleCharge r.1 r.2 x s * D.singleCharge t.1 t.2 x s) := by
  let f (x : Mask A) := miss (D.mark k) x * miss (D.value r.1 r.2) x * miss (D.mark r.1) x
  let g (x : Mask A) := f x * miss (D.value t.1 t.2) x * miss (D.mark t.1) x
  have h := D.single_mean hh reg hr r.2
  unfold chargeMean at h
  have he : (fun x s => miss (D.mark k) x * D.singleCharge r.1 r.2 x s) =
      (fun x s => f x * ind (s r.1 = r.2)) := by
    funext x s
    unfold singleCharge f
    ring
  rw [he, D.coin_half] at h
  have hx := D.E_halving_three reg.complete (D.mark_below k) (D.value_below r.1 r.2)
    (D.mark_below r.1) (D.value_below t.1 t.2)
  have hy := mask_four_half reg (D.mark_below k) (D.value_below r.1 r.2)
    (D.mark_below r.1) (D.value_below t.1 t.2) (D.mark_below t.1)
  have hm : 1/32 ≤ D.E 0 g := by
    unfold g f
    unfold f at h
    linarith only [h,hx,hy]
  unfold chargeMean mean
  have pair (x : Mask A) : (∑ s : J → Bool, miss (D.mark k) x *
      (D.singleCharge r.1 r.2 x s * D.singleCharge t.1 t.2 x s)) / samples J = g x / 4 := by
    have eq (s : J → Bool) :
        miss (D.mark k) x * (D.singleCharge r.1 r.2 x s * D.singleCharge t.1 t.2 x s) =
        g x * (ind (s r.1 = r.2) * ind (s t.1 = t.2)) := by
      unfold singleCharge g f
      ring
    rw [sum_congr rfl (fun s _ => eq s),← mul_sum,coin_quarterP ne]
    have nz := (samples_pos (J := J)).ne'
    field_simp
  rw [funext pair,D.E_div]
  linarith only [hm]

theorem union_conditional (reg : D.Regular) (hh : D.Distinct) {k : J}
    (S : Finset (J × Bool)) (cap : S.card ≤ 4) (low : ∀ t ∈ S, D.ht t.1 < D.ht k) :
    D.chargeMean k (fun x s => ind (∃ t ∈ S, D.PositiveC x s t.1 t.2)) ≤ 15/32 := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨r,hr⟩
  · norm_num [ind,chargeMean,D.mean_const]
  let W : J × Bool → Draw J A := fun t x s =>
    D.singleCharge t.1 t.2 x s - D.singleCharge r.1 r.2 x s * D.singleCharge t.1 t.2 x s
  let O : J × Bool := (r.1,!r.2)
  let R := S.erase r
  have bound (x : Mask A) (s : J → Bool) :
      ind (∃ t ∈ S, D.PositiveC x s t.1 t.2) ≤
      D.singleCharge r.1 r.2 x s + ∑ t ∈ R, W t x s := by
    have hn (t : J × Bool) (_ : t ∈ R) : 0 ≤ W t x s := by
      exact sub_nonneg.mpr (mul_le_of_le_one_left (D.single_range _ _ _ _).1
        (D.single_range _ _ _ _).2)
    by_cases hit : ∃ t ∈ S, D.PositiveC x s t.1 t.2
    · rw [ind_oneP hit]
      obtain ⟨t,ht,ha,hb,hc⟩ := hit
      have eq : D.singleCharge t.1 t.2 x s = 1 := by simp [singleCharge,miss,ind,ha,hb,hc]
      by_cases e : t = r
      · subst t
        rw [eq]
        exact le_add_of_nonneg_right (sum_nonneg hn)
      have hw := single_le_sum hn (show t ∈ R from mem_erase.mpr ⟨e,ht⟩)
      unfold W at hw ⊢
      rw [eq,mul_one] at hw
      linarith only [hw]
    rw [ind_zeroP hit]
    exact add_nonneg (D.single_range _ _ _ _).1 (sum_nonneg hn)
  refine (D.charge_mono k bound).trans ?_
  rw [D.charge_add,D.single_mean hh reg (low r hr),D.charge_sum]
  have term (t : J × Bool) (ht : t ∈ R) :
      D.chargeMean k (W t) ≤ 7/64 + if t = O then (1:ℝ)/64 else 0 := by
    obtain ⟨ne,hs⟩ := mem_erase.mp ht
    have ht' := D.single_mean hh reg (low t hs) t.2
    by_cases e : t = O
    · rw [ite_eq_left e]
      have h := D.charge_mono k (a:=W t) (b:=D.singleCharge t.1 t.2) (fun x s =>
        sub_le_self _ (mul_nonneg (D.single_range _ _ _ _).1 (D.single_range _ _ _ _).1))
      linarith only [h,ht']
    rw [ite_eq_right e]
    have n : r.1 ≠ t.1 := by
      intro z
      have v : t.2 ≠ r.2 := fun eq => ne (Prod.ext z.symm eq)
      exact e (Prod.ext z.symm (bool_neP v))
    have hm := ticket_intersection reg hh r t (low r hr) n
    unfold chargeMean at hm ht'
    unfold W chargeMean
    simp only [mul_sub,D.mean_sub]
    linarith only [hm,ht']
  have tot := sum_le_sum term
  rw [sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq'] at tot
  have hc : (R.card : ℝ) ≤ 3 := by
    have h : R.card ≤ 3 := by unfold R;rw [card_erase_of_mem hr];omega
    exact_mod_cast h
  split at tot <;> linarith only [tot,hc]

theorem assigned_small (reg : D.Regular) (hh : D.Distinct) (Z : D.Family)
    (w : OwnerPlan Z) (ha : AssignedSingletons w) {k : J} {m : ℕ} (top : D.Top m (D.mark k))
    (hu : ∀ M : J, D.ht M ≠ m) (b : Bool) :
    D.stageMean k b true false (w.zeroNeed k) ≤ 15/32 := by
  have h0 := zero_unmarked (Z := Z) top hu
  have low := D.lower_top top (D.mark_lower k)
  have he := early_of_readable (j:=k) ((ha.readable k m h0 top hu).mono low)
  obtain ⟨S,cap,lt,hit⟩ := ha.support k m h0 top hu
  rw [stage_charge he]
  refine le_trans ?_ (union_conditional reg hh S cap lt)
  unfold chargeMean
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply D.mean_mono
  intro x s
  by_cases a : x (D.mark k) = 0
  · apply mul_le_mul_of_nonneg_left _ (miss_bounds _ _).1
    by_cases p : 0 < w.zeroNeed k x s
    · exact (w.zeroRange k x s).2.trans (ind_oneP (hit x s a p)).symm.le
    exact (le_of_not_gt p).trans (ind_nonneg _)
  simp [miss,ind,a]

end Reservations.Selection.System.Transfer
