import Reservations.PaperMarks

/-!
# Lemma sig:collapse, third claim, and the type-0 mark rate

Draft 8281–8326: an unrepresented nonslot `r` of marked top `ht i` collapses with mean at most
`1/16`. The translates `a, b = r + p_i, r + v_i` are nonslots, and `a + b = h_i`.

* **Case A** (both translates have top at most `m = top(h_i)`): the fresh bit at `m` halves the
  `1/8` bound of each translate (`fresh_childR`).
* **Case B** (common top `k`, owner `kk`): the designations at `i` and `kk` are exposed together.
  The four points `r + p/v_i + p/v_kk` are nonzero because `r` is unrepresented. Each point,
  weighted by the two mark bits, costs `1/16` when its top mark is independent of `h_i, h_kk`
  (`cross_childR`, using `fair_three`).

The **exceptional index** `l` with `h_l = h_i + h_kk` (Draft 8308–8326) is not treated here. In
that case the paper counts eligible points and uses the `R_i` test with `h_m`. It is excluded by
the hypothesis `hex`, which is the remaining obligation.

`type0_collapseR` applies this to an unrepresented mark. Under the same hypothesis this is the
type-0 rate `c = 1/16` (Draft 8726, 8748–8751).

Everything here holds for **any** exception rule `ok`.
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (ok : J → Bool → Finset I → Prop)

theorem top_add_lt {a b : A} {t₁ t₂ : ℕ} (ha : D.Top t₁ a) (hb : D.Top t₂ b) (hlt : t₁ < t₂) :
    D.Top t₂ (a + b) := by
  constructor
  · intro k hk
    rw [map_add,ha.1 k (by omega),hb.1 k hk,add_zero]
  · rw [map_add,ha.1 t₂ (by omega),hb.2,zero_add]

/-- Three marks with linearly independent values give independent fair mark bits. -/
theorem fair_three (hh : D.Distinct) (complete : D.Coordinates) {i k o : J}
    (hik : i ≠ k) (hio : i ≠ o) (hko : k ≠ o) (hx : D.mark o ≠ D.mark i + D.mark k) :
    D.E 0 (fun x => miss (D.mark i) x * miss (D.mark k) x * miss (D.mark o) x) = 1/8 := by
  have h (x : Mask A) : miss (D.mark i) x * miss (D.mark k) x * miss (D.mark o) x =
      (1 + char (D.mark i) x + char (D.mark k) x + char (D.mark o) x
        + char (D.mark i + D.mark k) x + char (D.mark i + D.mark o) x
        + char (D.mark k + D.mark o) x + char (D.mark i + D.mark k + D.mark o) x)/8 := by
    simp only [miss_char,char_add]
    ring
  have ne2 {u v : J} (huv : u ≠ v) : D.mark u + D.mark v ≠ 0 :=
    fun e => huv (hh.inj (add_right_cancel (e.trans (double_zero _).symm)))
  have ne3 : D.mark i + D.mark k + D.mark o ≠ 0 := by
    intro e
    apply hx
    calc D.mark o = (D.mark i + D.mark k + D.mark o) + (D.mark i + D.mark k) := by
          rw [add_comm (D.mark i + D.mark k) (D.mark o),add_assoc,double_zero,add_zero]
      _ = D.mark i + D.mark k := by rw [e,zero_add]
  have bi := D.mark_below i
  have bk := D.mark_below k
  have bo := D.mark_below o
  have c1 := D.fair_mark hh complete i
  have c2 := D.fair_mark hh complete k
  have c3 := D.fair_mark hh complete o
  have c4 := D.fair_nonzero complete (D.below_add bi bk) (ne2 hik)
  have c5 := D.fair_nonzero complete (D.below_add bi bo) (ne2 hio)
  have c6 := D.fair_nonzero complete (D.below_add bk bo) (ne2 hko)
  have c7 := D.fair_nonzero complete (D.below_add (D.below_add bi bk) bo) ne3
  unfold coeff at c1 c2 c3 c4 c5 c6 c7
  rw [funext h,D.E_div]
  simp only [D.E_add,D.E_const,c1,c2,c3,c4,c5,c6,c7,add_zero]

variable [Fintype J]

theorem massR_zero_of_unowned {a : A} {t : ℕ} (ht : D.Top t a) (hu : D.owner t = none)
    (x : Mask A) : D.massR ok x a = 0 :=
  sum_eq_zero fun s _ => by simp [ind,D.outsideR ok x s ht hu]

/-- Case A: a nonslot of top at most `m = top(h_i)`, weighted by the mark bit of `i`. -/
theorem fresh_childR (hh : D.Distinct) (complete : D.Coordinates) (i : J) {m : ℕ}
    (hm : D.Top m (D.mark i)) {c : A} (hc : c ≠ 0) (hns : D.Nonslot c)
    (hle : ∀ t, D.Top t c → t ≤ m) :
    16 * D.E 0 (fun x => miss (D.mark i) x * D.massR ok x c) ≤ samples J := by
  obtain ⟨t,ht⟩ := complete c hc
  have hmn : m < D.n := D.lower_top hm (D.mark_below i)
  cases ho : D.owner t with
  | none =>
    simp only [D.massR_zero_of_unowned ok ht ho,mul_zero,D.E_const]
    linarith only [samples_pos (J := J)]
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hE := D.earlier_mono (D.earlier_massR ok o ht) (hle _ ht)
    rw [D.fair_draw hm hmn hE]
    have h8 := D.nonslot_eighthR ok hh complete o ht hns
    linarith only [h8]

/-- Case B, one point: a nonzero point below `kk`, weighted by the mark bits of `i` and `kk`,
whose top mark is not `h_i + h_kk`. -/
theorem cross_childR (hh : D.Distinct) (complete : D.Coordinates) {i kk : J}
    (hik : D.ht kk < D.ht i) {c : A} (hc : c ≠ 0) (hb : D.Below (D.ht kk) c)
    (hex : ∀ o, D.Top (D.ht o) c → D.mark o ≠ D.mark i + D.mark kk) :
    16 * D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x c) ≤
      samples J := by
  obtain ⟨t,ht⟩ := complete c hc
  cases ho : D.owner t with
  | none =>
    simp only [D.massR_zero_of_unowned ok ht ho,mul_zero,D.E_const]
    linarith only [samples_pos (J := J)]
  | some o =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hok : D.ht o < D.ht kk := D.lower_top ht hb
    have he : D.E 0 (fun x => 2 * (miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x c)) ≤
        D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * miss (D.mark o) x *
          samples J) := by
      apply D.ev_mono 0 (fun _ => fair)
      intro x
      have h1 := D.mass_capR ok x o ht
      have hnn : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
        mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
      have h2 := mul_le_mul_of_nonneg_left h1 hnn
      linarith only [h2]
    rw [D.E_mul,D.E_mul',D.fair_three hh complete (fun e => hik.ne (congrArg D.ht e.symm))
      (fun e => (hok.trans hik).ne (congrArg D.ht e.symm))
      (fun e => hok.ne (congrArg D.ht e.symm)) (hex o ht)] at he
    linarith only [he]

/-- Case B, a nonslot point whose top mark is exceptional (`h_l = h_i + h_kk`): one more
recursion at `l`. The mark bit of `l` is implied by those of `i, kk`, and the translates at `l`
have non-exceptional tops (Draft 8315–8319). -/
theorem cross_nonslotR (hh : D.Distinct) (complete : D.Coordinates) {i kk : J}
    (hik : D.ht kk < D.ht i) {c : A} (hc : c ≠ 0) (hb : D.Below (D.ht kk) c)
    (hns : D.Nonslot c) :
    16 * D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x c) ≤
      samples J := by
  obtain ⟨t,ht⟩ := complete c hc
  cases ho : D.owner t with
  | none =>
    simp only [D.massR_zero_of_unowned ok ht ho,mul_zero,D.E_const]
    linarith only [samples_pos (J := J)]
  | some ll =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have hll : D.ht ll < D.ht kk := D.lower_top ht hb
    by_cases hx : D.mark ll = D.mark i + D.mark kk
    · have hch (e : Bool) := D.cross_childR ok hh complete hik (D.translate_ne hns ll e)
        (fun t' ht' => D.translate ll ht e t' (le_trans hll.le ht'))
        (fun o ho' => by
          have hol : D.ht o < D.ht ll := D.lower_top ho' (D.translate ll ht e)
          intro he
          rw [← hx] at he
          exact hol.ne (congrArg D.ht (hh.inj he)))
      have he : D.E 0 (fun x => 2 * (miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x c)) ≤
          D.E 0 (fun x =>
            miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x (c + D.value ll true) +
            miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x (c + D.value ll false)) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        have h1 := D.recurrenceR ok x ll ht
        have hnn : 0 ≤ miss (D.mark i) x * miss (D.mark kk) x :=
          mul_nonneg (miss_bounds _ x).1 (miss_bounds _ x).1
        have hm1 := (miss_bounds (D.mark ll) x).2
        have hM : 0 ≤ D.massR ok x (c + D.value ll true) + D.massR ok x (c + D.value ll false) :=
          add_nonneg (sum_nonneg fun s _ => ind_nonneg _) (sum_nonneg fun s _ => ind_nonneg _)
        have h2 : miss (D.mark ll) x *
            (D.massR ok x (c + D.value ll true) + D.massR ok x (c + D.value ll false)) ≤
            D.massR ok x (c + D.value ll true) + D.massR ok x (c + D.value ll false) := by
          nlinarith
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hnn
        linarith only [h3]
      rw [D.E_mul,D.E_add] at he
      linarith only [he,hch true,hch false]
    · exact D.cross_childR ok hh complete hik hc hb (fun o ho' => by
        have := D.unique_top ho' ht
        obtain rfl := D.inj this
        exact hx)

/-- Case B, any point that is not a slot of an exceptional owner. -/
theorem pointR (hh : D.Distinct) (complete : D.Coordinates) {i kk : J}
    (hik : D.ht kk < D.ht i) {c : A} (hc : c ≠ 0) (hb : D.Below (D.ht kk) c)
    (hslot : ∀ ll d, c = D.value ll d → D.mark ll ≠ D.mark i + D.mark kk) :
    16 * D.E 0 (fun x => miss (D.mark i) x * miss (D.mark kk) x * D.massR ok x c) ≤
      samples J := by
  by_cases hns : D.Nonslot c
  · exact D.cross_nonslotR ok hh complete hik hc hb hns
  · simp only [Nonslot,not_forall,not_not] at hns
    obtain ⟨ll,d,rfl⟩ := hns
    exact D.cross_childR ok hh complete hik hc hb (fun o ho' => by
      have := D.unique_top ho' (D.top ll d)
      obtain rfl := D.inj this
      exact hslot o d rfl)

/-- Lemma sig:collapse, third claim, except for exceptional slot points: an unrepresented
nonslot of top `ht i` collapses with mean at most `1/16`, whatever the exception rule. The
hypothesis `hex` excludes only a point of `Π` that is a slot of an owner `l` with
`h_l = h_i + h_kk` (Draft 8319–8326, where the paper uses the test with `h_m`). -/
theorem unrep_sixteenthR (hh : D.Distinct) (complete : D.Coordinates) (i : J) {r : A}
    (hr : D.Top (D.ht i) r) (hs : D.Nonslot r) (hu : ¬D.Represented r)
    (hex : ∀ (kk ll : J) (b c d : Bool), D.Top (D.ht kk) (r + D.value i b) →
      r + D.value i b + D.value kk c = D.value ll d → D.mark ll ≠ D.mark i + D.mark kk) :
    16 * D.E 0 (fun x => D.massR ok x r) ≤ samples J := by
  have hne (b : Bool) : r + D.value i b ≠ 0 := D.translate_ne hs i b
  have hbl (b : Bool) : D.Below (D.ht i) (r + D.value i b) := D.translate i hr b
  have hns (b : Bool) : D.Nonslot (r + D.value i b) := by
    intro k c e
    apply hu
    have hk : D.ht k < D.ht i := D.lower_top (D.top k c) (e ▸ hbl b)
    refine ⟨i,k,b,c,hk,?_⟩
    calc r = r + D.value i b + D.value i b := by rw [add_assoc,double_zero,add_zero]
      _ = D.value k c + D.value i b := by rw [e]
      _ = D.value i b + D.value k c := add_comm _ _
  obtain ⟨m,hm⟩ := complete _ (hh.nz i)
  obtain ⟨t₁,ht₁⟩ := complete _ (hne true)
  obtain ⟨t₂,ht₂⟩ := complete _ (hne false)
  have hsum : (r + D.value i true) + (r + D.value i false) = D.mark i := by
    rw [add_add_add_comm,double_zero,zero_add]
    exact D.partner i true
  have hsum' : (r + D.value i false) + (r + D.value i true) = D.mark i := by
    rw [add_comm]; exact hsum
  have hrec : D.E 0 (fun x => 2 * D.massR ok x r) ≤ D.E 0 (fun x =>
      miss (D.mark i) x * D.massR ok x (r + D.value i true) +
      miss (D.mark i) x * D.massR ok x (r + D.value i false)) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    rw [← mul_add]
    exact D.recurrenceR ok x i hr
  rw [D.E_mul,D.E_add] at hrec
  by_cases hA : t₁ ≤ m ∧ t₂ ≤ m
  · have c1 := D.fresh_childR ok hh complete i hm (hne true) (hns true)
      (fun t ht => (D.unique_top ht ht₁) ▸ hA.1)
    have c2 := D.fresh_childR ok hh complete i hm (hne false) (hns false)
      (fun t ht => (D.unique_top ht ht₂) ▸ hA.2)
    linarith only [hrec,c1,c2]
  · have heq : t₁ = t₂ := by
      by_contra hne'
      apply hA
      rcases Nat.lt_or_gt_of_ne hne' with h|h
      · have := D.unique_top (hsum ▸ D.top_add_lt ht₁ ht₂ h) hm
        exact ⟨by omega,by omega⟩
      · have := D.unique_top (hsum' ▸ D.top_add_lt ht₂ ht₁ h) hm
        exact ⟨by omega,by omega⟩
    subst heq
    cases hk : D.owner t₁ with
    | none =>
      simp only [D.massR_zero_of_unowned ok ht₁ hk,D.massR_zero_of_unowned ok ht₂ hk,
        mul_zero,D.E_const,add_zero] at hrec
      linarith only [hrec,samples_pos (J := J)]
    | some kk =>
      obtain rfl := (D.owner_eq _ _).mp hk
      have hki : D.ht kk < D.ht i := D.lower_top ht₁ (hbl true)
      have htb : ∀ b, D.Top (D.ht kk) (r + D.value i b) := fun b => by
        cases b
        · exact ht₂
        · exact ht₁
      have hpt (b c : Bool) : r + D.value i b + D.value kk c ≠ 0 := by
        intro e
        apply hu
        refine ⟨i,kk,b,c,hki,?_⟩
        calc r = (r + D.value i b + D.value kk c) + (D.value i b + D.value kk c) := by
              rw [add_assoc r (D.value i b) (D.value kk c),add_assoc,double_zero,add_zero]
          _ = D.value i b + D.value kk c := by rw [e,zero_add]
      have hpb (b c : Bool) : D.Below (D.ht kk) (r + D.value i b + D.value kk c) :=
        D.translate kk (htb b) c
      have hrec2 : D.E 0 (fun x => 4 * D.massR ok x r) ≤ D.E 0 (fun x =>
          miss (D.mark i) x * miss (D.mark kk) x *
            D.massR ok x (r + D.value i true + D.value kk true) +
          miss (D.mark i) x * miss (D.mark kk) x *
            D.massR ok x (r + D.value i true + D.value kk false) +
          miss (D.mark i) x * miss (D.mark kk) x *
            D.massR ok x (r + D.value i false + D.value kk true) +
          miss (D.mark i) x * miss (D.mark kk) x *
            D.massR ok x (r + D.value i false + D.value kk false)) := by
        apply D.ev_mono 0 (fun _ => fair)
        intro x
        have e1 := D.recurrenceR ok x i hr
        have e2 := D.recurrenceR ok x kk (htb true)
        have e3 := D.recurrenceR ok x kk (htb false)
        have mi := (miss_bounds (D.mark i) x).1
        have h2 := mul_le_mul_of_nonneg_left e2 mi
        have h3 := mul_le_mul_of_nonneg_left e3 mi
        linarith only [e1,h2,h3]
      rw [D.E_mul,D.E_add,D.E_add,D.E_add] at hrec2
      have c (b c : Bool) := D.pointR ok hh complete hki (hpt b c) (hpb b c)
        (fun ll d hd => hex kk ll b c d (htb b) hd)
      linarith only [hrec2,c true true,c true false,c false true,c false false]

/-- The type-0 rate `c = 1/16` (Draft 8726, 8748–8751) for an unrepresented mark, except for
exceptional slot points. -/
theorem type0_collapseR (hh : D.Distinct) (complete : D.Coordinates) (j : J)
    (hu : ¬D.Represented (D.mark j))
    (hex : ∀ (i kk ll : J) (b c d : Bool), D.Top (D.ht i) (D.mark j) →
      D.Top (D.ht kk) (D.mark j + D.value i b) →
      D.mark j + D.value i b + D.value kk c = D.value ll d →
      D.mark ll ≠ D.mark i + D.mark kk) :
    D.collapseR ok j ≤ 1/16 := by
  obtain ⟨t,ht⟩ := complete _ (hh.nz j)
  have hS := samples_pos (J := J)
  cases ho : D.owner t with
  | none =>
    unfold collapseR lossR
    norm_num [D.massR_zero_of_unowned ok ht ho,D.E_const]
  | some i =>
    obtain rfl := (D.owner_eq _ _).mp ho
    have h16 := D.unrep_sixteenthR ok hh complete i ht (hh.sep j) hu
      (fun kk ll b c d h1 h2 => hex i kk ll b c d ht h1 h2)
    unfold collapseR lossR
    rw [D.fair_draw ht (D.bound i) (D.earlier_massR ok i ht)]
    rw [show 2 * ((D.E 0 fun x => D.massR ok x (D.mark j)) / 2 / samples J) =
        (D.E 0 fun x => D.massR ok x (D.mark j)) / samples J by ring,div_le_iff₀ hS]
    linarith only [h16]

end System
end Reservations.Selection
