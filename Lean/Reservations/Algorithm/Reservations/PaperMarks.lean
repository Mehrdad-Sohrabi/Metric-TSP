import Reservations.PaperLosses

/-!
# `H⁺` starts from the marks: the product rule on marks and the mark-collapse rates

Correction to `PaperDescent.Descent`. In the draft, `H` is the set of distinct marks outside
the ordinary rows (Draft 6143), and the descending pass starts from `H⁺ = H` (Draft 8089). So
`H⁺` contains the **marks**, not the ordinary rows. The field `Descent.rows` (ordinary rows lie in
`H⁺`) is not what the paper provides. No lemma of `PaperDescent.lean` uses it. `DescentM`
replaces it with `marks`; the other fields are unchanged.

With the marks in `H⁺`, (sig:product) applies to a represented mark itself. This gives the
collapse rates of the rate table (Draft 8723–8730):

* `single_collapseM`: a mark `h_j = p + a` with `a` lower has collapse at most `1/16`. Collapse
  needs both `p` and `a` selected (Draft 8654–8655). This is the second inequality of Lemma
  sig:gain with `τ_j = 0`, i.e. `c = 1/16` at types 1 and 2.
* `double_collapseM`: a doubly represented mark never collapses (`c = 0` at type 3).

The paper's `E F(h_j)` is Lean's `collapseR j = 2 * lossR (mark j)`, because the top bit of
`h_j` is fresh (Draft 8476–8477).
-/
noncomputable section
namespace Reservations.Selection
open TSPGap Finset Classical Parity

variable {I J A : Type} [AddCommGroup A] [Module F A]

namespace System
variable (D : System I J A) (x : A →ₗ[F] F) (s : J → Bool)

/-- The outputs of the descending pass, with `H⁺ ⊇ H` = the marks (Draft 6143, 8084–8164). -/
structure DescentM where
  H : Set A
  marks : ∀ j, D.mark j ∈ H
  red : J → Bool → Finset A
  red_two : ∀ j b, (red j b).card ≤ 2
  red_opp : ∀ j b, ∀ c ∈ red j b, c ∈ D.opposite H j b
  reduce : ∀ (j : J) (b : Bool) (P : Finset I),
    (∀ i ∈ P, ∃ k c, D.ht k < D.ht j ∧ i = D.slot k c) →
    ∀ d ∈ D.opposite H j b, D.mark j + d ∈ pins D.raw P →
      D.mark j ∈ pins D.raw P ∨ ∃ c ∈ red j b, D.mark j + c ∈ pins D.raw P

/-- (sig:product) for a row `p + a` of `H⁺` with `a` a lower slot (Draft 8234–8243). -/
theorem productM (Δ : D.DescentM) (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j k : J} (b c : Bool) (hlt : D.ht k < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H) :
    D.FallsR (D.paperRule T) x s (D.value j b + D.value k c) ↔
      D.FallsR (D.paperRule T) x s (D.value j b) ∧ D.FallsR (D.paperRule T) x s (D.value k c) := by
  have hbk : D.Below (D.ht j) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  have ht : D.Top (D.ht j) (D.value j b + D.value k c) := by
    constructor
    · intro t htt
      rw [map_add,(D.top j b).1 t htt,hbk t (by omega),zero_add]
    · rw [map_add,(D.top j b).2,hbk _ le_rfl,add_zero]
  have hk : D.FallsR (D.paperRule T) x s (D.value k c) ↔
      D.value k c ∈ D.LR (D.paperRule T) x s (D.ht j) :=
    D.stableR _ x s hbk (D.bound j).le
  rw [D.entryR _ x s j ht,D.slotR_iff,hk]
  by_cases hs : s j = b
  · rw [hs,show D.value j b + D.value k c + D.value j b = D.value k c by
      rw [add_right_comm,double_zero,zero_add]]
    tauto
  · have e : s j = !b := by cases h : s j <;> cases b <;> simp_all
    constructor
    · rintro ⟨hal,hm⟩
      exfalso
      rw [e,add_right_comm,D.partner] at hm
      have hd : D.value k c ∈ D.opposite Δ.H j (!b) := ⟨⟨k,c,hlt,rfl⟩,by simpa using hr⟩
      rcases Δ.reduce j (!b) _ (D.runR_slots _ x s (D.ht j)) _ hd hm with h0|⟨c',hc',h1⟩
      · exact hal.2.1 h0
      · have hop := hal.2.2.2.2
        rw [e] at hop
        exact hop c' (hopp j (!b) hc') h1
    · rintro ⟨⟨_,h⟩,_⟩
      exact absurd h hs

/-- A double row of `H⁺` never collapses (Draft 8244–8246). -/
theorem double_survivesM (Δ : D.DescentM) (T : PaperTests J A)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j k l : J} (b c d : Bool)
    (hk : D.ht k < D.ht j) (hl : D.ht l < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H)
    (e : D.value j b + D.value k c = D.value j (!b) + D.value l d) :
    ¬D.FallsR (D.paperRule T) x s (D.value j b + D.value k c) := by
  intro h
  have h1 := ((D.productM x s Δ T hopp b c hk hr).mp h).1
  rw [e] at h hr
  have h2 := ((D.productM x s Δ T hopp (!b) d hl hr).mp h).1
  rw [D.slotR_iff] at h1 h2
  rw [h1.2] at h2
  cases b <;> simp at h2

variable [Fintype J]

theorem mass_productM (Δ : D.DescentM) (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b)
    {j k : J} (b c : Bool) (hlt : D.ht k < D.ht j) (hr : D.value j b + D.value k c ∈ Δ.H) :
    2*D.massR (D.paperRule T) x (D.value j b + D.value k c) ≤
      miss (D.mark j) x * D.massR (D.paperRule T) x (D.value k c) := by
  have hbk : D.Below (D.ht j) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  rw [D.mass_pairR _ x _ j,massR,mul_sum]
  refine sum_le_sum fun s _ => ?_
  rw [D.productM x s Δ T hopp b c hlt hr,D.productM x (flip j s) Δ T hopp b c hlt hr,
    D.flip_lowerR _ x s j hbk,ind_and,ind_and,← add_mul]
  exact mul_le_mul_of_nonneg_right (D.pair_capR _ x s j (D.top j b)) (ind_nonneg _)

/-- Collapse of a represented mark `h_j = p + a` (Lemma sig:gain, second inequality, `τ_j = 0`):
collapse needs `S_p S_a = 1`, of probability `1/16` (Draft 8654–8655). -/
theorem single_collapseM (hh : D.Distinct) (complete : D.Coordinates) (Δ : D.DescentM)
    (T : PaperTests J A) (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j i k : J} {b c : Bool}
    (hlt : D.ht k < D.ht i) (ha : D.mark j = D.value i b + D.value k c) :
    D.collapseR (D.paperRule T) j ≤ 1/16 := by
  have hbk : D.Below (D.ht i) (D.value k c) := fun t ht => (D.top k c).1 t (by omega)
  have htop : D.Top (D.ht i) (D.mark j) := by
    rw [ha]
    constructor
    · intro t htt
      rw [map_add,(D.top i b).1 t htt,hbk t (by omega),zero_add]
    · rw [map_add,(D.top i b).2,hbk _ le_rfl,add_zero]
  have hk : D.ht i < D.n := lt_trans (D.lower_top htop (D.mark_lower j)) (D.bound j)
  have hr : D.value i b + D.value k c ∈ Δ.H := ha ▸ Δ.marks j
  have he : D.E 0 (fun x => 4*D.massR (D.paperRule T) x (D.mark j)) ≤
      D.E 0 (fun x => miss (D.mark i) x * miss (D.mark k) x * samples J) := by
    apply D.ev_mono 0 (fun _ => fair)
    intro x
    have h1 := D.mass_productM x Δ T hopp b c hlt hr
    have h2 := mul_le_mul_of_nonneg_left (D.mass_capR (D.paperRule T) x k (D.top k c))
      (miss_bounds (D.mark i) x).1
    rw [← ha] at h1
    linarith only [h1,h2]
  rw [D.E_mul,D.E_mul',D.fair_two hh complete (fun e => hlt.ne (congrArg D.ht e.symm))] at he
  have hS := samples_pos (J := J)
  unfold collapseR lossR
  rw [D.fair_draw htop hk (D.earlier_massR _ i htop)]
  rw [show 2 * ((D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / 2 / samples J) =
      (D.E 0 fun x => D.massR (D.paperRule T) x (D.mark j)) / samples J by ring,div_le_iff₀ hS]
  linarith only [he]

/-- A doubly represented mark never collapses (`c = 0` at type 3). -/
theorem double_collapseM (Δ : D.DescentM) (T : PaperTests J A)
    (hopp : ∀ j b, Δ.red j b ⊆ T.opp j b) {j i k l : J} {b c d : Bool}
    (hk : D.ht k < D.ht i) (hl : D.ht l < D.ht i)
    (ha : D.mark j = D.value i b + D.value k c) (ha' : D.mark j = D.value i (!b) + D.value l d) :
    D.collapseR (D.paperRule T) j = 0 := by
  have hr : D.value i b + D.value k c ∈ Δ.H := ha ▸ Δ.marks j
  have h0 : ∀ x, D.massR (D.paperRule T) x (D.mark j) = 0 := fun x =>
    sum_eq_zero fun s _ => by
      have := D.double_survivesM x s Δ T hopp b c d hk hl hr (ha.symm.trans ha')
      rw [← ha] at this
      simp [ind,this]
  unfold collapseR lossR
  simp only [h0,mul_zero,D.E_const,zero_div]

end System
end Reservations.Selection
