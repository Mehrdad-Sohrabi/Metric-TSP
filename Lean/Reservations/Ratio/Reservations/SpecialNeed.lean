import Reservations.RetentionProcess
import Reservations.SpecialAll

/-!
# The threshold need with special walls (`Z_η`)

With special walls the scalar inequality of `paperAllRulesFlows` reads
`J·loss + ∑_U tailUnitPos(U)·volumeCap(z,U) + ∑_k wall(k)·volumeCap(z,k) + ∑ budgets ≤ J·tab z`:
besides the loss and the restorations it pays the wall purchases of rules (i) and (ii) at their
wall prices, and the advance purchases of rule (iii) at their budgets. This is the draft's `J·Z_η`
term of Lemma head:cover.

`specialNeedOf` is this need in units of `J` on a retained family `K`, given wall prices `wallOf`
and rule (iii) budgets `budgetOf` of the family. Wall prices count only at walls of cut above
`2 + η` (`bigWall`), the only rows that buy at a wall. For a fixed family the need is antitone in
the threshold (`specialNeed_anti`) and bounded below (`specialNeed_ge`).

On the retention of the downward process (`procKeep`), which is constant between the breakpoints
`keepBreaks` (`procKeep_const`), the generic table lemma `fam_table` gives, for every integrable
majorant `g` of the need and `ε > 0`, a table dominating the need with
`tab.average ≤ ∫₀¹ g + ε` (`specialNeed_table`, `specialNeed_table_of_bound` with
`SpecialNeedBound`). With such a table the purchases with special walls of all three rules hold
at every threshold (`procRulesFlows`): the remaining inputs are the wall certificates of the
special walls of the process, their prices and budgets, and the signed input.
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
open scoped Classical
set_option maxHeartbeats 4000000

section Generic
variable {n : ℕ}

/-- **A table for a need whose retained family is constant between the points of a finite set**
and which is antitone in the threshold for a fixed family. -/
theorem fam_table (Kf : ℝ → Finset (Fin n) → Prop) (htopf : ∀ z, Kf z univ)
    (hsinglef : ∀ z v, Kf z {v}) (B : Finset ℝ)
    (hconst : ∀ z w, z ≤ w → (∀ b ∈ B, ¬ (z < b ∧ b ≤ w)) → Kf z = Kf w)
    (needOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ → ℝ)
    (anti : ∀ K a b z w, 0 ≤ z → z ≤ w → w ≤ 1 → needOf K a b w ≤ needOf K a b z)
    (lo : ℝ) (hlo : ∀ z ∈ Set.Icc (0:ℝ) 1, lo ≤ needOf (Kf z) (htopf z) (hsinglef z) z)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, needOf (Kf z) (htopf z) (hsinglef z) z ≤ g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, needOf (Kf z) (htopf z) (hsinglef z) z ≤ tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε := by
  refine Retention.Table.exists_fit_le (fun z => needOf (Kf z) (htopf z) (hsinglef z) z) B lo hlo
    ?_ g hg hfg hε
  intro z w hz hzw hw hfree
  have hK := hconst z w hzw hfree
  have hc := needOf_congr needOf hK.symm (htopf w) (hsinglef w) (htopf z) (hsinglef z) w
  rw [hc]
  exact anti _ _ _ z w hz hzw hw

/-- A wall price counts only at walls of cut above `2 + η`. -/
def bigWall (x : Vec n) (root : Fin n) (z : ℝ) (U : Finset (Cities n)) (p : ℝ) : ℝ :=
  if 2 + Retention.eta z < cutSum (splitPoint x root) U then p else 0

theorem bigWall_nonneg (x : Vec n) (root : Fin n) (z : ℝ) (U : Finset (Cities n)) {p : ℝ}
    (hp : 0 ≤ p) : 0 ≤ bigWall x root z U p := by
  unfold bigWall
  split_ifs
  · exact hp
  · exact le_rfl

theorem bigWall_of_lt (x : Vec n) (root : Fin n) {z : ℝ} {U : Finset (Cities n)} (p : ℝ)
    (h : 2 + Retention.eta z < cutSum (splitPoint x root) U) : bigWall x root z U p = p := by
  simp only [bigWall,h,↓reduceIte]

theorem etaZ_nonneg {z : ℝ} (hz : 0 ≤ z) : 0 ≤ Retention.eta z := by
  rw [Retention.threshold]
  positivity

theorem etaZ_lt_two {z : ℝ} (hz : z ≤ 1) : Retention.eta z < 2 := by
  rw [Retention.threshold]
  linarith

theorem etaZ_mono {z w : ℝ} (hzw : z ≤ w) : Retention.eta z ≤ Retention.eta w := by
  rw [Retention.threshold,Retention.threshold]
  linarith

/-- The restoration cap at a wall of cut above `2 + η` is nonnegative. -/
theorem volumeCap_nonneg_of_big (x : Vec n) (root : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    {U : Finset (Cities n)} (h : 2 + Retention.eta z < cutSum (splitPoint x root) U) :
    0 ≤ PrimaryFlow.Program.volumeCap x root z U := by
  unfold PrimaryFlow.Program.volumeCap
  have e0 := etaZ_nonneg hz
  have e2 := etaZ_lt_two hz1
  refine le_min (by linarith) (div_nonneg (le_max_left _ _) (by linarith))

theorem bigWall_cap_nonneg (x : Vec n) (root : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1)
    (U : Finset (Cities n)) {p : ℝ} (hp : 0 ≤ p) :
    0 ≤ bigWall x root z U p * PrimaryFlow.Program.volumeCap x root z U := by
  unfold bigWall
  split_ifs with h
  · exact mul_nonneg hp (volumeCap_nonneg_of_big x root hz hz1 h)
  · rw [zero_mul]

/-- A wall term is antitone in the threshold. -/
theorem bigWall_cap_anti (x : Vec n) (root : Fin n) (U : Finset (Cities n)) {p : ℝ} (hp : 0 ≤ p)
    {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
    bigWall x root w U p * PrimaryFlow.Program.volumeCap x root w U ≤
      bigWall x root z U p * PrimaryFlow.Program.volumeCap x root z U := by
  by_cases h : 2 + Retention.eta w < cutSum (splitPoint x root) U
  · have hz' : 2 + Retention.eta z < cutSum (splitPoint x root) U := by
      linarith [etaZ_mono hzw]
    rw [bigWall_of_lt x root p h,bigWall_of_lt x root p hz']
    exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw) hp
  · simp only [bigWall,h,↓reduceIte,zero_mul]
    exact bigWall_cap_nonneg x root hz (hzw.trans hw) U hp

/-- With special walls every child cell of the process retention is a special wall or has cut at
most `2 + η`. -/
theorem proc_child_cut {c : Vec n} {d : Bands c x} (hn : 0 < n) (hxs : x ∈ subtourLP n)
    (root : Fin n) (R₀ : RetRule n) {z : ℝ} (hz : 0 ≤ z)
    (q : (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z)).Node)
    (w : (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z)).Child q) :
    cutSum (splitPoint x root) (Family.lift w.val.val) ≤ 2 + Retention.eta z ∨
      w.val.val ∈ procWalls x root R₀ z := by
  have hk0 := ((Family.mem_restrict _).mp w.val.2).2
  have hk : initKeep x root (Retention.eta z) w.val.val ∨ w.val.val ∈ procWalls x root R₀ z := by
    have e := congrFun (procKeep_eq x root R₀ z) w.val.val
    rw [e] at hk0
    exact hk0
  have lt := (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
    (procKeep_single x root R₀ z)).lt_iff.mp
    ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z)).mem_children.mp w.2).1
  have he := etaZ_nonneg hz
  rcases hk with hk|hk
  · left
    rcases hk with h|⟨v,hv⟩|⟨_,hcut⟩
    · exfalso
      rw [h] at lt
      exact lt.2 (subset_univ _)
    · rw [hv]
      have hl : Family.lift ({v} : Finset (Fin n)) = {v.castSucc} := by
        simp [Family.lift]
      rw [hl,(split_feasible hxs root).2.1 v.castSucc]
      linarith
    · exact hcut
  · exact .inr hk

end Generic

section Instances
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The paper's need is antitone in the threshold for a fixed retention. -/
theorem paperNeedOf_antitone (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z w : ℝ} (hz : 0 ≤ z)
    (hzw : z ≤ w) (hw : w ≤ 1) :
    paperNeedOf hn C L hc hK hn2 hT root K a b w ≤ paperNeedOf hn C L hc hK hn2 hT root K a b z := by
  unfold paperNeedOf
  refine div_le_div_of_nonneg_right (add_le_add le_rfl (sum_le_sum fun U _ => ?_)) J_pos'.le
  exact mul_le_mul_of_nonneg_left (volumeCap_anti x root U hz hzw hw) (tailUnitPos_nonneg _ _ U)

/-- The paper's need is bounded below, uniformly in the retention and the threshold. -/
theorem paperNeedOf_ge (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ((Column.J:ℝ) * (-(∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
        ((C.fullPrescription T).links L hc hK).s dd.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) *
        (∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
          ((C.fullPrescription T).links L hc hK).s dd.1) *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
    paperNeedOf hn C L hc hK hn2 hT root K a b z := by
  unfold paperNeedOf
  exact div_le_div_of_nonneg_right
    (need_ge _ _ (fun i => ((C.fullPrescription T).links L hc hK).pos i)
      (ledger_m_nonneg C L hc hK) root hz hz1) J_pos'.le

/-- The wall term of the scalar inequality on the paper diagram of the retention `K`, with wall
prices `wallOf` counted at walls of cut above `2 + η`. -/
def wallTermOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v})
    (wallOf : (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ) (z : ℝ) : ℝ :=
  ∑ k ∈ allWallKeys (Ret d hn K htop hsingle).cells
      (paperTests hn (keep := K) (htop := htop) (hsingle := hsingle) C L hc hK hn2 hT root),
    bigWall x root z k.2 (wallOf k) * PrimaryFlow.Program.volumeCap x root z k.2

theorem wallTermOf_nonneg (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v})
    (wallOf : (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wallOf k)
    {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ wallTermOf hn C L hc hK hn2 hT root K htop hsingle wallOf z :=
  sum_nonneg fun k _ => bigWall_cap_nonneg x root hz hz1 k.2 (wnn k)

theorem wallTermOf_anti (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v})
    (wallOf : (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wallOf k)
    {z w : ℝ} (hz : 0 ≤ z) (hzw : z ≤ w) (hw : w ≤ 1) :
    wallTermOf hn C L hc hK hn2 hT root K htop hsingle wallOf w ≤
      wallTermOf hn C L hc hK hn2 hT root K htop hsingle wallOf z :=
  sum_le_sum fun k _ => bigWall_cap_anti x root k.2 (wnn k) hz hzw hw

/-- **The threshold need with special walls**, in units of `J`: the paper's need plus the wall
term and the rule (iii) budgets of the retention. -/
def specialNeedOf (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}) (z : ℝ) : ℝ :=
  paperNeedOf hn C L hc hK hn2 hT root K htop hsingle z +
    (wallTermOf hn C L hc hK hn2 hT root K htop hsingle (wallOf K htop hsingle) z +
      budgetOf K htop hsingle) / Column.J

variable {hn C L hc hK} in
theorem specialNeed_anti (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    {wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ}
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z w : ℝ} (hz : 0 ≤ z)
    (hzw : z ≤ w) (hw : w ≤ 1) :
    specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf K a b w ≤
      specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf K a b z := by
  unfold specialNeedOf
  refine add_le_add (paperNeedOf_antitone hn C L hc hK hn2 hT root K a b hz hzw hw)
    (div_le_div_of_nonneg_right (add_le_add ?_ le_rfl) J_pos'.le)
  exact wallTermOf_anti hn C L hc hK hn2 hT root K a b (wallOf K a b) (wnn K a b) hz hzw hw

variable {hn C L hc hK} in
theorem specialNeed_ge (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    {wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ}
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    {budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ}
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b)
    (K : Finset (Fin n) → Prop) (a : K univ) (b : ∀ v, K {v}) {z : ℝ} (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    ((Column.J:ℝ) * (-(∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
        ((C.fullPrescription T).links L hc hK).s dd.1)) +
      ∑ U : Finset (Cities n), (Column.J:ℝ) *
        (∑ dd : Dir (Fin ((C.fullPrescription T).links L hc hK).count),
          ((C.fullPrescription T).links L hc hK).s dd.1) *
        min ((cutSum (splitPoint x root) U - 2) / 2) 0) / Column.J ≤
    specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf K a b z := by
  unfold specialNeedOf
  have h1 := paperNeedOf_ge hn C L hc hK hn2 hT root K a b hz hz1
  have h2 : 0 ≤ (wallTermOf hn C L hc hK hn2 hT root K a b (wallOf K a b) z + budgetOf K a b) /
      Column.J :=
    div_nonneg (add_nonneg (wallTermOf_nonneg hn C L hc hK hn2 hT root K a b (wallOf K a b)
      (wnn K a b) hz hz1) (bnn K a b)) J_pos'.le
  linarith

/-- **The table for the need with special walls**, on the retention of the downward process with
any rule: for every integrable majorant `g` of the need and every `ε > 0` there is a table
dominating the need on `(0,1]` with `tab.average ≤ ∫₀¹ g + ε`. -/
theorem specialNeed_table (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (R₀ : RetRule n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b)
    (g : ℝ → ℝ) (hg : IntervalIntegrable g MeasureTheory.volume 0 1)
    (hfg : ∀ z ∈ Set.Ioo (0:ℝ) 1, specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤ g z)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf
        (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
          tab.value z) ∧
      tab.average ≤ (∫ z in (0:ℝ)..1, g z) + ε :=
  fam_table (procKeep x root R₀) (procKeep_top x root R₀) (procKeep_single x root R₀)
    (keepBreaks x root) (fun _ _ hzw hfree => procKeep_const x root R₀ hzw hfree)
    (specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf)
    (fun K a b _ _ hz hzw hw => specialNeed_anti hn2 hT root wnn budgetOf K a b hz hzw hw)
    _ (fun _ hz => specialNeed_ge hn2 hT root wnn bnn _ _ _ hz.1 hz.2) g hg hfg hε

/-- **The payment side's §8 obligation with special walls**: an integrable majorant of the need
with special walls (in units of `J`) whose integral is at most `X`. In the draft `X` bounds the
average of `C_r + L + G_η + Z_η` over the threshold (Lemma head:cover). -/
def SpecialNeedBound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (R₀ : RetRule n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ) (X : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, IntervalIntegrable g MeasureTheory.volume 0 1 ∧
    (∀ z ∈ Set.Ioo (0:ℝ) 1, specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤ g z) ∧
    (∫ z in (0:ℝ)..1, g z) ≤ X

theorem specialNeed_table_of_bound (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (R₀ : RetRule n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    (bnn : ∀ K a b, 0 ≤ budgetOf K a b) {X : ℝ}
    (hX : SpecialNeedBound hn C L hc hK hn2 hT root R₀ wallOf budgetOf X) {ε : ℝ} (hε : 0 < ε) :
    ∃ tab : Retention.Table,
      (∀ z ∈ Set.Ioc (0:ℝ) 1, specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf
        (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
          tab.value z) ∧
      tab.average ≤ X + ε := by
  obtain ⟨g,hg,hfg,hint⟩ := hX
  obtain ⟨tab,hdom,havg⟩ := specialNeed_table hn C L hc hK hn2 hT root R₀ wallOf wnn budgetOf bnn
    g hg hfg hε
  exact ⟨tab,hdom,by linarith⟩

/-- **Purchases with special walls of all three rules on the retention of the downward process.**
At a threshold `z ∈ (0,1)`, with a table dominating the need with special walls at `z`, the paper
diagram of the process retention satisfies `OnFlows`, given the wall certificates of rules (i),
(ii) and (iii) on that diagram whose rule (i) and (ii) prices are bounded by the wall prices
`wallOf` at every large special-wall row, whose rule (iii) budgets add up to at most `budgetOf`,
and the signed input. -/
theorem procRulesFlows (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) (R₀ : RetRule n)
    (wallOf : ∀ (K : Finset (Fin n) → Prop) (htop : K univ) (hsingle : ∀ v, K {v}),
      (Ret d hn K htop hsingle).Node × Finset (Cities n) → ℝ)
    (wnn : ∀ K a b k, 0 ≤ wallOf K a b k)
    (budgetOf : ∀ K : Finset (Fin n) → Prop, K univ → (∀ v, K {v}) → ℝ)
    {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hdom : specialNeedOf hn C L hc hK hn2 hT root wallOf budgetOf
      (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z) z ≤
        tab.value z)
    {Aux : Type} [Fintype Aux]
    (sps : Aux → Special (paperDiag hn (keep := procKeep x root R₀ z)
      (htop := procKeep_top x root R₀ z) (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT
      root))
    {m₁ m₂ m₃ : ℕ}
    (walls1 : Fin m₁ → RuleOne (paperDiag hn (keep := procKeep x root R₀ z)
      (htop := procKeep_top x root R₀ z) (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT
      root) (paperPool hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
      (hsingle := procKeep_single x root R₀ z) C L hc hK hT root) sps)
    (walls2 : Fin m₂ → RuleTwo (paperDiag hn (keep := procKeep x root R₀ z)
      (htop := procKeep_top x root R₀ z) (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT
      root) (paperTests hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
      (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT root) sps x c)
    (walls3 : Fin m₃ → RuleThreeWall (paperDiag hn (keep := procKeep x root R₀ z)
      (htop := procKeep_top x root R₀ z) (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT
      root) (paperTests hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
      (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT root) sps x c)
    (assign : ∀ r : Rows (paperTests hn (keep := procKeep x root R₀ z)
        (htop := procKeep_top x root R₀ z) (hsingle := procKeep_single x root R₀ z) C L hc hK hn2
        hT root), r.snd.val.wallSize = 1 →
      (∃ Dw ∈ procWalls x root R₀ z,
        outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r \
        inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r = Family.lift Dw) →
      2 + Retention.eta z < cutSum (splitPoint x root)
        (outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r \
        inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r) →
      (∃ t, r.fst = (walls1 t).q ∧
        outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r \
        inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r =
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.node
            ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells.child (walls1 t).q (walls1 t).w) ∧
        (walls1 t).price ≤ wallOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z) (r.fst,
            outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells r \
            inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells r)) ∨
      (∃ t, r.fst = (walls2 t).q ∧
        outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r \
        inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r =
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.node
            ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells.child (walls2 t).q (walls2 t).w) ∧
        (walls2 t).price ≤ wallOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z) (r.fst,
            outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells r \
            inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells r)) ∨
      (∃ t, r.fst = (walls3 t).q ∧
        outer (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r \
        inner (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
          (procKeep_single x root R₀ z)).cells r =
          (Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
            (procKeep_single x root R₀ z)).cells.node
            ((Ret d hn (procKeep x root R₀ z) (procKeep_top x root R₀ z)
              (procKeep_single x root R₀ z)).cells.child (walls3 t).q (walls3 t).w)))
    (hbudget : ∑ t, (walls3 t).budget ≤
      budgetOf (procKeep x root R₀ z) (procKeep_top x root R₀ z) (procKeep_single x root R₀ z))
    (est : ((paperDiag hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
      (hsingle := procKeep_single x root R₀ z) C L hc hK hn2 hT root).withAux
      (paperOffer hn (keep := procKeep x root R₀ z) (htop := procKeep_top x root R₀ z)
        (hsingle := procKeep_single x root R₀ z) C L hc hK hT root)
      (fun a => (sps a).col c)).ProjAt c) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  have hz0 : 0 ≤ z := hz.1.le
  refine paperAllRulesFlows hn C L hc hK hn2 hT root hz sps
    (fun k => bigWall x root z k.2 (wallOf (procKeep x root R₀ z) (procKeep_top x root R₀ z)
      (procKeep_single x root R₀ z) k))
    (fun k => bigWall_nonneg x root z k.2 (wnn _ _ _ k))
    (procWalls x root R₀ z) (fun q w => proc_child_cut hn hx root R₀ hz0 q w)
    walls1 walls2 walls3 ?_ est ?_
  · intro r one hw large
    rcases assign r one hw large with ⟨t,hq,hwall,hprice⟩|⟨t,hq,hwall,hprice⟩|⟨t,hq,hwall⟩
    · exact .inl ⟨t,hq,hwall,by rw [bigWall_of_lt x root _ large]; exact hprice⟩
    · exact .inr (.inl ⟨t,hq,hwall,by rw [bigWall_of_lt x root _ large]; exact hprice⟩)
    · exact .inr (.inr ⟨t,hq,hwall⟩)
  · have hJ := J_pos'
    have h := mul_le_mul_of_nonneg_left hdom hJ.le
    unfold specialNeedOf paperNeedOf wallTermOf at h
    rw [mul_add,mul_div_cancel₀ _ hJ.ne',mul_div_cancel₀ _ hJ.ne'] at h
    linarith [hbudget]
