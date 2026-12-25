import RecursiveTSP.Pricing

/-!
# Paying all restorations at a single discarded tail

For a fixed tail cell U, V is the set of cities outside U, including the
twin. The function ext is the mass from each city to U and x measures the
mass between cities outside U. The sets B t are the possibly overlapping
head sets of the rows retained in the partition argument. The index first
is the residual part, which contains the twin. No restoration is billed
there. At all other indices, p v records the last row whose head set
contains v. The stopping inequalities are explicit hypotheses.
-/

noncomputable section
namespace Reservations.Heads
open Finset

variable {V T : Type} [Fintype V] [Fintype T] [LinearOrder T]

def bucket (p : V → T) (t : T) : Finset V := univ.filter fun v => p v = t

omit [Fintype T] in
theorem mem_bucket {p : V → T} {v : V} {t : T} (h : v ∈ bucket p t) : p v = t :=
  (mem_filter.mp h).2

def incident (S : Finset V) (a : V → ℝ) := ∑ v ∈ S, a v

def flux [DecidableEq V] (x : V → V → ℝ) (S : Finset V) : ℝ :=
  ∑ v, ∑ w, if v ∈ S ∧ w ∉ S then x v w else 0

def oriented (x : V → V → ℝ) (p : V → T) : ℝ :=
  ∑ v, ∑ w, if p w < p v then x v w else 0

theorem sum_incident (p : V → T) (a : V → ℝ) :
    ∑ t, incident (bucket p t) a = ∑ v, a v := by
  simp only [incident, bucket, sum_filter]
  rw [sum_comm]
  simp

theorem sum_charges (p : V → T) (a : V → ℝ) (first : T)
    (h0 : ∀ v, p v = first → a v = 0) :
    ∑ t ∈ univ.erase first, incident (bucket p t) a = ∑ v, a v := by
  have hz : incident (bucket p first) a = 0 := by
    exact sum_eq_zero (fun v hv => h0 v (mem_filter.mp hv).2)
  rw [← sum_incident p a, ← add_sum_erase _ _ (mem_univ first), hz, zero_add]

variable [DecidableEq V]

omit [Fintype T] [LinearOrder T] in
theorem flux_nonneg {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w) (S : Finset V) :
    0 ≤ flux x S := by
  exact sum_nonneg fun v _ => sum_nonneg fun w _ => ite_nonneg (hx v w) le_rfl

/-- Summing cuts counts each link between parts exactly twice. -/
theorem sum_flux {x : V → V → ℝ} (hs : ∀ v w, x v w = x w v) (p : V → T) :
    ∑ t, flux x (bucket p t) = 2 * oriented x p := by
  let up := ∑ v, ∑ w, if p v < p w then x v w else 0
  have hu : up = oriented x p := by
    unfold up oriented
    rw [sum_comm]
    refine sum_congr rfl fun v _ => sum_congr rfl fun w _ => ?_
    rw [hs v w]
  rw [two_mul, ← hu]
  conv => rhs; arg 2; rw [hu]
  unfold up oriented flux
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  rw [sum_eq_single (p v)]
  · rcases lt_trichotomy (p v) (p w) with h | h | h
    · simp [bucket, h, h.not_gt, h.ne']
    · simp [bucket, h]
    · simp [bucket, h, h.not_gt, h.ne]
  · intro t _ ht
    simp [bucket, Ne.symm ht]
  · simp

/-- Last membership charges an oriented link to the later endpoint's
recorded row, regardless of overlaps between the original head sets. -/
theorem oriented_le {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w) (p : V → T)
    (first : T) (low : ∀ t, first ≤ t) (B : T → Finset V)
    (own : ∀ v, p v ≠ first → v ∈ B (p v))
    (last : ∀ t v, t ≠ first → v ∈ B t → t ≤ p v) :
    oriented x p ≤ ∑ t ∈ univ.erase first, flux x (B t) := by
  unfold oriented flux
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  have hn : ∀ t ∈ univ.erase first, 0 ≤ (if v ∈ B t ∧ w ∉ B t then x v w else 0) :=
    fun _ _ => ite_nonneg (hx v w) le_rfl
  by_cases h : p w < p v
  · have hp : p v ≠ first := (lt_of_le_of_lt (low _) h).ne'
    have hw : w ∉ B (p v) := fun h' => h.not_ge (last (p v) w hp h')
    rw [ite_eq_left h]
    simpa only [ite_eq_left (And.intro (own v hp) hw)] using
      single_le_sum hn (mem_erase.mpr ⟨hp, mem_univ (p v)⟩)
  · rw [ite_eq_right h]
    exact sum_nonneg hn

/-- The cut inequalities on the recorded partition control the sum of
overlapping row fluxes. The proof uses no disjointness of the sets B t. -/
theorem cut_lower {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {e : ℝ}
    (hu : ∑ v, ext v ≤ 2 + e)
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (p : V → T) (hp : Function.Surjective p) (first : T) (low : ∀ t, first ≤ t)
    (B : T → Finset V) (own : ∀ v, p v ≠ first → v ∈ B (p v))
    (last : ∀ t v, t ≠ first → v ∈ B t → t ≤ p v) :
    2 * (((univ.erase first).card : ℕ) : ℝ) ≤
      e + 2 * ∑ t ∈ univ.erase first, flux x (B t) := by
  have part : ∀ t, (bucket p t).Nonempty := by
    intro t
    obtain ⟨v, hv⟩ := hp t
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  have hc := sum_le_sum (s := univ) (fun t _ => cuts _ (part t))
  rw [sum_const, nsmul_eq_mul, sum_add_distrib, sum_incident, sum_flux hs] at hc
  have hcount : (((univ.erase first).card : ℕ) : ℝ) + 1 =
      ((univ : Finset T).card : ℝ) := by exact_mod_cast card_erase_add_one (mem_univ first)
  have hf := oriented_le hx p first low B own last
  linarith only [hu, hc, hcount, hf]

/-- The algebraic stopping bound. The case with no recorded rows uses
zero flux and consequently has no restoration. -/
theorem rate {e η F g : ℝ} (n : ℕ) (hη : 0 ≤ η) (hη' : η < 2) (hF : 0 ≤ F)
    (hc : 2 * (n : ℝ) ≤ e + 2 * F) (hs : 2 / (2-η) * F + g ≤ n) :
    g ≤ min (e / 2) (max 0 (e-η) / (2-η)) := by
  have hp : 0 < 2 - η := sub_pos.mpr hη'
  have hl : 1 ≤ 2 / (2-η) := (one_le_div hp).mpr (by linarith)
  have h1 := le_mul_of_one_le_left hF hl
  refine le_min (by linarith only [hc, hs, h1]) ?_
  by_cases hn : n = 0
  · simp only [hn, Nat.cast_zero] at hs
    exact (show g ≤ 0 by linarith only [hs, hF, h1]).trans
      (div_nonneg (le_max_left _ _) hp.le)
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hnη := le_mul_of_one_le_left hη hn'
  have h2 := mul_le_mul_of_nonneg_right hs hp.le
  rw [add_mul, mul_right_comm, div_mul_cancel₀ _ hp.ne'] at h2
  rw [le_div_iff₀ hp]
  exact le_trans (show g * (2-η) ≤ e-η by linarith only [hc, h2, hnη]) (le_max_right _ _)

/-- The restoration charge g_U for one discarded original tail. The charges
are indexed by their heads, so a volume purchased at an earlier row can be
billed to a later one. The stopping inequalities must include those earlier
purchases. -/
theorem restoration_bound {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {e η : ℝ}
    (hu : ∑ v, ext v ≤ 2 + e)
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (p : V → T) (hp : Function.Surjective p) (first : T) (low : ∀ t, first ≤ t)
    (B : T → Finset V) (own : ∀ v, p v ≠ first → v ∈ B (p v))
    (last : ∀ t v, t ≠ first → v ∈ B t → t ≤ p v)
    (charge : V → ℝ) (h0 : ∀ v, p v = first → charge v = 0)
    (hη : 0 ≤ η) (hη' : η < 2)
    (stop : ∀ t, t ≠ first →
      2 / (2-η) * flux x (B t) + incident (bucket p t) charge ≤ 1) :
    ∑ v, charge v ≤ min (e / 2) (max 0 (e-η) / (2-η)) := by
  have hcut := cut_lower hx hs ext hu cuts p hp first low B own last
  apply rate _ hη hη' (sum_nonneg fun _ _ => flux_nonneg hx _) hcut
  have h := sum_le_sum (s := univ.erase first)
    (fun t ht => stop t (mem_erase.mp ht).1)
  rw [sum_add_distrib, ← mul_sum, sum_charges p charge first h0,
    sum_const, nsmul_eq_mul, mul_one] at h
  exact h


/-- Construct the last-record partition from the overlapping sets themselves.
All rows with empty parts disappear by passing to the range of the recording
map. A previously bought portion counts at the last row containing its head. -/
theorem restoration_by_last_record {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {e η : ℝ}
    (hu : ∑ v, ext v ≤ 2 + e)
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (first : T) (low : ∀ t, first ≤ t)
    (B : T → Finset V) (twin : V) (anchor : ∀ t, twin ∉ B t)
    (buy : T → V → ℝ) (hn : ∀ t v, 0 ≤ buy t v)
    (hzero : ∀ v, buy first v = 0)
    (hbuy : ∀ t v, v ∉ B t → buy t v = 0)
    (hη : 0 ≤ η) (hη' : η < 2)
    (stop : ∀ t, t ≠ first →
      2 / (2-η) * flux x (B t) +
      (∑ v ∈ B t, ∑ u, if u ≤ t then buy u v else 0) ≤ 1) :
    (∑ u, ∑ v, buy u v) ≤ min (e / 2) (max 0 (e-η) / (2-η)) := by
  classical
  let rows (v : V) := insert first (univ.filter fun t => v ∈ B t)
  have ne (v : V) : (rows v).Nonempty := ⟨first, mem_insert_self _ _⟩
  let p (v : V) := (rows v).max' (ne v)
  have inrow : ∀ v, p v = first ∨ v ∈ B (p v) := by
    intro v
    have ht : p v ∈ rows v := max'_mem _ _
    rcases mem_insert.mp ht with h | h
    · exact .inl h
    · exact .inr (mem_filter.mp h).2
  have upper : ∀ t v, v ∈ B t → t ≤ p v := by
    intro t v hv
    exact le_max' _ t (mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _, hv⟩)))
  have before : ∀ t v, ¬t ≤ p v → buy t v = 0 :=
    fun t v h => hbuy t v (fun hv => h (upper t v hv))
  let P : V → Set.range p := fun v => ⟨p v, v, rfl⟩
  have onto : Function.Surjective P := by
    rintro ⟨_, v, rfl⟩
    exact ⟨v, rfl⟩
  let base : Set.range p := ⟨first, twin, (inrow twin).resolve_right (anchor _)⟩
  let heads : Set.range p → Finset V := fun t => B t.val
  have own : ∀ v, P v ≠ base → v ∈ heads (P v) := by
    intro v hv
    exact (inrow v).resolve_left (fun h => hv (Subtype.ext h))
  have last : ∀ t v, t ≠ base → v ∈ heads t → t ≤ P v :=
    fun t v _ hv => upper t.val v hv
  rw [sum_comm]
  refine restoration_bound hx hs ext hu cuts P onto base (fun t => low t.val)
    heads own last (fun v => ∑ u, buy u v) ?_ hη hη' ?_
  · intro v heq
    have h : p v = first := congrArg Subtype.val heq
    refine sum_eq_zero fun t _ => ?_
    by_cases ht : t = first
    · exact ht.symm ▸ hzero v
    exact before t v (by rw [h]; exact fun hh => ht (le_antisymm hh (low t)))
  · intro t ht
    have ht' : t.val ≠ first := fun h => ht (Subtype.ext h)
    refine le_trans (add_le_add_right ?_ _) (stop t.val ht')
    have sub : bucket P t ⊆ B t.val := by
      intro v hv
      have heq := mem_bucket hv
      have hd := own v (fun h => ht (heq.symm.trans h))
      rw [heq] at hd
      exact hd
    unfold incident
    calc
      _ = ∑ v ∈ bucket P t, ∑ u, if u ≤ t.val then buy u v else 0 := by
        refine sum_congr rfl fun v hv => sum_congr rfl fun u _ => ?_
        have h : p v = t.val := congrArg Subtype.val (mem_bucket hv)
        split
        · rfl
        · rename_i hnot
          exact before u v (by rw [h]; exact hnot)
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun v _ _ =>
        sum_nonneg fun u _ => ite_nonneg (hn u v) le_rfl)
end Reservations.Heads
#print axioms Reservations.Heads.restoration_by_last_record
