import Reservations.CloudRestorePartition

/-! Last-record charge after excluding a family of connected sets.
Only a single representative of each set is needed. -/
noncomputable section
namespace Reservations.Heads
open Finset Classical
set_option maxHeartbeats 2200000
variable {V T : Type} [Fintype V] [Fintype T] [LinearOrder T] [DecidableEq V]

theorem restoration_partition {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {b η : ℝ} {k : ℕ}
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (p : V → T) (hp : Function.Surjective p) (first : T) (low : ∀ t, first ≤ t)
    (B : T → Finset V) (own : ∀ v, p v ≠ first → v ∈ B (p v))
    (last : ∀ t v, t ≠ first → v ∈ B t → t ≤ p v)
    (M : Finset T) (size : M.card ≤ k+1)
    (outside : incident (univ.filter fun v => p v ∉ M) ext ≤ b)
    (charge : V → ℝ) (h0 : ∀ v, p v = first → charge v = 0)
    (hη : 0 ≤ η) (hη' : η < 2)
    (stop : ∀ t, t ≠ first →
      2 / (2-η) * flux x (B t) + incident (bucket p t) charge ≤ 1) :
    ∑ v, charge v ≤ k + max 0 (b-1) := by
  have hcut := bucket_cut_bound hx hs ext cuts p hp M size outside
  have hf := oriented_le hx p first low B own last
  have hcount : (((univ.erase first).card : ℕ) : ℝ) + 1 =
      ((univ : Finset T).card : ℝ) := by exact_mod_cast card_erase_add_one (mem_univ first)
  have h := sum_le_sum (s := univ.erase first) (fun t ht => stop t (mem_erase.mp ht).1)
  rw [sum_add_distrib, ← mul_sum, sum_charges p charge first h0,
    sum_const, nsmul_eq_mul, mul_one] at h
  have hl : 1 ≤ 2 / (2-η) := (one_le_div (by linarith)).mpr (by linarith)
  have nn := sum_nonneg (s:=univ.erase first) (fun t _ => flux_nonneg hx (B t))
  linarith only [hcut,hf,hcount,h,le_mul_of_one_le_left nn hl]

theorem grouped_record {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ) {b η : ℝ} {k : ℕ}
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (first : T) (low : ∀ t, first ≤ t)
    (B : T → Finset V) (twin : V) (anchor : ∀ t, twin ∉ B t)
    (reps : Finset V) (size : reps.card ≤ k+1)
    (remote : ∀ A : Finset V,
      (∀ v ∈ A, ∀ w ∈ reps, ¬ ∀ t, v ∈ B t ↔ w ∈ B t) → incident A ext ≤ b)
    (buy : T → V → ℝ) (hn : ∀ t v, 0 ≤ buy t v)
    (hzero : ∀ v, buy first v = 0)
    (hbuy : ∀ t v, v ∉ B t → buy t v = 0)
    (hη : 0 ≤ η) (hη' : η < 2)
    (stop : ∀ t, t ≠ first →
      2 / (2-η) * flux x (B t) +
      (∑ v ∈ B t, ∑ u, if u ≤ t then buy u v else 0) ≤ 1) :
    (∑ u, ∑ v, buy u v) ≤ k + max 0 (b-1) := by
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
  refine restoration_partition hx hs ext cuts P onto base (fun t => low t.val)
    heads own last (reps.image P) (card_image_le.trans size) ?_
    (fun v => ∑ u, buy u v) ?_ hη hη' ?_
  · apply remote
    intro v hv w hw same
    have eq : rows w = rows v := by
      ext t
      simp only [rows,mem_insert,mem_filter,same]
    have he : P w = P v := by
      apply Subtype.ext
      change (rows w).max' (ne w) = (rows v).max' (ne v)
      exact le_antisymm
        (le_max' (rows v) _ ((Finset.ext_iff.mp eq _).mp (max'_mem _ _)))
        (le_max' (rows w) _ ((Finset.ext_iff.mp eq _).mpr (max'_mem _ _)))
    simp only [mem_filter,mem_image] at hv
    exact hv.2 ⟨w,hw,he⟩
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
#print axioms Reservations.Heads.grouped_record
