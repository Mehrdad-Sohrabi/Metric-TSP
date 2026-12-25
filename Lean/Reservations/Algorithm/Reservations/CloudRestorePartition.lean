import Reservations.Heads

/-! # Restoration charged away from connected blocks

A block that stays on one side of every test belongs to a single
last-record bucket. Sum the cuts of all other buckets and of their
union. Every edge between buckets then occurs at most twice. -/
noncomputable section
namespace Reservations.Heads
open Finset Classical
set_option maxHeartbeats 1000000
variable {V T : Type} [Fintype V] [Fintype T] [LinearOrder T] [DecidableEq V]

omit [Fintype T] in
theorem remaining_flux {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (p : V → T) (M : Finset T) :
    flux x (univ.filter fun v => p v ∉ M) ≤ ∑ t ∈ M, flux x (bucket p t) := by
  unfold flux
  conv => lhs; rw [sum_comm]
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun v _ => ?_
  conv => rhs; rw [sum_comm]
  refine sum_le_sum fun w _ => ?_
  have nn : ∀ t ∈ M, 0 ≤ (if v ∈ bucket p t ∧ w ∉ bucket p t then x v w else 0) :=
    fun t _ => ite_nonneg (hx v w) le_rfl
  split
  · rename_i h
    have hv : p v ∈ M := by simpa using h.2
    have hw : p w ≠ p v := fun e => (mem_filter.mp h.1).2 (e.symm ▸ hv)
    rw [hs]
    exact le_trans (le_of_eq (ite_eq_left (And.intro
      (show v ∈ bucket p (p v) from mem_filter.mpr ⟨mem_univ _,rfl⟩)
      (show w ∉ bucket p (p v) from fun g => hw (mem_bucket g)))).symm)
      (single_le_sum nn hv)
  exact sum_nonneg nn

theorem bucket_cut_bound {x : V → V → ℝ} (hx : ∀ v w, 0 ≤ x v w)
    (hs : ∀ v w, x v w = x w v) (ext : V → ℝ)
    (cuts : ∀ S : Finset V, S.Nonempty → 2 ≤ incident S ext + flux x S)
    (p : V → T) (hp : Function.Surjective p) (M : Finset T)
    {k : ℕ} (size : M.card ≤ k+1) {b : ℝ}
    (outside : incident (univ.filter fun v => p v ∉ M) ext ≤ b) :
    ((univ : Finset T).card : ℝ) ≤ 1 + k + max 0 (b-1) + oriented x p := by
  have size' : (M.card : ℝ) ≤ k+1 := by exact_mod_cast size
  have flux_nn : 0 ≤ oriented x p :=
    sum_nonneg fun v _ => sum_nonneg fun w _ => ite_nonneg (hx v w) le_rfl
  by_cases empty : Mᶜ = ∅
  · have eq : M = univ := by rw [← compl_compl M,empty]; simp
    rw [eq] at size'
    linarith only [size',flux_nn,le_max_left (0:ℝ) (b-1)]
  obtain ⟨t,ht⟩ := nonempty_iff_ne_empty.mpr empty
  obtain ⟨v,hv⟩ := hp t
  have hc := cuts (univ.filter fun v => p v ∉ M)
    ⟨v,mem_filter.mpr ⟨mem_univ _,hv.symm ▸ mem_compl.mp ht⟩⟩
  have all := sum_le_sum (s:=Mᶜ) (fun u _ => cuts (bucket p u) (by
    obtain ⟨w,hw⟩ := hp u
    exact ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩))
  have own : (∑ u ∈ Mᶜ, incident (bucket p u) ext) =
      incident (univ.filter fun v => p v ∉ M) ext := by
    simp only [incident,bucket,sum_filter]
    rw [sum_comm]
    refine sum_congr rfl fun w _ => ?_
    rw [sum_ite_eq]
    simp
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,own] at all
  have total := sum_add_sum_compl M (fun t => flux x (bucket p t))
  rw [sum_flux hs] at total
  have count : (M.card:ℝ) + (Mᶜ.card:ℝ) = ((univ : Finset T).card:ℝ) := by
    exact_mod_cast (show M.card + Mᶜ.card = (univ : Finset T).card by simp)
  linarith only [size',hc,all,total,count,outside,remaining_flux hx hs p M,le_max_right (0:ℝ) (b-1)]

end Reservations.Heads
#print axioms Reservations.Heads.bucket_cut_bound
