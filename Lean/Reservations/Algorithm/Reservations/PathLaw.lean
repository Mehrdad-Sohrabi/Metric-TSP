import Reservations.PathAtoms

/-!
# Pair marginals on a noncrossing graph
The pair values at the two neighbors of an eliminated vertex are carried
through the filled graph. Lifting their joint distribution restores
the deleted vertex without changing any older pair probability.
-/
noncomputable section
namespace Reservations.Paths.Polygon
open Finset Classical Marginals
set_option maxHeartbeats 1800000

structure Distances (x : ℕ → ℝ) (d : ℕ → ℕ → ℝ) : Prop where
  symm : ∀ a b, d a b = d b a
  pivot : ∀ a b, a ≠ b → Compatible (x a) (x b) (d a b)
  trio : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Compatible (d a b) (d a c) (d b c)

variable {D : Finset ℕ} {G : ℕ → ℕ → Prop} {x : ℕ → ℝ} {d : ℕ → ℕ → ℝ}
  {ι : Type} [Fintype ι] {l r j : ℕ}

def Valid (D : Finset ℕ) (G : ℕ → ℕ → Prop) (x : ℕ → ℝ) (d : ℕ → ℕ → ℝ)
    (L : Law ι) :=
  (∀ a ∈ D, mass L.w (L.bit a) = x a) ∧
  ∀ a ∈ D, ∀ b ∈ D, G a b → pair L.w (L.bit a) (L.bit b) = (x a+x b-d a b)/2

theorem two_distribution (h : Distances x d) (hne : l ≠ r) :
    ∃ L : Law (Bool × Bool),
      mass L.w (L.bit l) = x l ∧ mass L.w (L.bit r) = x r ∧
      pair L.w (L.bit l) (L.bit r) = (x l+x r-d l r)/2 := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h.pivot l r hne
  let p := (x l+x r-d l r)/2
  let w (t : Bool × Bool) := if t.1 then (if t.2 then p else x l-p) else
    (if t.2 then x r-p else 1-x l-x r+p)
  have hh : ∀ t, 0 ≤ w t := by
    rintro ⟨a,b⟩
    cases a <;> cases b <;> simp only [w,p,Bool.false_eq_true,↓reduceIte] <;> linarith
  have hs : ∑ t, w t = 1 := by
    simp [w,Fintype.sum_prod_type]
  refine ⟨⟨w,fun a t => if a = l then t.1 else t.2,hh,hs⟩,?_⟩
  simp [mass,pair,w,Fintype.sum_prod_type,hne.symm,p]

theorem small (h : Outer D G) (hd : Distances x d) (hc : D.card ≤ 2) :
    ∃ L : Law (Bool × Bool), Valid D G x d L := by
  have hpair : ∃ l r, l ≠ r ∧ D ⊆ ({l,r} : Finset ℕ) := by
    rcases lt_or_eq_of_le hc with ht|he
    · by_cases hm : D.card = 0
      · exact ⟨0,1,by decide,by rw [card_eq_zero.mp hm]; exact empty_subset _⟩
      obtain ⟨a,rfl⟩ := card_eq_one.mp (by omega : D.card = 1)
      exact ⟨a,a+1,by omega,singleton_subset_iff.mpr (mem_insert_self _ _)⟩
    obtain ⟨a,b,hne,he⟩ := card_eq_two.mp he
    exact ⟨a,b,hne,he.subset⟩
  obtain ⟨l,r,hne,hs⟩ := hpair
  obtain ⟨L,hl,hr,hp⟩ := two_distribution hd hne
  have hv (a) (ha : a ∈ D) : a = l ∨ a = r := by
    simpa only [mem_insert,mem_singleton] using hs ha
  refine ⟨L,?_,?_⟩
  · intro a ha
    rcases hv a ha with rfl|rfl
    · exact hl
    · exact hr
  · intro a ha b hb he
    rcases hv a ha with rfl|rfl <;> rcases hv b hb with he'|he'
    · subst b; exact (h.1 _ he).elim
    · subst b; exact hp
    · subst b; rw [pair_symm,add_comm,hd.symm]; exact hp
    · subst b; exact (h.1 _ he).elim

theorem add_ear (h : Outer D G) (hd : Distances x d) (_hj : j ∈ D)
    (hl : l ∈ D.erase j) (hr : r ∈ D.erase j) (hne : l < r)
    (hs : ∀ z ∈ D, G j z → z = l ∨ z = r)
    (L : Law ι) (hv : Valid (D.erase j) (fill G l r) x d L) :
    ∃ M : Law (ι × Bool), Valid D G x d M := by
  have hl' := (mem_erase.mp hl).1
  have hr' := (mem_erase.mp hr).1
  have hp := hv.2 l hl r hr (.inr (.inl ⟨rfl,rfl⟩))
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := split_moments L.w (L.bit l) (L.bit r) L.nonneg L.unit
    (hv.1 _ hl) (hv.1 _ hr) hp (hd.pivot _ _ hne.ne) (hd.pivot _ _ hl')
    (hd.pivot _ _ hr') (hd.trio _ _ _ hne.ne hl' hr')
  let M := L.addBit j δ hδ
  have hpair (a) (ha : a ∈ D) (he : G j a) :
      pair M.w (M.bit a) (M.bit j) = (x a+x j-d a j)/2 := by
    have hn : a ≠ j := fun hh => h.1 _ (hh ▸ he)
    unfold M
    rw [L.new_pair j δ hδ hn]
    rcases hs _ ha he with rfl|rfl
    · exact h₂
    · exact h₃
  refine ⟨M,?_,?_⟩
  · intro a ha
    by_cases he : a = j
    · subst a
      exact (L.new_mass j δ hδ).trans h₁
    exact (L.old_mass j δ hδ he).trans (hv.1 _ (mem_erase.mpr ⟨he,ha⟩))
  intro a ha b hb he
  by_cases he' : a = j
  · subst a
    rw [pair_symm,add_comm,hd.symm]
    exact hpair _ hb he
  by_cases he'' : b = j
  · subst b
    exact hpair _ ha (h.2.1 _ _ he)
  exact (L.old_pair j δ hδ he' he'').trans (hv.2 _ (mem_erase.mpr ⟨he',ha⟩)
    _ (mem_erase.mpr ⟨he'',hb⟩) (.inl he))

theorem realize (h : Outer D G) (hd : Distances x d) :
    ∃ (ι : Type) (_ : Fintype ι) (L : Law ι), Valid D G x d L := by
  induction D using Finset.strongInductionOn generalizing G with
  | _ D ih =>
    by_cases hn : 3 ≤ D.card
    · obtain ⟨j,hj,l,hl,r,hr,hne,hs,h'⟩ := ear h hn
      obtain ⟨ι,inst,L,hv⟩ := ih _ (erase_ssubset hj) h'
      obtain ⟨M,hM⟩ := add_ear h hd hj hl hr hne hs L hv
      exact ⟨ι × Bool,inferInstance,M,hM⟩
    obtain ⟨L,hL⟩ := small h hd (by omega)
    exact ⟨Bool × Bool,inferInstance,L,hL⟩

end Reservations.Paths.Polygon
