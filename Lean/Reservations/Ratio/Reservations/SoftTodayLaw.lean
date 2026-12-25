import Reservations.PathAtoms

/-!
# Pair distributions on paths and cycles

We use the actual witness vertices as indices. When deleting a vertex of
degree two, join its neighbors in the remaining graph. With at most one
neighbor we can use the same endpoint twice in the two-bit split.
-/
noncomputable section
namespace Reservations.Paths.Coupling
open Finset Classical Polygon Marginals
set_option maxHeartbeats 2200000
variable {V ι : Type} [DecidableEq V] [Fintype ι]

structure Law (V ι : Type) [Fintype ι] where
  w : ι → ℝ
  bit : V → ι → Bool
  nonneg : ∀ i, 0 ≤ w i
  unit : ∑ i, w i = 1

namespace Law
variable (L : Law V ι) (j : V) (δ : ι → ℝ) (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ L.w i)

def addBit (hδ : ∀ i, 0 ≤ δ i ∧ δ i ≤ L.w i) : Law V (ι × Bool) where
  w := fun p => if p.2 then δ p.1 else L.w p.1 - δ p.1
  bit := fun a p => if a = j then p.2 else L.bit a p.1
  nonneg := by
    rintro ⟨i,b⟩
    cases b <;> simp only [Bool.false_eq_true,↓reduceIte]
    · exact sub_nonneg.mpr (hδ i).2
    · exact (hδ i).1
  unit := by
    rw [Fintype.sum_prod_type]
    simpa only [Fintype.sum_bool,Bool.false_eq_true,↓reduceIte,add_sub_cancel] using L.unit

theorem old_mass {a : V} (ha : a ≠ j) :
    mass (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) = mass L.w (L.bit a) := by
  rw [mass,Fintype.sum_prod_type,mass]
  refine sum_congr rfl fun i _ => ?_
  cases he : L.bit a i <;> simp [addBit,ha,he]

theorem old_pair {a b : V} (ha : a ≠ j) (hb : b ≠ j) :
    pair (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) ((L.addBit j δ hδ).bit b) =
      pair L.w (L.bit a) (L.bit b) := by
  simp only [pair,mass,Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  by_cases he : L.bit a i = true <;> by_cases he' : L.bit b i = true <;>
    simp [addBit,ha,hb,he,he']

theorem new_mass :
    mass (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit j) = ∑ i, δ i := by
  simp [mass,Fintype.sum_prod_type,addBit]

theorem new_pair {a : V} (ha : a ≠ j) :
    pair (L.addBit j δ hδ).w ((L.addBit j δ hδ).bit a) ((L.addBit j δ hδ).bit j) =
      mass δ (L.bit a) := by
  simp [pair,mass,Fintype.sum_prod_type,addBit,ha]

end Law

structure MetricBits (x : V → ℝ) (d : V → V → ℝ) : Prop where
  symm : ∀ a b, d a b = d b a
  pivot : ∀ a b, a ≠ b → Compatible (x a) (x b) (d a b)
  trio : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → Compatible (d a b) (d a c) (d b c)
  bounds : ∀ a, 0 ≤ x a ∧ x a ≤ 1
  diag : ∀ a, d a a = 0

def Good (D : Finset V) (G : V → V → Prop) (x : V → ℝ) (d : V → V → ℝ) (L : Law V ι) :=
  (∀ a ∈ D, mass L.w (L.bit a) = x a) ∧
  ∀ a ∈ D, ∀ b ∈ D, G a b → pair L.w (L.bit a) (L.bit b) = (x a+x b-d a b)/2

def Realized (D : Finset V) (G : V → V → Prop) (x : V → ℝ) (d : V → V → ℝ) :=
  ∃ (ι : Type) (_ : Fintype ι) (L : Law V ι), Good D G x d L

def bridge (G : V → V → Prop) (j : V) (a b : V) := G a b ∨ (a ≠ b ∧ G j a ∧ G j b)

variable {D : Finset V} {G : V → V → Prop} {x : V → ℝ} {d : V → V → ℝ} {l r j : V}

omit [DecidableEq V] in
theorem MetricBits.same (hd : MetricBits x d) (a : V) :
    Compatible (x a) (x a) (d a a) := by
  rw [hd.diag]
  obtain ⟨h,k⟩ := hd.bounds a
  unfold Compatible
  constructor <;> [linarith; exact ⟨by linarith,by linarith,by linarith⟩]

omit [DecidableEq V] in
theorem MetricBits.double (hd : MetricBits x d) {a b : V} (ne : a ≠ b) :
    Compatible (d a a) (d a b) (d a b) := by
  rw [hd.diag]
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hd.pivot _ _ ne
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem lift (hd : MetricBits x d) (loop : ∀ a, ¬G a a) (sym : ∀ {a b}, G a b → G b a)
    (hl : l ∈ D.erase j) (hr : r ∈ D.erase j)
    (he : l ≠ r → G j l ∧ G j r) (hs : ∀ z ∈ D, G j z → z = l ∨ z = r)
    (h : Realized (D.erase j) (bridge G j) x d) :
    Realized D G x d := by
  obtain ⟨ι,inst,L,hv⟩ := h
  have hl' := (mem_erase.mp hl).1
  have hr' := (mem_erase.mp hr).1
  have hp : pair L.w (L.bit l) (L.bit r) = (x l+x r-d l r)/2 := by
    by_cases eq : l = r
    · subst r
      rw [hd.diag,pair]
      simp only [Bool.and_self]
      rw [hv.1 _ hl]
      ring
    exact hv.2 _ hl _ hr (.inr ⟨eq,he eq⟩)
  have lr : Compatible (x l) (x r) (d l r) := by
    by_cases eq : l = r
    · subst r; exact hd.same _
    exact hd.pivot _ _ eq
  have lrj : Compatible (d l r) (d l j) (d r j) := by
    by_cases eq : l = r
    · subst r; exact hd.double hl'
    exact hd.trio _ _ _ eq hl' hr'
  obtain ⟨δ,hδ,h₁,h₂,h₃⟩ := split_moments L.w (L.bit l) (L.bit r) L.nonneg L.unit
    (hv.1 _ hl) (hv.1 _ hr) hp lr (hd.pivot _ _ hl') (hd.pivot _ _ hr') lrj
  let M := L.addBit j δ hδ
  have hpair (a) (ha : a ∈ D) (he : G j a) :
      pair M.w (M.bit a) (M.bit j) = (x a+x j-d a j)/2 := by
    have hn : a ≠ j := fun hh => loop _ (hh ▸ he)
    unfold M
    rw [L.new_pair j δ hδ hn]
    rcases hs _ ha he with rfl|rfl
    · exact h₂
    · exact h₃
  refine ⟨ι × Bool,inferInstance,M,?_,?_⟩
  · intro a ha
    by_cases he : a = j
    · subst a
      exact (L.new_mass j δ hδ).trans h₁
    exact (L.old_mass j δ hδ he).trans (hv.1 _ (mem_erase.mpr ⟨he,ha⟩))
  intro a ha b hb he
  by_cases ha' : a = j
  · subst a
    rw [pair_symm,add_comm,hd.symm]
    exact hpair _ hb he
  by_cases hb' : b = j
  · subst b
    exact hpair _ ha (sym he)
  exact (L.old_pair j δ hδ ha' hb').trans (hv.2 _ (mem_erase.mpr ⟨ha',ha⟩)
    _ (mem_erase.mpr ⟨hb',hb⟩) (.inl he))

theorem after_bridge (_loop : ∀ a, ¬G a a) (sym : ∀ {a b}, G a b → G b a)
    (hj : j ∈ D) (degree : ∀ a ∈ D, (D.filter (G a)).card ≤ 2) :
    ∀ a ∈ D.erase j, ((D.erase j).filter (bridge G j a)).card ≤ 2 := by
  intro a ha
  have ha' := (mem_erase.mp ha).2
  by_cases h : G j a
  · have hn : a ∈ D.filter (G j) := mem_filter.mpr ⟨ha',h⟩
    have hj' : j ∈ D.filter (G a) := mem_filter.mpr ⟨hj,sym h⟩
    have sub : (D.erase j).filter (bridge G j a) ⊆
        (D.filter (G a)).erase j ∪ (D.filter (G j)).erase a := by
      intro b hb
      obtain ⟨hb,he⟩ := mem_filter.mp hb
      obtain ⟨nb,hb⟩ := mem_erase.mp hb
      rcases he with he | ⟨ne,_,he⟩
      · exact mem_union_left _ (mem_erase.mpr ⟨nb,mem_filter.mpr ⟨hb,he⟩⟩)
      exact mem_union_right _ (mem_erase.mpr ⟨ne.symm,mem_filter.mpr ⟨hb,he⟩⟩)
    refine (card_le_card sub).trans ((card_union_le _ _).trans ?_)
    rw [card_erase_of_mem hn,card_erase_of_mem hj']
    have h₁ := degree _ ha'
    have h₂ := degree _ hj
    omega
  refine le_trans (card_le_card ?_) (degree a ha')
  intro b hb
  obtain ⟨hb,he⟩ := mem_filter.mp hb
  exact mem_filter.mpr ⟨(mem_erase.mp hb).2,he.resolve_right (fun h' => h h'.2.1)⟩

theorem path_law (hd : MetricBits x d) (loop : ∀ a, ¬G a a) (sym : ∀ {a b}, G a b → G b a)
    (degree : ∀ a ∈ D, (D.filter (G a)).card ≤ 2) : Realized D G x d := by
  induction D using Finset.strongInductionOn generalizing G with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with h|⟨j,hj⟩
    · subst D
      exact ⟨Unit,inferInstance,⟨fun _ => 1, fun _ _ => false,fun _ => zero_le_one,by simp⟩,
        by simp [Good]⟩
    rcases (D.erase j).eq_empty_or_nonempty with h|⟨k,hk⟩
    · have only (v) (hv : v ∈ D) : v = j := by
        by_contra hn
        have h' : v ∈ D.erase j := mem_erase.mpr ⟨hn,hv⟩
        rw [h] at h'
        exact notMem_empty _ h'
      let L : Law V Bool :=
        ⟨fun b => if b then x j else 1-x j, fun _ b => b,
          fun _ => by split <;> [exact (hd.bounds _).1; exact sub_nonneg.mpr (hd.bounds _).2],by simp⟩
      refine ⟨Bool,inferInstance,L,?_,?_⟩
      · intro a ha
        rw [only a ha]
        simp [mass,L]
      intro a ha b hb he
      rw [only a ha,only b hb] at he
      exact (loop _ he).elim
    have hsm : ∀ {a b}, bridge G j a b → bridge G j b a := by
      rintro a b (e|⟨ne,h₁,h₂⟩)
      · exact .inl (sym e)
      exact .inr ⟨ne.symm,h₂,h₁⟩
    have H := ih _ (erase_ssubset hj) (G:=bridge G j)
      (fun a e => e.elim (loop a) (fun e => e.1 rfl)) hsm (after_bridge loop sym hj degree)
    have pick (a) (ha : a ∈ D.filter (G j)) : a ∈ D.erase j := by
      obtain ⟨ha,h⟩ := mem_filter.mp ha
      exact mem_erase.mpr ⟨fun he => loop j (he ▸ h),ha⟩
    rcases (D.filter (G j)).eq_empty_or_nonempty with z|⟨a,ha⟩
    · refine lift hd loop sym hk hk (fun hn => (hn rfl).elim) ?_ H
      intro b hb he
      have hz : b ∈ D.filter (G j) := mem_filter.mpr ⟨hb,he⟩
      rw [z] at hz
      exact (notMem_empty _ hz).elim
    have hs (b) (hb : b ∈ D) (he : G j b) : b ∈ D.filter (G j) := mem_filter.mpr ⟨hb,he⟩
    rcases lt_or_eq_of_le (degree _ hj) with h|h
    · refine lift hd loop sym (pick _ ha) (pick _ ha) (fun hn => (hn rfl).elim) ?_ H
      exact fun b hb he => .inl (card_le_one.mp (by omega : (D.filter (G j)).card ≤ 1)
        _ (hs b hb he) _ ha)
    obtain ⟨u,v,ne,eq⟩ := card_eq_two.mp h
    have hu : u ∈ D.filter (G j) := by rw [eq];simp
    have hv : v ∈ D.filter (G j) := by rw [eq];simp
    refine lift hd loop sym (pick _ hu) (pick _ hv)
      (fun _ => ⟨(mem_filter.mp hu).2,(mem_filter.mp hv).2⟩) ?_ H
    intro b hb he
    simpa only [eq,mem_insert,mem_singleton] using hs _ hb he

end Reservations.Paths.Coupling
#print axioms Reservations.Paths.Coupling.path_law
