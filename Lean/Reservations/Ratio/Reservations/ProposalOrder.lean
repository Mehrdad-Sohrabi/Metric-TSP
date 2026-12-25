import Reservations.ProposalCuts

/-!
# Topological order of simultaneous proposals
A minimal obstruction to a sink has one predecessor and one
successor at every vertex. The inclusion and witness rules force
the obstruction's regions to be disjoint. Their membership parts
contradict the subtour constraints.
-/
noncomputable section
namespace Reservations.Exterior.Proposals
open Finset TSPGap Admissible Exchange
open scoped Classical
set_option maxHeartbeats 3100000
set_option maxRecDepth 5400
variable {ι : Type*}
def Stuck (R : ι → ι → Prop) (S : Finset ι) := S.Nonempty ∧ ∀ i ∈ S, ∃ j ∈ S, R i j

theorem number {R : ι → ι → Prop} (D : Finset ι)
    (h : ∀ S ⊆ D, ¬Stuck R S) :
    ∃ r : ι → ℕ, ∀ i ∈ D, ∀ j ∈ D, R i j → r j < r i := by
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with hd|hd
    · subst D
      exact ⟨fun _ => 0,by simp⟩
    have he : ∃ i ∈ D, ∀ j ∈ D, ¬R i j := by
      by_contra! hn
      exact h D Subset.rfl ⟨hd,hn⟩
    obtain ⟨i,hi,hs⟩ := he
    obtain ⟨r,hr⟩ := ih (D.erase i) (erase_ssubset hi)
      (fun S hS => h S (hS.trans (erase_subset i D)))
    refine ⟨fun j => if j = i then 0 else r j+1,?_⟩
    intro u hu v hv huv
    have hne : u ≠ i := fun h => hs v hv (h ▸ huv)
    dsimp only
    rw [ite_eq_right hne]
    split
    · exact Nat.succ_pos _
    rename_i hn
    exact Nat.succ_lt_succ (hr u (mem_erase.mpr ⟨hne,hu⟩) v (mem_erase.mpr ⟨hn,hv⟩) huv)

structure Circuit (R : ι → ι → Prop) (S : Finset ι) (p : ι → ι) : Prop where
  nonempty : S.Nonempty
  pred : ∀ i ∈ S, p i ∈ S
  one : ∀ i ∈ S, ∀ j ∈ S, R i j ↔ i = p j
  alone : ∀ i ∈ S, ∀ j ∈ S, p i = p j → i = j

theorem circuit_of_stuck {R : ι → ι → Prop} {D : Finset ι}
    (hne : ∀ i ∈ D, ¬R i i) (hbad : Stuck R D) :
    ∃ S ⊆ D, ∃ p, Circuit R S p := by
  let B := D.powerset.filter (Stuck R)
  have hn : B.Nonempty := ⟨D,mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl,hbad⟩⟩
  obtain ⟨S,hS,hmin⟩ := B.exists_min_image Finset.card hn
  obtain ⟨hs,hb⟩ := mem_filter.mp hS
  have hh := mem_powerset.mp hs
  have ex (i : ι) : ∃ j : ι, i ∈ S → j ∈ S ∧ R j i ∧ ∀ k ∈ S, R j k → k = i := by
    by_cases hi : i ∈ S
    swap
    · exact ⟨i,fun h => (hi h).elim⟩
    obtain ⟨k,hk,hik⟩ := hb.2 i hi
    have hk' : k ≠ i := fun h => hne i (hh hi) (h ▸ hik)
    have hn' : (S.erase i).Nonempty := ⟨k,mem_erase.mpr ⟨hk',hk⟩⟩
    have ho : ¬Stuck R (S.erase i) := by
      intro hb'
      exact (not_le_of_gt (card_lt_card (erase_ssubset hi)))
        (hmin (S.erase i) (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset i S).trans hh),hb'⟩))
    have hs' : ∃ j ∈ S.erase i, ∀ l ∈ S.erase i, ¬R j l := by
      by_contra! h
      exact ho ⟨hn',h⟩
    obtain ⟨j,hj,hj'⟩ := hs'
    have hjs := (mem_erase.mp hj).2
    have force (l : ι) (hl : l ∈ S) (ht : R j l) : l = i :=
      by_contra fun h => hj' l (mem_erase.mpr ⟨h,hl⟩) ht
    obtain ⟨l,hl,ht⟩ := hb.2 j hjs
    exact ⟨j,fun _ => ⟨hjs,force l hl ht ▸ ht,force⟩⟩
  choose p hp using ex
  have hin : Set.InjOn p ↑S := by
    intro i hi j hj he
    apply ((hp i hi).2.2 j hj ?_).symm
    rw [he]
    exact (hp j hj).2.1
  have hall : S.image p = S := eq_of_subset_of_card_le
    (image_subset_iff.mpr (fun i hi => (hp i hi).1)) (card_image_of_injOn hin).ge
  refine ⟨S,hh,p,hb.1,fun i hi => (hp i hi).1,?_,fun i hi j hj => fun he => hin hi hj he⟩
  intro i hi j hj
  constructor
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp (show i ∈ S.image p by rwa [hall])
    exact congrArg p ((hp k hk).2.2 j hj h).symm
  rintro rfl
  exact (hp j hj).2.1

variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {r : Fin n}
  {D : Finset ι} {P I : ι → Shore n}

def Arrow (P I : ι → Shore n) (i j : ι) := P j ⊂ P i ∨ P j ⊆ I i

structure Witnesses (x : Sym2 (Fin n) → ℝ) (r : Fin n) (D : Finset ι)
    (P I : ι → Shore n) : Prop where
  region : ∀ i ∈ D, (P i).Nonempty
  nested : ∀ i ∈ D, ∀ j ∈ D, i ≠ j →
    Disjoint (P i) (P j) ∨ P j ⊂ P i ∨ P i ⊂ P j
  side : ∀ i ∈ D, Side x (P i) r (I i)
  decideCell : ∀ i ∈ D, ∀ j ∈ D, Disjoint (P i) (P j) →
    P j ⊆ I i ∨ P j ⊆ (P i ∪ I i)ᶜ

namespace Witnesses
variable (w : Witnesses x r D P I)
include w

theorem irrefl (i : ι) (hi : i ∈ D) : ¬Arrow P I i i := by
  rintro (h|h)
  · exact h.2 Subset.rfl
  obtain ⟨a,ha⟩ := w.region i hi
  exact disjoint_left.mp (w.side i hi).off (h ha) ha

theorem prec (hx : x ∈ subtourLP n) (i : ι) (hi : i ∈ D) (j : ι) (hj : j ∈ D)
    (h : Arrow P I i j) : ¬Arrow P I j i := by
  intro h'
  rcases h with h|h <;> rcases h' with h'|h'
  · exact h.2 h'.1
  · obtain ⟨a,ha⟩ := w.region j hj
    exact disjoint_left.mp (w.side j hj).off (h' (h.1 ha)) ha
  · obtain ⟨a,ha⟩ := w.region i hi
    exact disjoint_left.mp (w.side i hi).off (h (h'.1 ha)) ha
  exact no_mutual hx (w.side i hi) (w.side j hj) h' h

theorem no_cycle (hx : x ∈ subtourLP n) {S : Finset ι} (sub : S ⊆ D)
    {p : ι → ι} (c : Circuit (Arrow P I) S p) : False := by
  have hp (i : ι) (hi : i ∈ S) : Arrow P I (p i) i :=
    (c.one _ (c.pred i hi) i hi).mpr rfl
  have hpne (i : ι) (hi : i ∈ S) : p i ≠ i := fun h =>
    w.irrefl i (sub hi) (by simpa [h] using hp i hi)
  have small (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) : ¬P j ⊂ P i := by
    intro h
    have h' : Arrow P I (p i) j := (hp i hi).elim
      (fun h' => .inl (lt_trans h h')) (fun h' => .inr (h.1.trans h'))
    have he := (c.one _ (c.pred i hi) j hj).mp h'
    exact h.2 ((c.alone i hi j hj he) ▸ Subset.rfl)
  have apart (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (hne : i ≠ j) :
      Disjoint (P i) (P j) := (w.nested i (sub hi) j (sub hj) hne).resolve_right
    (fun h => h.elim (small i hi j hj) (small j hj i hi))
  have pin (i : ι) (hi : i ∈ S) : P i ⊆ I (p i) :=
    (hp i hi).resolve_left (small _ (c.pred i hi) i hi)
  have exclusive (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S)
      {v : Fin n} (hv : v ∈ P i) (hj' : v ∈ I j) : j = p i := by
    by_cases he : j = i
    · subst j
      exact (disjoint_left.mp (w.side i (sub hi)).off hj' hv).elim
    refine (c.one j hj i hi).mp (.inr ?_)
    exact (w.decideCell j (sub hj) i (sub hi) (apart j hj i hi he)).resolve_right
      fun h => (mem_compl.mp (h hv)) (mem_union_right _ hj')
  let A (i : ι) := (I (p i)).filter fun v => ∀ k ∈ S, v ∈ I k → k = p i ∨ k = i
  have ha (i : ι) (hi : i ∈ S) : (A i).Nonempty ∧ r ∉ A i := by
    obtain ⟨v,hv⟩ := w.region i (sub hi)
    exact ⟨⟨v,mem_filter.mpr ⟨pin i hi hv,fun j hj hj' => .inl (exclusive i hi j hj hv hj')⟩⟩,
      fun h => (w.side _ (sub (c.pred i hi))).root (mem_filter.mp h).1⟩
  have pairwise (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S) (ne : i ≠ j) :
      Disjoint (A i) (A j) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    have he : p i ≠ p j := fun he => ne (c.alone i hi j hj he)
    have h₁ := ((mem_filter.mp hv).2 _ (c.pred i hi) (mem_filter.mp hu).1).resolve_left he
    have h₂ := ((mem_filter.mp hu).2 _ (c.pred j hj) (mem_filter.mp hv).1).resolve_left he.symm
    exact w.prec hx i (sub hi) j (sub hj) ((c.one i hi j hj).mpr h₂.symm)
      ((c.one j hj i hi).mpr h₁.symm)
  refine no_partition hx c.nonempty A I (fun j => (P j ∪ I j)ᶜ) ha
    (fun i hi => (w.side i (sub hi)).small) pairwise ?_
  intro i hi u hu v hv
  obtain ⟨hu₀,hu'⟩ := mem_filter.mp hu
  by_cases hv₀ : v ∈ I (p i)
  · have he : ¬ ∀ k ∈ S, v ∈ I k → k = p i ∨ k = i :=
      fun he => hv (mem_filter.mpr ⟨hv₀,he⟩)
    push Not at he
    obtain ⟨j,hj,hv',hne,hne'⟩ := he
    refine ⟨j,hj,.inr ⟨hv',mem_compl.mpr fun h => ?_⟩⟩
    have hpj : p i ≠ p j := fun h => hne' (c.alone i hi j hj h).symm
    exact (mem_union.mp h).elim (fun hu => hpj (exclusive j hj _ (c.pred i hi) hu hu₀))
      (fun hu => (hu' j hj hu).elim hne hne')
  by_cases h : v ∈ P (p i)
  swap
  · exact ⟨p i,c.pred i hi,.inl ⟨hu₀,mem_compl.mpr fun he => (mem_union.mp he).elim h hv₀⟩⟩
  have hpi := c.pred i hi
  have hpp := c.pred _ hpi
  have he : p (p i) ≠ i := fun he =>
    w.prec hx _ (sub hpi) i (sub hi) (hp i hi) ((c.one i hi _ hpi).mpr he.symm)
  refine ⟨p (p i),hpp,.inr ⟨pin _ hpi h,mem_compl.mpr fun h' => ?_⟩⟩
  rcases mem_union.mp h' with h'|h'
  · exact he (c.alone _ hpp i hi (exclusive _ hpp _ hpi h' hu₀).symm)
  exact (hu' _ hpp h').elim (hpne _ hpi) he

theorem order (hx : x ∈ subtourLP n) :
    ∃ level : ι → ℕ, ∀ i ∈ D, ∀ j ∈ D, Arrow P I i j → level j < level i := by
  apply number
  intro S hS h
  obtain ⟨A,hA,p,hp⟩ := circuit_of_stuck (fun i hi => w.irrefl i (hS hi)) h
  exact w.no_cycle hx (hA.trans hS) hp

end Witnesses
end Reservations.Exterior.Proposals
#print axioms Reservations.Exterior.Proposals.Witnesses.order
