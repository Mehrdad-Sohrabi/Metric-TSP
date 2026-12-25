import Reservations.LaminarCells

/-!
# A deterministic tie rule for a largest-share descent

Among equal largest shares take the child containing the least city
in any of those children. Siblings are disjoint, so that child is
unique. The predicate depends only on which children maximize the
score, preserving the filtered-choice property used by the switch
argument.
-/
noncomputable section
namespace Reservations.Laminar.Family
open Finset
open scoped Classical
set_option maxHeartbeats 380000

variable {n : ℕ} (L : Family n) (w : Finset (Fin n) → ℝ) {p : L.Node}

def BestAt (p q : L.Node) : Prop :=
  q ∈ L.children p ∧ ∀ j ∈ L.children p, w j.val ≤ w q.val

def FirstAt (p q : L.Node) : Prop :=
  L.BestAt w p q ∧ ∃ u ∈ q.val,
    ∀ j, L.BestAt w p j → ∀ v ∈ j.val, u ≤ v

theorem firstAt_exists (hc : (L.children p).Nonempty) : ∃ q, L.FirstAt w p q := by
  let A := univ.filter fun u => ∃ j, L.BestAt w p j ∧ u ∈ j.val
  have ha : A.Nonempty := by
    obtain ⟨j,hj,hmax⟩ := (L.children p).exists_max_image (fun i => w i.val) hc
    obtain ⟨u,hu⟩ := L.ne _ j.property
    exact ⟨u,mem_filter.mpr ⟨mem_univ _,j,⟨hj,hmax⟩,hu⟩⟩
  obtain ⟨q,hq,hmem⟩ := (mem_filter.mp (A.min'_mem ha)).2
  exact ⟨q,hq,A.min' ha,hmem, fun j hj v hv =>
    A.min'_le v (mem_filter.mpr ⟨mem_univ _,j,hj,hv⟩)⟩

theorem firstAt_unique {i j : L.Node} (hi : L.FirstAt w p i) (hj : L.FirstAt w p j) :
    i = j := by
  obtain ⟨hi,u,hu,li⟩ := hi
  obtain ⟨hj,v,hv,lj⟩ := hj
  have he := le_antisymm (li j hj v hv) (lj i hi u hu)
  subst v
  by_contra h
  exact disjoint_left.mp (L.children_disjoint hi.1 hj.1 h) hu hv

def firstMax (hc : (L.children p).Nonempty) : L.Node := (L.firstAt_exists w hc).choose

theorem firstMax_first (hc : (L.children p).Nonempty) :
    L.FirstAt w p (L.firstMax w hc) := (L.firstAt_exists w hc).choose_spec

theorem firstMax_spec (hc : (L.children p).Nonempty) :
    L.firstMax w hc ∈ L.children p ∧ ∀ q ∈ L.children p, w q.val ≤ w (L.firstMax w hc).val :=
  (L.firstMax_first w hc).1

theorem firstMax_eq (hc : (L.children p).Nonempty) (f : Finset (Fin n) → ℝ)
    (he : ∀ i, L.BestAt f p i ↔ L.BestAt w p i) : L.firstMax f hc = L.firstMax w hc := by
  obtain ⟨hi,u,hu,least⟩ := L.firstMax_first f hc
  exact L.firstAt_unique w ⟨(he _).mp hi,u,hu,fun j hj => least j ((he j).mpr hj)⟩
    (L.firstMax_first w hc)

theorem firstMax_filtered (hc : (L.children p).Nonempty) (f : Finset (Fin n) → ℝ)
    (removed : Finset (Fin n) → Prop) (nn : ∀ U, 0 ≤ w U)
    (drop : ∀ U, f U = if removed U then -1 else w U)
    (ne : L.firstMax f hc ≠ L.firstMax w hc) :
    ∃ i ∈ L.children p, removed i.val ∧ ∀ j ∈ L.children p, w j.val ≤ w i.val := by
  by_contra no
  have good (i) (hi : L.BestAt w p i) : ¬ removed i.val :=
    fun bad => no ⟨i,hi.1,bad,hi.2⟩
  have le (U) : f U ≤ w U := by
    rw [drop]
    split
    · exact (by norm_num : (-1:ℝ) ≤ 0).trans (nn U)
    exact le_rfl
  refine ne (L.firstMax_eq w hc f ?_)
  intro i
  constructor
  · rintro ⟨hi,win⟩
    obtain ⟨j,hj⟩ := L.firstAt_exists w hc
    have best := win j hj.1.1
    rw [drop j.val,if_neg (good j hj.1)] at best
    exact ⟨hi,fun k hk => (hj.1.2 k hk).trans (best.trans (le i.val))⟩
  intro hi
  refine ⟨hi.1,fun j hj => ?_⟩
  rw [drop i.val,if_neg (good i hi)]
  exact (le j.val).trans (hi.2 j hj)

end Reservations.Laminar.Family
#print axioms Reservations.Laminar.Family.firstMax_filtered
#print axioms Reservations.Laminar.Family.firstMax_first
