import CloudCoverCanonicalChoice
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All printed labels and costs are invariant under relabeling
the groups. Each pair of occurrences is relabeled together. -/
noncomputable section
namespace Reservations.Paper.DirectedLP.PhysicalData
open Finset TSPGap Cover Cover.CycleTree Purchase
open scoped Classical
set_option maxHeartbeats 1550000
set_option maxRecDepth 8800

variable {n : ℕ} {I K E : Type} {G : Groups n I K}
    {A : Physical G E} {f : Physical.Sides (n := n) (I := I)}

def relabel (G : Groups n I K) (π : Equiv.Perm I) : Groups n I K where
  left i := G.left (π i)
  right i := G.right (π i)
  repair i := G.repair (π i)
  extra := G.extra

theorem relabel_spans (π : Equiv.Perm I) {X : Set (Fin n)} (h : Spans G X) :
    Spans (relabel G π) X := by
  induction h with
  | singleton v => exact .singleton v
  | merge i _ _ l r m a b =>
    apply Spans.merge (π.symm i) a b
    · simpa [relabel] using l
    · simpa [relabel] using r
    simpa [relabel] using m

theorem relabel_loopless (π : Equiv.Perm I) (h : G.Loopless) :
    (relabel G π).Loopless :=
  ⟨fun i => h.1 (π i),fun i => h.2.1 (π i),fun i => h.2.2.1 (π i),h.2.2.2⟩

theorem relabel_open (π : Equiv.Perm I) (h : ∀ i x y, Relation.ReflTransGen (Open G i) x y) :
    ∀ i x y, Relation.ReflTransGen (Open (relabel G π) i) x y := by
  intro i x y
  have reach := h (π i) x y
  induction reach with
  | refl => exact .refl
  | tail _ e ih =>
    apply ih.tail
    rcases e with ⟨j,hj,eq⟩|extra
    · refine .inl ⟨π.symm j,fun ne => hj ((π.symm_apply_eq.mp ne)),?_⟩
      simpa [relabel] using eq
    exact .inr extra

theorem relabel_minimum [Fintype I] (π : Equiv.Perm I) (c : Edge n → ℝ) :
    (relabel G π).minimum c = G.minimum c :=
  Equiv.sum_comp π (fun i => c (G.repair i))

theorem relabel_physical [Fintype I] [Fintype K] (π : Equiv.Perm I) (c : Edge n → ℝ) :
    (relabel G π).physical c = G.physical c := by
  unfold Groups.physical
  exact congrArg (· + ∑ k, c (G.extra k))
    (congrArg₂ (· + ·) (Equiv.sum_comp π (fun i => c (G.left i)))
      (Equiv.sum_comp π (fun i => c (G.right i))))

variable {m : ℕ} {u : Grouped} {H : Groups n (Fin m) K} [Fintype K]

def rename (π : Equiv.Perm (Fin m)) (p : Displayed H u) : Displayed (relabel H π) u where
  d i := p.d (π i.1,i.2)
  inj := by
    rintro ⟨i,b⟩ ⟨j,c⟩ eq
    have h : (π i,b) = (π j,c) := p.inj eq
    exact Prod.ext (π.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  rows := by
    let ρ := Equiv.prodCongr π (Equiv.refl Bool)
    have h : Lists (univ : Finset (Dir (Fin m))).toList ρ := by
      apply lists_of_nodup (nodup_toList _) ρ.injective
      exact fun i => iff_of_true (by simp) (ρ.surjective i)
    exact p.rows.trans (h.map (readRow H p.d))
  low i := p.low (π i)
  pos := p.pos
  extra := p.extra

end Reservations.Paper.DirectedLP.PhysicalData
#print axioms Reservations.Paper.DirectedLP.PhysicalData.rename
