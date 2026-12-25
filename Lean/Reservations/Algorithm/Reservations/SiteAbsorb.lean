import Reservations.OneConnector

/-!
# The base plan without a connector site

A connector site of Draft §12.5 is not an ordinary removal. Its two members must still be
attached, so the base plan of the connector family cannot simply drop the site: removing the
site's two links would disconnect its members. Instead `Plan.absorb P j` moves the two links
of removal `j` into the base graph and drops `j` from the ordinary list. It is again a plan,
with the same full graph, and its reservation tour loses exactly the saving of `j`.

At a realized site the three plans of the paper's recipe use only data already in the
realized plan, except for the anchor links and the displaced edge of the active plan:

* the kept pair is the mate link `a j` (the cheapest label between the members);
* when the connector is off on the first side, the kept link is the second link `b j` (the
  cheapest label from the partner to the principal component), so the plan is exactly the
  absorbed plan;
* when it is off on the second side, the kept link is the repair `alt j` (the cheapest label
  from the tested member to the principal component).
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m : ℕ}

theorem copies_succAbove (f : Fin (m+1) → Label n) (j : Fin (m+1)) :
    copies univ f = f j ::ₘ copies univ (fun i => f (j.succAbove i)) := by
  unfold copies
  rw [Fin.univ_succAbove m j]
  simp
  exact List.Perm.refl _

/-- Preservation of cut tests from membership alone. -/
theorem Preserves.of_mem {M N : Edges n} (h : ∀ e ∈ M, e ∈ N) : Preserves M N :=
  fun _ hn e he => hn e (h e he)

/-- Removal `j` absorbed into the base: its two links join the base graph. -/
def absorb (P : Plan n (m+1)) (j : Fin (m+1)) : Plan n m where
  G := P.G + {P.a j} + {P.b j}
  a := fun i => P.a (j.succAbove i)
  b := fun i => P.b (j.succAbove i)
  alt := fun i => P.alt (j.succAbove i)
  U := fun i => P.U (j.succAbove i)
  W := fun i => P.W (j.succAbove i)
  C := fun i => P.C (j.succAbove i)
  S := fun i => P.S (j.succAbove i)
  uv := fun i => P.uv _
  uc := fun i => P.uc _
  wc := fun i => P.wc _
  pair := fun i => P.pair _
  second := fun i => P.second _
  allowed := fun i e he => P.allowed _ e he
  cheap := fun i => P.cheap _
  earlier := fun i i' h => P.earlier _ _ (Fin.strictMono_succAbove j h)
  parts := fun i => by
    have g : Preserves (before P.G P.a P.b (j.succAbove i))
        (before (P.G + {P.a j} + {P.b j}) (fun i => P.a (j.succAbove i))
          (fun i => P.b (j.succAbove i)) i) := by
      apply Preserves.of_mem
      intro e he
      simp only [before,Multiset.mem_add,mem_copies,mem_Iio,Multiset.mem_singleton] at he ⊢
      rcases he with (hg|⟨l,hl,rfl⟩)|⟨l,hl,rfl⟩
      · exact .inl (.inl (.inl (.inl hg)))
      · by_cases hj : l = j
        · subst hj
          exact .inl (.inl (.inl (.inr rfl)))
        · obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq hj
          exact .inl (.inr ⟨l',Fin.succAbove_lt_succAbove_iff.mp hl,rfl⟩)
      · by_cases hj : l = j
        · subst hj
          exact .inl (.inl (.inr rfl))
        · obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq hj
          exact .inr ⟨l',Fin.succAbove_lt_succAbove_iff.mp hl,rfl⟩
    exact ⟨g.joined (P.parts _).1,g.joined (P.parts _).2.1,g.joined (P.parts _).2.2⟩
  loopless := by
    intro e he
    simp only [Multiset.mem_add,Multiset.mem_singleton] at he
    rcases he with (hg|rfl)|rfl
    · exact P.loopless e hg
    · exact P.no_loop j (.inl rfl)
    · exact P.no_loop j (.inr (.inl rfl))
  connected := by
    have g : Preserves (P.G + copies univ P.a + copies univ P.b)
        (P.G + {P.a j} + {P.b j} + copies univ (fun i => P.a (j.succAbove i)) +
          copies univ (fun i => P.b (j.succAbove i))) := by
      apply Preserves.of_mem
      intro e he
      rw [copies_succAbove P.a j,copies_succAbove P.b j] at he
      simp only [Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton] at he ⊢
      tauto
    exact g.connected P.connected

namespace absorb
variable (P : Plan n (m+1)) (j : Fin (m+1))

/-- The absorbed plan has the same full graph. -/
theorem full_eq : (P.absorb j).full = P.full := by
  change P.G + {P.a j} + {P.b j} + copies univ (fun i => P.a (j.succAbove i)) +
      copies univ (fun i => P.b (j.succAbove i)) = P.G + copies univ P.a + copies univ P.b
  rw [copies_succAbove P.a j,copies_succAbove P.b j,← Multiset.singleton_add,
    ← Multiset.singleton_add (P.b j)]
  abel

theorem rate_eq (x : Vec n) (i : Fin m) : (P.absorb j).rate x i = P.rate x (j.succAbove i) := rfl

/-- The reservation tour of the absorbed plan costs exactly the saving of `j` more. -/
theorem price_eq (x d : Vec n) :
    cost d (P.absorb j).full -
        ∑ i, both ((P.absorb j).rate x i) (d ((P.absorb j).alt i)) (d ((P.absorb j).a i))
          (d ((P.absorb j).b i)) =
      cost d P.full - ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)) +
        both (P.rate x j) (d (P.alt j)) (d (P.a j)) (d (P.b j)) := by
  rw [full_eq,Fin.sum_univ_succAbove (fun i => both (P.rate x i) (d (P.alt i)) (d (P.a i))
    (d (P.b i))) j]
  simp only [rate_eq]
  change _ - ∑ i : Fin m, both (P.rate x (j.succAbove i)) (d (P.alt (j.succAbove i)))
    (d (P.a (j.succAbove i))) (d (P.b (j.succAbove i))) = _
  ring

end absorb
end Reservations.Incidence.Plan
