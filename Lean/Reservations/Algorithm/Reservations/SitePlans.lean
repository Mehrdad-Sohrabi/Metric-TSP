import Reservations.SiteAbsorb

/-!
# The plans of a connector site from realized data

`siteRewire P j N` is the plan with base graph `N` and the ordinary removals of `P` other
than `j`, as soon as every before-graph and the full graph of `P` are preserved.

At a site `j` the two deactivation plans of Draft lines 5325–5329 use only data that the
realized plan already carries, so they are built here without further hypotheses:

* `siteLeft`: the base gains `b j` (the partner's cheapest link to the principal component)
  and `a j` (the pair). As a multiset it is the absorbed base graph.
* `siteRight`: the base gains the repair `alt j` (the tested member's cheapest link to the
  principal component) and `a j`. The second link `b j` is no longer present. Its two ends
  are reconnected through the pair, the repair and the connectivity of the three parts of
  `j` at the time of `j` (`Plan.parts j`).
-/
noncomputable section
namespace Reservations.Incidence.Plan
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2000000
variable {n m : ℕ}

/-- Preservation when every edge is kept or has its two ends reconnected. -/
theorem Preserves.of_reach {M N : Edges n}
    (h : ∀ e ∈ M, e ∈ N ∨ ∀ u ∈ e, ∀ v ∈ e, (support N).Reachable u v) : Preserves M N := by
  intro A hn e he
  rcases h e he with hm|hr
  · exact hn e hm
  intro cross
  obtain ⟨u,hu,v,hv,huv⟩ := mem_cutEdges_iff''.mp cross
  have hu' : u ∈ e := huv ▸ Sym2.mem_mk_left u v
  have hv' : v ∈ e := huv ▸ Sym2.mem_mk_right u v
  obtain ⟨walk⟩ := hr u hu' v hv'
  obtain ⟨dart, -, h₁, h₂⟩ := walk.exists_boundary_dart {w | w ∈ A} hu (mem_compl.mp hv)
  exact hn _ dart.adj.1 (mem_cutEdges_iff''.mpr ⟨_,h₁,_,mem_compl.mpr h₂,rfl⟩)

/-- The plan with base `N` and the ordinary removals of `P` other than `j`. -/
def siteRewire (P : Plan n (m+1)) (j : Fin (m+1)) (N : Edges n)
    (h : ∀ i : Fin m, Preserves (before P.G P.a P.b (j.succAbove i))
      (before N (fun i => P.a (j.succAbove i)) (fun i => P.b (j.succAbove i)) i))
    (hc : Preserves (P.G + copies univ P.a + copies univ P.b)
      (N + copies univ (fun i => P.a (j.succAbove i)) +
        copies univ (fun i => P.b (j.succAbove i))))
    (hl : ∀ e ∈ N, ¬e.IsDiag) : Plan n m :=
  { P.absorb j with
    G := N
    loopless := hl
    connected := hc.connected P.connected
    parts := fun i => ⟨(h i).joined (P.parts _).1,(h i).joined (P.parts _).2.1,
      (h i).joined (P.parts _).2.2⟩ }

section Site
variable (P : Plan n (m+1)) (j : Fin (m+1))

/-- Edges of `P` other than those of `j` sit in the corresponding place of the reduced list. -/
theorem other_mem {i : Fin m} {l : Fin (m+1)} (hl : l < j.succAbove i) (hj : l ≠ j)
    (f : Fin (m+1) → Label n) :
    f l ∈ copies (Iio i) (fun i => f (j.succAbove i)) := by
  obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq hj
  exact mem_copies.mpr ⟨l',mem_Iio.mpr (Fin.succAbove_lt_succAbove_iff.mp hl),rfl⟩

theorem other_mem_univ {l : Fin (m+1)} (hj : l ≠ j) (f : Fin (m+1) → Label n) :
    f l ∈ copies univ (fun i => f (j.succAbove i)) := by
  obtain ⟨l',rfl⟩ := Fin.exists_succAbove_eq hj
  exact mem_copies.mpr ⟨l',mem_univ _,rfl⟩

/-- The two ends of the second link `b j` are reconnected in any graph that contains the
graph at the time of `j`, the pair `a j` and the repair `alt j`. -/
theorem second_reach {M : Edges n} (hM : ∀ e ∈ before P.G P.a P.b j, e ∈ M)
    (ha : P.a j ∈ M) (halt : P.alt j ∈ M) :
    ∀ u ∈ P.b j, ∀ v ∈ P.b j, (support M).Reachable u v := by
  have g : Preserves (before P.G P.a P.b j) M := Preserves.of_mem hM
  have jU := g.joined (P.parts j).1
  have jW := g.joined (P.parts j).2.1
  have jC := g.joined (P.parts j).2.2
  obtain ⟨w,hw,c,hc,hb⟩ := P.second j
  obtain ⟨u₁,hu₁,w₁,hw₁,ha'⟩ := P.pair j
  obtain ⟨u₂,hu₂,c₂,hc₂,halt'⟩ := P.allowed j _ (P.cheap j)
  have adj₁ : (support M).Adj w₁ u₁ := by
    refine ⟨?_,fun e => disjoint_left.mp (P.uv j) hu₁ (e ▸ hw₁)⟩
    change s(w₁,u₁) ∈ M
    rw [Sym2.eq_swap,← ha']
    exact ha
  have adj₂ : (support M).Adj u₂ c₂ := by
    refine ⟨?_,fun e => disjoint_left.mp (P.uc j) hu₂ (e ▸ hc₂)⟩
    change s(u₂,c₂) ∈ M
    rw [← halt']
    exact halt
  have wc : (support M).Reachable w c :=
    (jW w hw w₁ hw₁).trans (adj₁.reachable.trans ((jU u₁ hu₁ u₂ hu₂).trans
      (adj₂.reachable.trans (jC c₂ hc₂ c hc))))
  have ends : ∀ y ∈ P.b j, y = w ∨ y = c := by
    intro y hy
    rw [hb] at hy
    exact Sym2.mem_iff.mp hy
  intro u hu v hv
  rcases ends u hu with rfl|rfl <;> rcases ends v hv with rfl|rfl
  · exact SimpleGraph.Reachable.refl _
  · exact wc
  · exact wc.symm
  · exact SimpleGraph.Reachable.refl _

/-- The base graph when the connector is off on the first side. -/
def leftGraph := P.G + {P.b j} + {P.a j}

/-- The base graph when the connector is off on the second side. -/
def rightGraph := P.G + {P.alt j} + {P.a j}

theorem left_preserves (i : Fin m) :
    Preserves (before P.G P.a P.b (j.succAbove i))
      (before (leftGraph P j) (fun i => P.a (j.succAbove i)) (fun i => P.b (j.succAbove i)) i) := by
  apply Preserves.of_mem
  intro e he
  simp only [before,leftGraph,Multiset.mem_add,mem_copies,Multiset.mem_singleton] at he ⊢
  rcases he with (hg|⟨l,hl,rfl⟩)|⟨l,hl,rfl⟩
  · exact .inl (.inl (.inl (.inl hg)))
  · by_cases hj : l = j
    · subst hj
      exact .inl (.inl (.inr rfl))
    · exact .inl (.inr (mem_copies.mp (other_mem j (mem_Iio.mp hl) hj P.a)))
  · by_cases hj : l = j
    · subst hj
      exact .inl (.inl (.inl (.inr rfl)))
    · exact .inr (mem_copies.mp (other_mem j (mem_Iio.mp hl) hj P.b))

theorem right_preserves (i : Fin m) :
    Preserves (before P.G P.a P.b (j.succAbove i))
      (before (rightGraph P j) (fun i => P.a (j.succAbove i))
        (fun i => P.b (j.succAbove i)) i) := by
  apply Preserves.of_reach
  intro e he
  simp only [before,Multiset.mem_add,mem_copies] at he
  rcases he with (hg|⟨l,hl,rfl⟩)|⟨l,hl,rfl⟩
  · left
    simp only [before,rightGraph,Multiset.mem_add]
    exact .inl (.inl (.inl (.inl hg)))
  · left
    simp only [before,rightGraph,Multiset.mem_add,Multiset.mem_singleton]
    by_cases hj : l = j
    · subst hj
      exact .inl (.inl (.inr rfl))
    · exact .inl (.inr (other_mem j (mem_Iio.mp hl) hj P.a))
  · by_cases hj : l = j
    · subst hj
      right
      have hlt := mem_Iio.mp hl
      apply second_reach P l
      · intro e he
        simp only [before,rightGraph,Multiset.mem_add,mem_copies,Multiset.mem_singleton] at he ⊢
        rcases he with (hg|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩
        · exact .inl (.inl (.inl (.inl hg)))
        · have hk' := mem_Iio.mp hk
          exact .inl (.inr (mem_copies.mp (other_mem l (hk'.trans hlt) (ne_of_lt hk') P.a)))
        · have hk' := mem_Iio.mp hk
          exact .inr (mem_copies.mp (other_mem l (hk'.trans hlt) (ne_of_lt hk') P.b))
      · simp [before,rightGraph]
      · simp [before,rightGraph]
    · left
      simp only [before,rightGraph,Multiset.mem_add]
      exact .inr (other_mem j (mem_Iio.mp hl) hj P.b)

theorem left_full :
    Preserves (P.G + copies univ P.a + copies univ P.b)
      (leftGraph P j + copies univ (fun i => P.a (j.succAbove i)) +
        copies univ (fun i => P.b (j.succAbove i))) := by
  apply Preserves.of_mem
  intro e he
  rw [copies_succAbove P.a j,copies_succAbove P.b j] at he
  simp only [leftGraph,Multiset.mem_add,Multiset.mem_cons,Multiset.mem_singleton] at he ⊢
  tauto

theorem right_full :
    Preserves (P.G + copies univ P.a + copies univ P.b)
      (rightGraph P j + copies univ (fun i => P.a (j.succAbove i)) +
        copies univ (fun i => P.b (j.succAbove i))) := by
  apply Preserves.of_reach
  intro e he
  rw [copies_succAbove P.a j,copies_succAbove P.b j] at he
  simp only [Multiset.mem_add,Multiset.mem_cons] at he
  rcases he with (hg|ha|ha)|hb|hb
  · left
    simp only [rightGraph,Multiset.mem_add]
    exact .inl (.inl (.inl (.inl hg)))
  · left
    subst ha
    simp [rightGraph]
  · left
    simp only [rightGraph,Multiset.mem_add]
    exact .inl (.inr ha)
  · right
    subst hb
    apply second_reach P j
    · intro e he
      simp only [before,rightGraph,Multiset.mem_add,mem_copies] at he ⊢
      rcases he with (hg|⟨k,hk,rfl⟩)|⟨k,hk,rfl⟩
      · exact .inl (.inl (.inl (.inl hg)))
      · exact .inl (.inr (mem_copies.mp (other_mem_univ j (ne_of_lt (mem_Iio.mp hk)) P.a)))
      · exact .inr (mem_copies.mp (other_mem_univ j (ne_of_lt (mem_Iio.mp hk)) P.b))
    · simp [rightGraph]
    · simp [rightGraph]
  · left
    simp only [rightGraph,Multiset.mem_add]
    exact .inr hb

theorem left_loopless : ∀ e ∈ leftGraph P j, ¬e.IsDiag := by
  intro e he
  simp only [leftGraph,Multiset.mem_add,Multiset.mem_singleton] at he
  rcases he with (hg|rfl)|rfl
  · exact P.loopless e hg
  · exact P.no_loop j (.inr (.inl rfl))
  · exact P.no_loop j (.inl rfl)

theorem right_loopless : ∀ e ∈ rightGraph P j, ¬e.IsDiag := by
  intro e he
  simp only [rightGraph,Multiset.mem_add,Multiset.mem_singleton] at he
  rcases he with (hg|rfl)|rfl
  · exact P.loopless e hg
  · exact P.no_loop j (.inr (.inr rfl))
  · exact P.no_loop j (.inl rfl)

/-- The plan when the connector at `j` is off on the first side. -/
def siteLeft : Plan n m :=
  siteRewire P j (leftGraph P j) (left_preserves P j) (left_full P j) (left_loopless P j)

/-- The plan when the connector at `j` is off on the second side: `b j` swapped for `alt j`. -/
def siteRight : Plan n m :=
  siteRewire P j (rightGraph P j) (right_preserves P j) (right_full P j) (right_loopless P j)

/-- The kept links of the two deactivation plans never cross their tested side
(`OwnFixed` for these choices): `b j` misses the first member, `alt j` the second. -/
theorem own_left : P.b j ∉ cutEdges (P.U j) := P.away j

theorem own_right : P.alt j ∉ cutEdges (P.W j) := by
  obtain ⟨u,hu,c,hc,h⟩ := P.allowed j _ (P.cheap j)
  have hu' : u ∉ P.W j := fun h' => disjoint_left.mp (P.uv j) hu h'
  have hc' : c ∉ P.W j := fun h' => disjoint_left.mp (P.wc j) h' hc
  rw [h]
  simp only [mem_cutEdges_iff'',Sym2.eq_iff]
  aesop

/-- The kept pair crosses the first member (`Connectors.unique`). -/
theorem pair_cross : P.a j ∈ cutEdges (P.U j) := P.across j

end Site
end Reservations.Incidence.Plan
