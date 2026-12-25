import RecursiveTSP.GridTotals
import RecursiveTSP.Exposure

/-!
# Priority removals in each price interval

The live set consists of children of one actual merger, hence the interval
graph is on disjoint shores. A step records the two deleted children and
the component used for replacement. At every stage the maximum is over
all eligible triples in the live graph, including disconnected graphs.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x}

namespace Region
variable {R : Region d} {W : Finset (Shore n)}

theorem child_excess (R : Region d) (hx : x ∈ subtourLP n)
    {U : Shore n} (hu : U ∈ R.children) : 0 ≤ cutSum x U - 2 := by
  refine sub_nonneg.mpr (hx.2.2 U (R.mem_children.mp hu).1.nonempty ?_)
  intro h
  exact (R.child_of_mem hu).lt.2 (by rw [h]; exact subset_univ _)

theorem swap_between (U V : Shore n) : betweenEdges U V = betweenEdges V U := by
  ext e
  simp only [betweenEdges,mem_filter]
  constructor
  · rintro ⟨he,u,hu,v,hv,rfl⟩
    exact ⟨he,v,hv,u,hu,Sym2.eq_swap⟩
  · rintro ⟨he,v,hv,u,hu,rfl⟩
    exact ⟨he,u,hu,v,hv,Sym2.eq_swap⟩

def graph (R : Region d) : SimpleGraph (Shore n) where
  Adj U V := U ≠ V ∧ (betweenEdges U V ∩ d.F (R.level+1)).Nonempty
  symm := ⟨fun U V h => ⟨h.1.symm, by rw [swap_between]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Step (n : ℕ) where
  live : Finset (Shore n)
  U : Shore n
  V : Shore n
  C : Finset (Shore n)
  deriving Fintype

namespace Step

variable (s : Step n)

def rest := (s.live.erase s.U).erase s.V
def ends : Finset (Shore n) := {s.U, s.V}
def forbidden : Labels n := cutEdges s.U \ betweenEdges s.U (s.C.biUnion id)
def z (x : Sym2 (Fin n) → ℝ) := ∑ e ∈ betweenEdges s.U s.V, x e
def b (x : Sym2 (Fin n) → ℝ) := ∑ e ∈ s.forbidden \ betweenEdges s.U s.V, x e
def e (x : Sym2 (Fin n) → ℝ) := (cutSum x s.U - 2) + (cutSum x s.V - 2)
def rate (x : Sym2 (Fin n) → ℝ) := 1 - s.z x - s.b x

structure Available (R : Region d) : Prop where
  sub : s.live ⊆ R.children
  left : s.U ∈ s.live
  right : s.V ∈ s.live
  adj : R.graph.Adj s.U s.V
  comp : ∃ a ∈ s.rest, s.C = Exposure.component R.graph (s.live.erase s.U) s.V a
  touchU : ∃ b ∈ s.C, R.graph.Adj s.U b
  touchV : ∃ b ∈ s.C, R.graph.Adj s.V b

structure Eligible (R : Region d) : Prop extends s.Available R where
  test : 0.006 * (1 + 2 * s.b x + s.e x / 2) ≤ s.rate x

structure Choice (R : Region d) : Prop extends s.Eligible R where
  best : ∀ t : Step n, t.live = s.live → t.Eligible R → t.rate x ≤ s.rate x

variable {s : Step n}

theorem rest_sub (s : Step n) : s.rest ⊆ s.live :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem rest_strict (h : s.Available R) : s.rest ⊂ s.live :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset h.left)

theorem z_nonneg (s : Step n) (hx : x ∈ subtourLP n) : 0 ≤ s.z x :=
  sum_nonneg fun e _ => hx.1 e

def Eligible.removal (h : s.Eligible R) (hx : x ∈ subtourLP n) : Removal where
  s := R.price
  z := s.z x
  b := s.b x
  e := s.e x
  hs := (d.positive _).le
  hz := s.z_nonneg hx
  hb := sum_nonneg fun e _ => hx.1 e
  he := add_nonneg (R.child_excess hx (h.sub h.left)) (R.child_excess hx (h.sub h.right))
  test := h.test

theorem Choice.slow (h : s.Choice R) (hx : x ∈ subtourLP n) (hs : s.rate x < 0.2)
    {t : Step n} (ht : t.Available R) (hl : t.live = s.live)
    (hu : cutSum x t.U - 2 ≤ 0.2) (hv : cutSum x t.V - 2 ≤ 58) :
    0.8 < t.z x + t.b x := by
  by_contra! hm
  have hh := priority (t.z_nonneg hx) hm hu hv
  exact hs.not_ge (hh.1.trans (h.best t hl ⟨ht,hh.2⟩))

end Step

structure Schedule (R : Region d) (W : Finset (Shore n)) where
  steps : Finset (Step n)
  final : Finset (Shore n)
  selected : ∀ s ∈ steps, s.Choice R
  initial : ∀ s ∈ steps, s.live ⊆ W
  final_sub : final ⊆ W
  after : ∀ s ∈ steps, final ⊆ s.rest
  order : ∀ s ∈ steps, ∀ t ∈ steps, s ≠ t → t.live ⊆ s.rest ∨ s.live ⊆ t.rest
  cover : ∀ U ∈ W, U ∈ final ∨ ∃ s ∈ steps, U ∈ s.ends
  stop : ∀ s : Step n, s.live = final → ¬s.Eligible R

namespace Schedule

theorem exists_schedule (R : Region d) (W : Finset (Shore n)) : Nonempty (Schedule R W) := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    let pool := univ.filter fun s : Step n => s.live = W ∧ s.Eligible R
    by_cases h : pool.Nonempty
    · obtain ⟨q,hq,hmax⟩ := pool.exists_max_image (fun s => s.rate x) h
      obtain ⟨he,hel⟩ := (mem_filter.mp hq).2
      have hc : q.Choice R := ⟨hel,fun t ht ht' =>
        hmax _ (mem_filter.mpr ⟨mem_univ _,ht.trans he,ht'⟩)⟩
      subst W
      obtain ⟨p⟩ := ih q.rest (Step.rest_strict hel.toAvailable)
      refine ⟨⟨insert q p.steps,p.final,?_,?_,p.final_sub.trans q.rest_sub,?_,?_,?_,p.stop⟩⟩
      · intro s hs
        rcases mem_insert.mp hs with rfl | h'
        · exact hc
        · exact p.selected s h'
      · intro s hs
        rcases mem_insert.mp hs with rfl | h'
        · exact Subset.rfl
        · exact (p.initial s h').trans q.rest_sub
      · intro s hs
        rcases mem_insert.mp hs with rfl | h'
        · exact p.final_sub
        · exact p.after s h'
      · intro s hs t ht hne
        rcases mem_insert.mp hs with rfl | hs <;> rcases mem_insert.mp ht with rfl | ht
        · exact (hne rfl).elim
        · exact Or.inl (p.initial _ ht)
        · exact Or.inr (p.initial _ hs)
        · exact p.order _ hs _ ht hne
      · intro U hU
        by_cases he : U ∈ q.ends
        · exact Or.inr ⟨q,mem_insert_self _ _,he⟩
        have hrest : U ∈ q.rest := by
          simp only [Step.ends,mem_insert,mem_singleton,not_or] at he
          exact mem_erase.mpr ⟨he.2,mem_erase.mpr ⟨he.1,hU⟩⟩
        rcases p.cover U hrest with h | ⟨s,hs,h'⟩
        · exact Or.inl h
        · exact Or.inr ⟨s,mem_insert_of_mem hs,h'⟩
    · refine ⟨⟨∅,W,by simp,by simp,Subset.rfl,by simp,by simp,fun _ hu => Or.inl hu,?_⟩⟩
      exact fun t ht he => h ⟨t,mem_filter.mpr ⟨mem_univ _,ht,he⟩⟩

variable (q : Schedule R W)

def removal (hx : x ∈ subtourLP n) (s : ↥q.steps) : Removal :=
  (q.selected s s.property).toEligible.removal hx

theorem failed {t : Step n} (ht : t.Available R) (hl : t.live = q.final)
    {l : ℝ} (hb : t.b x ≤ l) (hm : l ≤ 0.013)
    (hu : cutSum x t.U - 2 ≤ 0.2) (hv : cutSum x t.V - 2 ≤ 58) :
    1 - t.z x < 0.006 + 1.012*l + 0.003*t.e x ∧ 0.8 < t.z x :=
  failed_test hb hm hu hv (lt_of_not_ge fun h => q.stop t hl ⟨ht,h⟩)

end Schedule
end Region

structure Schedules (d : Grid c x) (hx : x ∈ subtourLP n) where
  localPlan : ∀ R : d.Region, Region.Schedule R R.children

namespace Schedules

def make (d : Grid c x) (hx : x ∈ subtourLP n) : Schedules d hx :=
  ⟨fun R => (Region.Schedule.exists_schedule R R.children).some⟩

variable {hx : x ∈ subtourLP n} (P : Schedules d hx)

abbrev Site := Σ R : d.Region, ↥(P.localPlan R).steps
def m := Fintype.card P.Site
/-- Reverse the removal order within each region and process lower prices first.
Sites with equal priorities in different regions can be ordered arbitrarily. -/
def key (i : P.Site) : ℤ ×ₗ ℕ ×ₗ Fin P.m :=
  toLex (i.1.level, toLex (i.2.val.live.card, Fintype.equivFin P.Site i))

abbrev ordering : LinearOrder P.Site := LinearOrder.lift' P.key (by
  intro i j h
  exact (Fintype.equivFin P.Site).injective
    (congrArg (fun k : ℤ ×ₗ ℕ ×ₗ Fin P.m => (ofLex (ofLex k).2).2) h))

def enum : Fin P.m ≃ P.Site :=
  letI := P.ordering
  (Fintype.orderIsoFinOfCardEq P.Site rfl).toEquiv

def step (j : Fin P.m) : Region.Step n := (P.enum j).2.val
def site (j : Fin P.m) : d.Region := (P.enum j).1
def p (j : Fin P.m) : Removal := (P.localPlan (P.site j)).removal hx (P.enum j).2

theorem rank {i j : Fin P.m} (h : i < j) :
    (P.site i).level < (P.site j).level ∨ ((P.site i).level = (P.site j).level ∧
      (P.step i).live.card ≤ (P.step j).live.card) := by
  let _ := P.ordering
  have hl : P.key (P.enum i) < P.key (P.enum j) :=
    (Fintype.orderIsoFinOfCardEq P.Site rfl).strictMono h
  rcases Prod.Lex.lt_iff.mp hl with h' | ⟨he,h'⟩
  · exact .inl h'
  · exact .inr ⟨he,(Prod.Lex.lt_iff.mp h').elim (fun h => h.le) (fun h => h.1.le)⟩

theorem site_price (j : Fin P.m) : (P.p j).s = (P.site j).price := rfl

theorem local_sum (R : d.Region) (f : Removal → ℝ) :
    (∑ j ∈ univ.filter (fun j => P.site j = R), f (P.p j)) =
      ∑ s : (P.localPlan R).steps, f ((P.localPlan R).removal hx s) := by
  rw [sum_filter]
  calc
    _ = ∑ z : P.Site, (if z.1 = R then f ((P.localPlan z.1).removal hx z.2) else 0) :=
      Fintype.sum_equiv P.enum _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_sigma, sum_eq_single R]
      · simp
      · intro S _ hs
        simp [hs]
      · simp

end Schedules
end RecursiveTSP.Price.Grid
