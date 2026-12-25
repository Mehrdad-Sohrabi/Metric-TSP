/-
Adapted from [GST26a] (`GSTmetric`), Mehrdad-Sohrabi/Metric-TSP, commit 70eaf8c0, Apache-2.0.
Modified price grid, cells and removal policy for the revised manuscript.
The component and finite ordering arguments adapt GridCharges, GridRanks,
GridHierarchy, GridRegions, Removals, Residual and SiteOrder.
-/
import Reservations.Incidence
import RecursiveTSP.Threshold
import RecursiveTSP.Bundles

noncomputable section
set_option maxHeartbeats 1300000

namespace Reservations
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
abbrev Piece (n : ℕ) := Finset (Fin n)

/-- The exact ratio and arbitrary admissible shift, including irrational data. -/
structure Bands {n : ℕ} (c x : Vec n) where
  u : ℝ
  hu : u ∈ Set.Ioo 1 1.07248769684326

namespace Bands
open RecursiveTSP.Price
variable {n : ℕ} {c x : Vec n} (d : Bands c x)
theorem factor : (1.07248769684326:ℝ) = (Column.mu:ℝ) := by
  norm_num [Column.mu,Column.rho]
def fromShift (c x : Vec n) (s : ℝ) (h : s ∈ Set.Ioo 1 (Column.mu:ℝ)) : Bands c x :=
  ⟨s,by rw [factor]; exact h⟩

def s (i : ℤ) : ℝ := 1.07248769684326^i * d.u
def F (i : ℤ) := low c (d.s i)

theorem positive (i : ℤ) : 0 < d.s i :=
  mul_pos (zpow_pos (by norm_num) _) (zero_lt_one.trans d.hu.1)

theorem succ (i : ℤ) : d.s (i+1) = 1.07248769684326*d.s i := by
  unfold s
  rw [zpow_add₀ (by norm_num : (1.07248769684326 : ℝ) ≠ 0), zpow_one]
  ring

theorem monotone : Monotone d.s := by
  intro i j hij
  exact mul_le_mul_of_nonneg_right (zpow_le_zpow_right₀ (by norm_num) hij)
    (zero_lt_one.trans d.hu.1).le

theorem F_mono : Monotone d.F := by
  intro i j hij e he
  exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans_le (d.monotone hij)⟩

theorem exists_interval (v : ℝ) (hv : 0 < v) :
    ∃ i : ℤ, d.s i ≤ v ∧ v < d.s (i+1) := by
  have hu := zero_lt_one.trans d.hu.1
  obtain ⟨i, h₁, h₂⟩ :=
    exists_mem_Ico_zpow (div_pos hv hu) (by norm_num : (1 : ℝ) < 1.07248769684326)
  exact ⟨i, (le_div_iff₀ hu).mp h₁, (div_lt_iff₀ hu).mp h₂⟩

def index (e : Sym2 (Fin n)) : ℤ :=
  if h : 0 < c e then (d.exists_interval (c e) h).choose else 0

theorem index_spec (e : Sym2 (Fin n)) (he : 0 < c e) :
    d.s (d.index e) ≤ c e ∧ c e < d.s (d.index e+1) := by
  rw [index, dite_eq_left he]
  exact (d.exists_interval (c e) he).choose_spec

theorem index_unique {e : Sym2 (Fin n)} {i : ℤ}
    (h₁ : d.s i ≤ c e) (h₂ : c e < d.s (i+1)) : d.index e = i := by
  obtain ⟨h₃,h₄⟩ := d.index_spec e ((d.positive i).trans_le h₁)
  rcases lt_trichotomy (d.index e) i with h | h | h
  · exact (not_lt.mpr ((d.monotone (by omega : d.index e + 1 ≤ i)).trans h₁) h₄).elim
  · exact h
  · exact (not_lt.mpr ((d.monotone (by omega : i + 1 ≤ d.index e)).trans h₃) h₂).elim

end Bands
end Reservations
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
variable {d : Bands c x} {i j : ℤ} {A B P X : Piece n} {r v w : Fin n}

def Cell (d : Bands c x) (i : ℤ) (A : Piece n) : Prop :=
  ∃ C : (edgeGraph (d.F i)).ConnectedComponent, A = compVerts C

theorem Cell.nonempty (h : d.Cell i A) : A.Nonempty := by
  obtain ⟨C,rfl⟩ := h
  exact compVerts_nonempty C

theorem Cell.reach (h : d.Cell i A) (hv : v ∈ A) (hw : w ∈ A) :
    (edgeGraph (d.F i)).Reachable v w := by
  obtain ⟨C,rfl⟩ := h
  exact SimpleGraph.ConnectedComponent.exact
    ((mem_compVerts.mp hv).trans (mem_compVerts.mp hw).symm)

theorem Cell.absorb (h : d.Cell i A) (hv : v ∈ A)
    (hw : (edgeGraph (d.F i)).Reachable v w) : w ∈ A := by
  obtain ⟨C,rfl⟩ := h
  exact mem_compVerts.mpr
    ((SimpleGraph.ConnectedComponent.sound hw).symm.trans (mem_compVerts.mp hv))

theorem Cell.mono (ha : d.Cell i A) (hb : d.Cell j B) (h : i ≤ j)
    (hv : v ∈ A) (hv' : v ∈ B) : A ⊆ B := by
  intro u hu
  exact hb.absorb hv' ((ha.reach hv hu).mono (edgeGraph_mono (d.F_mono h)))

theorem Cell.nested (ha : d.Cell i A) (hb : d.Cell j B) :
    A ⊆ B ∨ B ⊆ A ∨ Disjoint A B := by
  by_cases h : Disjoint A B
  · exact Or.inr (Or.inr h)
  obtain ⟨u, hu, hv⟩ := not_disjoint_iff.mp h
  rcases le_total i j with hij | hji
  · exact Or.inl (ha.mono hb hij hu hv)
  · exact Or.inr (Or.inl (hb.mono ha hji hv hu))

theorem Cell.price (ha : d.Cell i A) (sep : Disjoint A B)
    {e : Sym2 (Fin n)} (he : e ∈ betweenEdges A B) : d.s i ≤ c e := by
  obtain ⟨u, hu, v, hv, rfl⟩ := (mem_filter.mp he).2
  have huv : u ≠ v := by
    rintro rfl
    exact disjoint_left.mp sep hu hv
  have hE : s(u,v) ∈ edgeFinset n := mem_filter.mpr ⟨mem_univ _, mt Sym2.mk_isDiag_iff.mp huv⟩
  by_contra! hlt
  have ha' : (edgeGraph (d.F i)).Adj u v :=
    edgeGraph_adj.mpr ⟨mem_filter.mpr ⟨hE, hlt⟩, huv⟩
  exact disjoint_left.mp sep (ha.absorb hu ha'.reachable) hv

end Reservations.Bands
namespace Reservations.Bands

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ}
variable {d : Bands c x} {i j : ℤ} {A B P U : Piece n}

theorem Cell.separate (ha : d.Cell i A) (hb : d.Cell i B) (hne : A ≠ B) :
    Disjoint A B := by
  by_contra h
  obtain ⟨v,hv,hw⟩ := not_disjoint_iff.mp h
  exact hne (Subset.antisymm (ha.mono hb le_rfl hv hw) (hb.mono ha le_rfl hw hv))

structure Region (d : Bands c x) where
  level : ℤ
  P : Piece n
  upper : d.Cell (level+1) P
  strict : ∃ U, d.Cell level U ∧ U ⊂ P

namespace Region
variable (R : Region d)

def children : Finset (Piece n) :=
  univ.filter (fun U => d.Cell R.level U ∧ U ⊆ R.P)
theorem mem_children : U ∈ R.children ↔ d.Cell R.level U ∧ U ⊆ R.P := by
  simp [children]

theorem not_lower (h : j ≤ R.level) : ¬ d.Cell j R.P := by
  intro hp
  obtain ⟨U,hu,hs⟩ := R.strict
  obtain ⟨v,hv⟩ := hu.nonempty
  exact hs.2 (hp.mono hu h (hs.1 hv) hv)

theorem P_injective : Function.Injective (Region.P (d := d)) := by
  intro R S h
  have he : R.level = S.level := by
    rcases lt_trichotomy R.level S.level with hlt | he | hgt
    · exact (S.not_lower (show R.level+1 ≤ S.level by omega) (h ▸ R.upper)).elim
    · exact he
    · exact (R.not_lower (show S.level+1 ≤ R.level by omega) (h.symm ▸ S.upper)).elim
  cases R
  cases S
  dsimp only at h he
  subst_vars
  rfl

theorem children_cover {v : Fin n} (hv : v ∈ R.P) : ∃ U ∈ R.children, v ∈ U := by
  let C := (edgeGraph (d.F R.level)).connectedComponentMk v
  have h : d.Cell R.level (compVerts C) := ⟨C,rfl⟩
  have hm : v ∈ compVerts C := mem_compVerts.mpr rfl
  exact ⟨_,R.mem_children.mpr ⟨h, h.mono R.upper (by omega) hm hv⟩,hm⟩

theorem children_disjoint {V : Piece n} (hu : U ∈ R.children) (hv : V ∈ R.children)
    (hne : U ≠ V) : Disjoint U V :=
  (R.mem_children.mp hu).1.separate (R.mem_children.mp hv).1 hne

theorem two_children : 2 ≤ R.children.card := by
  obtain ⟨U,hu,hs⟩ := R.strict
  obtain ⟨v,hv,hv'⟩ := Set.not_subset.mp hs.2
  obtain ⟨V,hV,hvV⟩ := R.children_cover hv
  have ht : U ∈ R.children := R.mem_children.mpr ⟨hu,hs.1⟩
  exact one_lt_card.mpr ⟨U,ht,V,hV,fun he => hv' (he.symm ▸ hvV)⟩

theorem disjoint {R S : Region d} (h : R.level = S.level) (hne : R ≠ S) :
    Disjoint R.P S.P := by
  have hS : d.Cell (R.level+1) S.P := by rw [h]; exact S.upper
  exact R.upper.separate hS (fun he => hne (P_injective he))

def price : ℝ := d.s R.level
end Region
instance : Fintype (Region d) := Fintype.ofInjective Region.P Region.P_injective
end Reservations.Bands
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x}

namespace Region
variable {R : Region d} {W : Finset (Piece n)}

theorem child_excess (R : Region d) (hx : x ∈ subtourLP n)
    {U : Piece n} (hu : U ∈ R.children) : 0 ≤ cutSum x U - 2 := by
  refine sub_nonneg.mpr (hx.2.2 U (R.mem_children.mp hu).1.nonempty ?_)
  intro h
  exact R.not_lower le_rfl (show d.Cell R.level R.P from
    (Subset.antisymm (R.mem_children.mp hu).2 (by rw [h]; exact subset_univ _)) ▸
      (R.mem_children.mp hu).1)

theorem swap_between (U V : Piece n) : betweenEdges U V = betweenEdges V U := by
  ext e
  simp only [betweenEdges,mem_filter]
  constructor
  · rintro ⟨he,u,hu,v,hv,rfl⟩
    exact ⟨he,v,hv,u,hu,Sym2.eq_swap⟩
  · rintro ⟨he,v,hv,u,hu,rfl⟩
    exact ⟨he,u,hu,v,hv,Sym2.eq_swap⟩

def graph (R : Region d) : SimpleGraph (Piece n) where
  Adj U V := U ≠ V ∧ (betweenEdges U V ∩ d.F (R.level+1)).Nonempty
  symm := ⟨fun U V h => ⟨h.1.symm, by rw [swap_between]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

structure Step (n : ℕ) where
  live : Finset (Piece n)
  U : Piece n
  V : Piece n
  C : Finset (Piece n)
  deriving Fintype

namespace Step

variable (s : Step n)

def rest := (s.live.erase s.U).erase s.V
def ends : Finset (Piece n) := {s.U, s.V}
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


def trial (x : Vec n) := Incidence.attempt x s.U s.V (s.C.biUnion id)

def pool (R : Region d) (A : Finset (Piece n)) :=
  (univ.filter (fun t : Step n => t.live = A ∧ t.Available R)).image (fun t => t.trial x)

theorem mem_pool (R : Region d) (A : Finset (Piece n)) (a : Incidence.Trial) :
    a ∈ pool R A ↔ ∃ t : Step n, t.live = A ∧ t.Available R ∧ t.trial x = a := by
  simp only [pool,mem_image,mem_filter,mem_univ,true_and,and_assoc]

/-- A slot of a possibly shortened list is required to have the geometry,
but need not beat every other pair in the current component. -/
structure Choice (R : Region d) : Prop extends s.Available R where
  eligible : (s.trial x).eligible Incidence.paperPolicy
  optimal : ∀ t : Step n, t.live = s.live → t.Available R →
    t.ends = s.ends → (t.trial x).z ≤ (s.trial x).z

def Chosen (R : Region d) : Prop :=
  s.Available R ∧ Incidence.Selected Incidence.paperPolicy (pool R s.live) (s.trial x)

variable {s : Step n}

theorem rest_sub (s : Step n) : s.rest ⊆ s.live :=
  (erase_subset _ _).trans (erase_subset _ _)

theorem rest_strict (h : s.Available R) : s.rest ⊂ s.live :=
  Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset h.left)

theorem z_nonneg (s : Step n) (hx : x ∈ subtourLP n) : 0 ≤ s.z x :=
  sum_nonneg fun e _ => hx.1 e

theorem ends_sub (h : s.Available R) : s.ends ⊆ s.live := by
  simpa only [ends,insert_subset_iff,singleton_subset_iff] using And.intro h.left h.right

theorem disjoint_ends (s : Step n) : Disjoint s.ends s.rest := by
  intro t ht ht' U hU
  have h1 := ht hU
  have h2 := ht' hU
  simp only [ends,rest,mem_insert,mem_singleton,mem_erase] at h1 h2
  tauto

theorem disjoint_uv (h : s.Available R) : Disjoint s.U s.V :=
  R.children_disjoint (h.sub h.left) (h.sub h.right) h.adj.ne

theorem cut_eq (h : s.Available R) :
    cutSum x (s.U ∪ s.V) = 4 + s.e x - 2 * s.z x := by
  unfold e z
  rw [sum_betweenEdges x (disjoint_uv h)]
  linarith only [cutSum_add_cutSum_of_disjoint x (disjoint_uv h)]


theorem alternatives {t : Step n} (ht : t.ends = s.ends) :
    (t.U = s.U ∧ t.V = s.V) ∨ (t.U = s.V ∧ t.V = s.U) := by
  have h1 : t.U ∈ s.ends := ht ▸ (mem_insert_self _ _ : t.U ∈ t.ends)
  have h2 : t.V ∈ s.ends := ht ▸ (mem_insert_of_mem (mem_singleton_self _) : t.V ∈ t.ends)
  have h3 : s.V ∈ t.ends := ht.symm ▸ (mem_insert_of_mem (mem_singleton_self _) : s.V ∈ s.ends)
  have h4 : s.U ∈ t.ends := ht.symm ▸ (mem_insert_self _ _ : s.U ∈ s.ends)
  simp only [ends,mem_insert,mem_singleton] at *
  grind

theorem Chosen.choice (h : s.Chosen R) : s.Choice R := by
  refine ⟨h.1,h.2.2.1,?_⟩
  intro t hl ht he
  have mem := (mem_pool R s.live (t.trial x)).mpr ⟨t,hl,ht,rfl⟩
  obtain ⟨hx,hm,hb⟩ : (t.trial x).x = (s.trial x).x ∧
      (t.trial x).large = (s.trial x).large ∧
      ((t.trial x).left ≤ Incidence.paperPolicy.y ∨ (t.trial x).right ≤ Incidence.paperPolicy.y) := by
    rcases alternatives he with ⟨hh,h'⟩|⟨hh,h'⟩
    · simp only [trial, Incidence.Trial.large, Incidence.attempt, hh,h']
      exact ⟨trivial,trivial,h.2.2.1.1⟩
    · simp only [trial, Incidence.Trial.large, Incidence.attempt, hh,h']
      exact ⟨pairSum_comm _ _ _, max_comm _ _,h.2.2.1.1.symm⟩
  have best := Incidence.optimal_orientation h.2 mem hx hm hb
  unfold Incidence.Trial.z
  rw [hx]
  exact sub_le_sub_left best _

theorem choose_step (R : Region d) (W : Finset (Piece n))
    (h : ∃ t : Step n, t.live = W ∧ t.Available R ∧
      (t.trial x).eligible Incidence.paperPolicy) :
    ∃ t : Step n, t.live = W ∧ t.Chosen R := by
  obtain ⟨q,hq,hg,he⟩ := h
  obtain ⟨b,hb⟩ := Incidence.select Incidence.paperPolicy (pool R W)
    ⟨q.trial x,(mem_pool R W _).mpr ⟨q,hq,hg,rfl⟩,he⟩
  obtain ⟨t,ht,ha,rfl⟩ := (mem_pool R W _).mp hb.1
  exact ⟨t,ht,ha,by rw [ht]; exact hb⟩

end Step
structure Schedule (R : Region d) (W : Finset (Piece n)) where
  steps : Finset (Step n)
  final : Finset (Piece n)
  selected : ∀ s ∈ steps, s.Choice R
  initial : ∀ s ∈ steps, s.live ⊆ W
  final_sub : final ⊆ W
  after : ∀ s ∈ steps, final ⊆ s.rest
  order : ∀ s ∈ steps, ∀ t ∈ steps, s ≠ t → t.live ⊆ s.rest ∨ s.live ⊆ t.rest
  cover : ∀ U ∈ W, U ∈ final ∨ ∃ s ∈ steps, U ∈ s.ends


def Schedule.Full (q : Schedule R W) : Prop :=
  (∀ s ∈ q.steps, s.Chosen R) ∧ ∀ t : Step n, t.live = q.final →
    t.Available R → ¬(t.trial x).eligible Incidence.paperPolicy

namespace Schedule

theorem exists_schedule (R : Region d) (W : Finset (Piece n)) :
    ∃ q : Schedule R W, q.Full := by
  induction W using Finset.strongInductionOn with
  | _ W ih =>
    by_cases h : ∃ t : Step n, t.live = W ∧ t.Available R ∧
      (t.trial x).eligible Incidence.paperPolicy
    · obtain ⟨q,hq,hc⟩ := Step.choose_step R W h
      subst W
      obtain ⟨p,good⟩ := ih q.rest (Step.rest_strict hc.1)
      refine ⟨⟨insert q p.steps,p.final,?_,?_,p.final_sub.trans q.rest_sub,?_,?_,?_⟩,?_⟩
      · intro s hs
        rcases mem_insert.mp hs with rfl | h'
        · exact hc.choice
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


      · refine ⟨?_,good.2⟩
        intro s hs
        rcases mem_insert.mp hs with rfl | h'
        · exact hc
        · exact good.1 s h'
    · refine ⟨⟨∅,W,by simp,by simp,Subset.rfl,by simp,by simp,fun _ hu => Or.inl hu⟩,
        by simp,fun t ht he he' => h ⟨t,ht,he,he'⟩⟩

end Schedule
end Region

structure Schedules (d : Bands c x) (hx : x ∈ subtourLP n) where
  localPlan : ∀ R : d.Region, Region.Schedule R R.children

namespace Schedules

def make (d : Bands c x) (hx : x ∈ subtourLP n) : Schedules d hx :=
  ⟨fun R => (Region.Schedule.exists_schedule R R.children).choose⟩

variable {hx : x ∈ subtourLP n} (P : Schedules d hx)

abbrev Site := Σ R : d.Region, ↥(P.localPlan R).steps
def m := Fintype.card P.Site
theorem first_child (i : P.Site) : i.2.val.U ∈ i.1.children := by
  have a := ((P.localPlan i.1).selected i.2.val i.2.property).toAvailable
  exact a.sub a.left

def first_city (i : P.Site) : Fin n :=
  i.2.val.U.min' (i.1.mem_children.mp (P.first_child i)).1.nonempty

theorem first_city_mem (i : P.Site) : P.first_city i ∈ i.2.val.U :=
  i.2.val.U.min'_mem _

theorem first_city_region (i : P.Site) : P.first_city i ∈ i.1.P :=
  (i.1.mem_children.mp (P.first_child i)).2 (P.first_city_mem i)

/-- The least city in the first removed child orders equal priorities
from different regions. No two removals in one region have equal
numbers of live children. -/
def key (i : P.Site) : ℤ ×ₗ ℕ ×ₗ Fin n :=
  toLex (i.1.level, toLex (i.2.val.live.card, P.first_city i))

theorem key_injective : Function.Injective P.key := by
  intro i j h
  have eq : i.1.level = j.1.level :=
    congrArg (fun x : ℤ ×ₗ ℕ ×ₗ Fin n => (ofLex x).1) h
  have same : P.first_city i = P.first_city j :=
    congrArg (fun x : ℤ ×ₗ ℕ ×ₗ Fin n => (ofLex (ofLex x).2).2) h
  have size : i.2.val.live.card = j.2.val.live.card :=
    congrArg (fun x : ℤ ×ₗ ℕ ×ₗ Fin n => (ofLex (ofLex x).2).1) h
  have parent : i.1 = j.1 := by
    by_contra ne
    exact disjoint_left.mp (Region.disjoint eq ne) (P.first_city_region i)
      (same.symm ▸ P.first_city_region j : P.first_city i ∈ j.1.P)
  rcases i with ⟨R,s⟩
  rcases j with ⟨S,t⟩
  change R = S at parent
  subst S
  change s.val.live.card = t.val.live.card at size
  have row : s.val = t.val := by
    by_contra ne
    rcases (P.localPlan R).order _ s.property _ t.property ne with a|a
    · have lt := card_lt_card (Region.Step.rest_strict
        ((P.localPlan R).selected _ s.property).toAvailable)
      exact lt.not_ge (size.le.trans (card_le_card a))
    have lt := card_lt_card (Region.Step.rest_strict
      ((P.localPlan R).selected _ t.property).toAvailable)
    exact lt.not_ge (size.ge.trans (card_le_card a))
  exact congrArg (Sigma.mk R) (Subtype.ext row)

abbrev ordering : LinearOrder P.Site := LinearOrder.lift' P.key P.key_injective

def enum : Fin P.m ≃ P.Site :=
  letI := P.ordering
  (Fintype.orderIsoFinOfCardEq P.Site rfl).toEquiv

def step (j : Fin P.m) : Region.Step n := (P.enum j).2.val
def site (j : Fin P.m) : d.Region := (P.enum j).1

theorem rank {i j : Fin P.m} (h : i < j) :
    (P.site i).level < (P.site j).level ∨ ((P.site i).level = (P.site j).level ∧
      (P.step i).live.card ≤ (P.step j).live.card) := by
  let _ := P.ordering
  have hl : P.key (P.enum i) < P.key (P.enum j) :=
    (Fintype.orderIsoFinOfCardEq P.Site rfl).strictMono h
  rcases Prod.Lex.lt_iff.mp hl with h' | ⟨he,h'⟩
  · exact .inl h'
  · exact .inr ⟨he,(Prod.Lex.lt_iff.mp h').elim (fun h => h.le) (fun h => h.1.le)⟩


theorem city_rank {i j : Fin P.m} :
    i < j ↔
      (P.site i).level < (P.site j).level ∨
      ((P.site i).level = (P.site j).level ∧
       ((P.step i).live.card < (P.step j).live.card ∨
        ((P.step i).live.card = (P.step j).live.card ∧
          P.first_city (P.enum i) < P.first_city (P.enum j)))) := by
  let _ := P.ordering
  have r : i < j ↔ P.key (P.enum i) < P.key (P.enum j) :=
    (Fintype.orderIsoFinOfCardEq P.Site rfl).lt_iff_lt.symm
  rw [r]
  simp only [key,Prod.Lex.lt_iff,ofLex_toLex,site,step]

theorem make_full (d : Bands c x) (hx : x ∈ subtourLP n) (R : d.Region) :
    ((make d hx).localPlan R).Full := (Region.Schedule.exists_schedule R R.children).choose_spec
end Schedules
end Reservations.Bands
namespace Reservations.Bands

open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Bands c x}
  {hx : x ∈ subtourLP n} {R : Region d} {s : Region.Step n}

namespace Region.Step.Available

theorem C_sub (h : s.Available R) : s.C ⊆ s.rest := by
  obtain ⟨a,_,he⟩ := h.comp
  rw [he]
  exact fun _ hh => (Exposure.mem_component.mp hh).1

theorem comp_closed (h : s.Available R) {A B : Piece n} (ha : A ∈ s.C)
    (hb : B ∈ s.rest) (hadj : R.graph.Adj A B) : B ∈ s.C := by
  obtain ⟨a,_,he⟩ := h.comp
  have hh : (Exposure.remaining R.graph s.rest).Adj A B := ⟨hadj,h.C_sub ha,hb⟩
  rw [he] at ha ⊢
  exact Exposure.mem_component.mpr ⟨hb,(Exposure.mem_component.mp ha).2.trans hh.reachable⟩

theorem disjoint_C (h : s.Available R) {U : Piece n} (hu : U ∈ s.ends) :
    Disjoint U (s.C.biUnion id) := by
  refine disjoint_left.mpr fun v hv hw => ?_
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hw
  have hw' := h.C_sub hw
  exact disjoint_left.mp (R.children_disjoint (h.sub (ends_sub h hu))
    (h.sub (s.rest_sub hw')) (fun e => disjoint_left.mp s.disjoint_ends (e ▸ hu) hw')) hv hv'

theorem leftC (h : s.Available R) : Disjoint s.U (s.C.biUnion id) :=
  h.disjoint_C (mem_insert_self _ _)

theorem rightC (h : s.Available R) : Disjoint s.V (s.C.biUnion id) :=
  h.disjoint_C (mem_insert_of_mem (mem_singleton_self _))

theorem forbidden_sub (h : s.Available R) : betweenEdges s.U s.V ⊆ s.forbidden := by
  intro e he
  obtain ⟨u,hu,v,hv,rfl⟩ := (mem_filter.mp he).2
  have hv' := disjoint_left.mp (disjoint_uv h).symm hv
  refine mem_sdiff.mpr ⟨mem_cutEdges_pair.mpr (.inl ⟨hu,hv'⟩),fun h' => ?_⟩
  rcases mem_betweenEdges_pair.mp h' with h' | h'
  · exact disjoint_left.mp h.rightC hv h'.2
  · exact hv' h'.1

theorem mass_eq (h : s.Available R) : (∑ e ∈ s.forbidden, x e) = s.z x + s.b x := by
  rw [b, sum_sdiff_eq_sub h.forbidden_sub, z]
  ring

theorem between_eq (h : s.Available R) :
    betweenEdges s.U s.V = cutEdges s.U ∩ cutEdges s.V := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    have h₁ : u ∈ s.U → u ∈ s.V → False := fun hu hv => disjoint_left.mp (disjoint_uv h) hu hv
    have h₂ : v ∈ s.U → v ∈ s.V → False := fun hu hv => disjoint_left.mp (disjoint_uv h) hu hv
    rw [mem_betweenEdges_pair,mem_inter,mem_cutEdges_pair,mem_cutEdges_pair]
    tauto

end Region.Step.Available

namespace Schedules
variable (P : Schedules d hx) {i j : Fin P.m}

def U (i : Fin P.m) := (P.step i).U
def V (i : Fin P.m) := (P.step i).V
def C (i : Fin P.m) := (P.step i).C.biUnion id
def live (i : Fin P.m) := (P.step i).live.biUnion id
def rest (i : Fin P.m) := (P.step i).rest.biUnion id
def touches (i : Fin P.m) := cutEdges (P.U i) ∪ cutEdges (P.V i)

theorem selected (i : Fin P.m) : (P.step i).Choice (P.site i) :=
  (P.localPlan (P.site i)).selected _ (P.enum i).2.property

theorem avail (i : Fin P.m) : (P.step i).Available (P.site i) := (P.selected i).toAvailable

theorem in_plan (i : Fin P.m) : P.step i ∈ (P.localPlan (P.site i)).steps :=
  (P.enum i).2.property

theorem U_mem (i : Fin P.m) : P.U i ∈ (P.site i).children :=
  (P.avail i).sub (P.avail i).left

theorem V_mem (i : Fin P.m) : P.V i ∈ (P.site i).children :=
  (P.avail i).sub (P.avail i).right

theorem U_cell (i : Fin P.m) : d.Cell (P.site i).level (P.U i) :=
  ((P.site i).mem_children.mp (P.U_mem i)).1

theorem V_cell (i : Fin P.m) : d.Cell (P.site i).level (P.V i) :=
  ((P.site i).mem_children.mp (P.V_mem i)).1

theorem same_step (he : P.site i = P.site j) (he' : P.step i = P.step j) : i = j := by
  apply P.enum.injective
  revert he he'
  unfold site step
  cases P.enum i
  cases P.enum j
  simp only
  rintro rfl h
  exact congrArg _ (Subtype.ext h)

theorem order (h : i < j) (he : P.site i = P.site j) :
    (P.step i).live ⊆ (P.step j).rest := by
  have hi := P.in_plan i
  rw [he] at hi
  have hcard : (P.step i).live.card ≤ (P.step j).live.card := by
    rcases P.rank h with h' | h'
    · rw [he] at h'
      exact (lt_irrefl _ h').elim
    · exact h'.2
  refine ((P.localPlan (P.site j)).order _ hi _ (P.in_plan j)
    (fun e => h.ne (P.same_step he e))).resolve_left ?_
  intro hh
  exact not_lt.mpr hcard ((card_le_card hh).trans_lt
    (card_lt_card (Region.Step.rest_strict (P.avail i))))

theorem absent {A : Piece n} (hA : A ∈ (P.site i).children)
    (ha : A ∉ (P.step i).live) :
    ∃ j, i < j ∧ P.site j = P.site i ∧ A ∈ (P.step j).ends := by
  rcases (P.localPlan (P.site i)).cover _ hA with hf | ⟨s,hs,h⟩
  · exact (ha ((P.step i).rest_sub
      ((P.localPlan (P.site i)).after _ (P.in_plan i) hf))).elim
  obtain ⟨j,hj⟩ := P.enum.surjective ⟨P.site i,⟨s,hs⟩⟩
  have he : P.site j = P.site i := by rw [site,hj]
  have he' : P.step j = s := by rw [step,hj]
  rw [← he'] at h
  refine ⟨j,?_,he,h⟩
  have hl := Region.Step.ends_sub (P.avail j) h
  rcases lt_trichotomy i j with h' | rfl | h'
  · exact h'
  · exact (ha hl).elim
  · exact (ha ((P.step i).rest_sub (P.order h' he hl))).elim

theorem live_sub (i : Fin P.m) : P.live i ⊆ (P.site i).P := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact ((P.site i).mem_children.mp ((P.avail i).sub hw)).2 hv'

theorem later_disjoint (h : i < j) (he : (P.site i).level = (P.site j).level)
    {W : Piece n} (hw : W ∈ (P.step j).ends) : Disjoint (P.live i) W := by
  have hw' := (P.avail j).sub (Region.Step.ends_sub (P.avail j) hw)
  by_cases eq : P.site i = P.site j
  · refine disjoint_left.mpr fun v hv hv' => ?_
    obtain ⟨A,ha,hv⟩ := mem_biUnion.mp hv
    have hh := P.order h eq ha
    have hne : A ≠ W := fun e => disjoint_left.mp (P.step j).disjoint_ends hw (e ▸ hh)
    exact disjoint_left.mp ((P.site j).children_disjoint
      ((P.avail j).sub ((P.step j).rest_sub hh)) hw' hne) hv hv'
  · exact (Region.disjoint he eq).mono (P.live_sub i) (((P.site j).mem_children.mp hw').2)

theorem avoids_later (h : i < j) (he : (P.site i).level = (P.site j).level)
    {f : Sym2 (Fin n)} (hf : f ∈ insideEdges (P.live i)) : f ∉ P.touches j := by
  have aux {W : Piece n} (hw : W ∈ (P.step j).ends) : f ∉ cutEdges W := by
    intro hcut
    obtain ⟨u,hu,v,_,rfl⟩ := mem_cutEdges_iff''.mp hcut
    exact disjoint_left.mp (P.later_disjoint h he hw)
      ((mem_insideEdges.mp hf).2 u (Sym2.mem_iff.mpr (.inl rfl))) hu
  exact fun h' => (mem_union.mp h').elim (aux (mem_insert_self _ _))
    (aux (mem_insert_of_mem (mem_singleton_self _)))

theorem rest_sub (i : Fin P.m) : P.rest i ⊆ P.live i := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨W,(P.step i).rest_sub hw,hv'⟩

theorem C_sub (i : Fin P.m) : P.C i ⊆ P.rest i := by
  intro v hv
  obtain ⟨W,hw,hv'⟩ := mem_biUnion.mp hv
  exact mem_biUnion.mpr ⟨W,(P.avail i).C_sub hw,hv'⟩

theorem U_live (i : Fin P.m) : P.U i ⊆ P.live i :=
  fun _ h => mem_biUnion.mpr ⟨_,(P.avail i).left,h⟩

theorem V_live (i : Fin P.m) : P.V i ⊆ P.live i :=
  fun _ h => mem_biUnion.mpr ⟨_,(P.avail i).right,h⟩

end Schedules
end Reservations.Bands

