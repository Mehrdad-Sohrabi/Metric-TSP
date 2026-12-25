import Reservations.TripleAt

/-!
# Covering triples from three independent sets of rows

`Physical.Triple` asks for three chord lists such that every nonzero ordinary
row and every mark has odd inner product with one of them. A chord list is a
vector `u` of `𝔽₂^Chord`, and it detects a row `v` exactly when `u ⬝ v = 1`.
For a linearly independent set `B` of rows there is one vector `u` with
`u ⬝ v = 1` for every `v ∈ B`: extend `B` to a basis and take the functional
that is one on every basis vector. So three independent sets covering the
nonzero ordinary rows and the marks give a covering triple
(`Physical.triple_of_indep`). This is Edmonds' covering condition
`|X| ≤ 3 r(X)` in place of the existence of a `ℤ₂³`-flow.

Two of the three sets come for free (`Physical.triple_of_marks`): the rows of
the chords are unit vectors, and the rows of the tree edges (the left members
of the groups and the twin edge, when its row is nonzero) are linearly
independent because the right members of the groups already connect all
cities (`Spans`). What remains is a third independent set containing the marks
that are not ordinary rows (`Physical.triple_of_marks`).

The tree set may also absorb marks (`Physical.triple_of_split`). In graph form
(`Physical.kept_indepOn`, `Physical.triple_of_kept`): the tree rows and the marks
of the groups in a set `K` are linearly independent whenever the right members of
the groups outside `K` and the extras other than the root connect all cities. So a
covering triple exists as soon as some `K` has that connectivity and the marks of
the groups outside `K` that are not ordinary rows are independent. With `K` all
groups this says: extras connecting all cities suffice (`Physical.triple_of_extras`).

`Diagram.CoverAt`, `Diagram.MarksAt` and `Diagram.SplitAt` state these conditions
on every purchased system; each implies `Diagram.TripleAt`, hence `Diagram.ProjAt`.
-/

noncomputable section
namespace Reservations.Cover.CycleTree
open Finset
open scoped Classical

section Hit
variable {J : Type}

theorem asBool_add : ∀ a b : F, asBool (a + b) = (asBool a ^^ asBool b) := by decide

/-- The mask of a chord list is the parity of the row on the list. -/
theorem mask_list (l : List J) (row : J → F) :
    mask column l row = asBool ((l.map row).sum) := by
  induction l with
  | nil => simp [mask, asBool]
  | cons j l ih =>
    simp only [mask, ih, List.map_cons, List.sum_cons, column, asBool_add]

variable [Fintype J]

/-- The chord list of a vector: the chords where it is nonzero. -/
def support (u : J → F) : List J := (univ.filter fun j => u j ≠ 0).toList

theorem one_of_ne : ∀ a : F, a ≠ 0 → a = 1 := by decide

theorem mask_support (u row : J → F) :
    mask column (support u) row = asBool (∑ j, u j * row j) := by
  rw [mask_list, support, Finset.sum_map_toList, Finset.sum_filter]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  by_cases h : u j = 0
  · simp [h]
  · simp [one_of_ne _ h]

/-- One vector has inner product one with every member of a linearly independent
set. -/
theorem exists_hit {B : Set (J → F)} (hB : LinearIndepOn F id B) :
    ∃ u : J → F, ∀ v ∈ B, ∑ j, u j * v j = 1 := by
  let b := Module.Basis.extend hB
  let f : (J → F) →ₗ[F] F := b.constr F (fun _ => (1:F))
  refine ⟨fun j => f (fun k => if j = k then 1 else 0), fun v hv => ?_⟩
  have hv' : v ∈ hB.extend (Set.subset_univ B) := Module.Basis.subset_extend hB hv
  have key : f v = 1 := by
    have h := b.constr_basis F (fun _ => (1:F)) ⟨v, hv'⟩
    rw [Module.Basis.coe_extend] at h
    exact h
  have expand := LinearMap.pi_apply_eq_sum_univ f v
  calc ∑ j, (f fun k => if j = k then 1 else 0) * v j
      = ∑ i, v i • f (fun j => if i = j then 1 else 0) := by
        refine sum_congr rfl fun j _ => ?_
        rw [smul_eq_mul, mul_comm]
    _ = f v := expand.symm
    _ = 1 := key

end Hit

variable {n : ℕ} {I K E : Type}

/-- Three linearly independent sets of rows that contain every nonzero ordinary
row and every nonzero mark give a covering triple. -/
theorem Physical.triple_of_indep [Fintype I] [Fintype E] {G : Groups n I K}
    (A : Physical G E) (s : Physical.Sides (I := I) (n := n))
    (B : Fin 3 → Set (A.Chord → F)) (hB : ∀ k, LinearIndepOn F id (B k))
    (cov : ∀ row : A.Chord → F, row ≠ 0 →
      ((A.rows s).Ordinary row ∨ ∃ i, (A.rows s).mark i = row) → ∃ k, row ∈ B k) :
    A.Triple s := by
  choose u hu using fun k => exists_hit (hB k)
  refine ⟨fun k => support (u k), fun row hne hrow => ?_⟩
  obtain ⟨k, hk⟩ := cov row hne hrow
  refine ⟨k, ?_⟩
  rw [mask_support, hu k row hk]
  rfl

namespace Physical
variable {G : Groups n I K} (A : Physical G E)

/-- The rows of the tree edges: the cut of each tree edge read on the chords. -/
def treeRow (s : Sides (I := I) (n := n)) (o : Option I) : A.Chord → F :=
  fun j => diff (s o) (A.basis.chord j)

/-- A unit vector of `𝔽₂^Chord`. -/
def unit (j : A.Chord) : A.Chord → F := fun k => if k = j then 1 else 0

theorem left_eq (s : Sides (I := I) (n := n)) (i : I) :
    (A.rows s).left i = A.treeRow s (some i) := rfl

theorem right_eq (s : Sides (I := I) (n := n)) (i : I) :
    (A.rows s).right i = A.unit (.inl i) := by
  funext j
  simp only [rows, edgeRows, unit, basis]
  split_ifs with h <;> simp [h]

theorem extra_root (s : Sides (I := I) (n := n)) {k : K} (hk : A.keep k = A.root) :
    (A.rows s).extra k = A.treeRow s none := by
  funext j
  change A.extraRow s (A.keep k) j = _
  unfold extraRow treeRow
  rw [ite_eq_left hk]
  cases j with
  | inl i => simp
  | inr e =>
    have : ¬ A.keep k = e.val := fun h => e.2 (h ▸ hk)
    simp [this]

theorem extra_other (s : Sides (I := I) (n := n)) {k : K} (hk : A.keep k ≠ A.root) :
    (A.rows s).extra k = A.unit (.inr ⟨A.keep k, hk⟩) := by
  funext j
  change A.extraRow s (A.keep k) j = _
  unfold extraRow unit
  rw [ite_eq_right hk]
  cases j with
  | inl i => simp
  | inr e =>
    by_cases h : A.keep k = e.val
    · have : e = ⟨A.keep k, hk⟩ := Subtype.ext h.symm
      simp [this]
    · have : ¬ e = ⟨A.keep k, hk⟩ := fun h' => h (by rw [h'])
      simp [h, this]

theorem unit_indep [Fintype I] [Fintype E] : LinearIndepOn F id (Set.range A.unit) := by
  have h : LinearIndependent F A.unit := by
    have b := (Pi.basisFun F A.Chord).linearIndependent
    convert b using 1
    funext j k
    simp [unit, Pi.single_apply]
  exact h.linearIndepOn_id

/-- A combination of tree rows that vanishes on every chord has no tree edge of
a group in its support: its cut function is constant across the right members
of the groups, hence on all cities, while each group's tree edge crosses its
own cut. -/
theorem tree_coeff [Fintype I] (hs : Spans G Set.univ) {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) (g : Option I → F) (h : ∑ o, g o • A.treeRow s o = 0) (i : I) :
    g (some i) = 0 := by
  let f : Fin (n+1) → F := fun u => ∑ o, g o * s o u
  have hd : ∀ e : Fin (n+1) × Fin (n+1), diff f e = ∑ o, g o * diff (s o) e := by
    intro e
    simp only [diff, f, mul_sub, sum_sub_distrib]
  have hc : ∀ j, diff f (A.basis.chord j) = 0 := by
    intro j
    rw [hd]
    have := congrFun h j
    simpa [treeRow, Finset.sum_apply, smul_eq_mul] using this
  have const := A.constant hs (fun u => f u.castSucc) (fun k => .inr (by
    have := hc (.inl k)
    simp only [diff, basis, Sum.elim_inl, liftPair] at this
    exact sub_eq_zero.mp this))
  have ht : diff f (A.basis.tree (some i)) = 0 := by
    simp only [diff, basis, Option.elim, liftPair]
    rw [const (A.l i).1 (Set.mem_univ _) (A.l i).2 (Set.mem_univ _), sub_self]
  have cut' : ∀ o k, diff (s o) (A.basis.tree k) = if k = o then 1 else 0 := cut
  rw [hd] at ht
  simp only [cut', mul_ite, mul_one, mul_zero] at ht
  rw [Finset.sum_ite_eq] at ht
  simpa using ht

theorem tree_indep_some [Fintype I] (hs : Spans G Set.univ) {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) : LinearIndependent F (fun i => A.treeRow s (some i)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  have h := A.tree_coeff hs cut (fun o => o.elim 0 g) (by
    rw [Fintype.sum_option]
    simpa using hg) i
  simpa using h

theorem tree_indep_all [Fintype I] (hs : Spans G Set.univ) {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) (hz : A.treeRow s none ≠ 0) : LinearIndependent F (A.treeRow s) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg o
  have hsome : ∀ i, g (some i) = 0 := A.tree_coeff hs cut g hg
  cases o with
  | some i => exact hsome i
  | none =>
    rw [Fintype.sum_option] at hg
    simp only [hsome, zero_smul, sum_const_zero, add_zero] at hg
    exact (smul_eq_zero.mp hg).resolve_right hz

/-- The nonzero tree rows. -/
def treeRows (s : Sides (I := I) (n := n)) : Set (A.Chord → F) :=
  Set.range (A.treeRow s) \ {0}

theorem treeRows_indep [Fintype I] (hs : Spans G Set.univ) {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) : LinearIndepOn F id (A.treeRows s) := by
  by_cases hz : A.treeRow s none = 0
  · have h := (A.tree_indep_some hs cut).linearIndepOn_id
    refine h.mono ?_
    rintro v ⟨⟨o, rfl⟩, hv⟩
    cases o with
    | none => exact absurd hz hv
    | some i => exact ⟨i, rfl⟩
  · exact (A.tree_indep_all hs cut hz).linearIndepOn_id.mono Set.sdiff_subset

/-- Every nonzero ordinary row is a unit vector or a nonzero tree row. -/
theorem ordinary_cover (s : Sides (I := I) (n := n)) {row : A.Chord → F} (hne : row ≠ 0)
    (h : (A.rows s).Ordinary row) : row ∈ Set.range A.unit ∨ row ∈ A.treeRows s := by
  rcases h with ⟨i, rfl⟩|⟨i, rfl⟩|⟨k, rfl⟩
  · exact .inr ⟨⟨some i, rfl⟩, hne⟩
  · exact .inl ⟨.inl i, (A.right_eq s i).symm⟩
  · by_cases hk : A.keep k = A.root
    · rw [A.extra_root s hk] at hne ⊢
      exact .inr ⟨⟨none, rfl⟩, hne⟩
    · rw [A.extra_other s hk]
      exact .inl ⟨_, rfl⟩

/-- The covering triple reduces to the marks: if the marks that are not ordinary
rows lie in one linearly independent set, the chord rows, the tree rows and that
set cover every nonzero ordinary row and every mark. -/
theorem triple_of_marks [Fintype I] [Fintype E] (hs : Spans G Set.univ)
    {s : Sides (I := I) (n := n)} (cut : A.Elementary s)
    (B : Set (A.Chord → F)) (hB : LinearIndepOn F id B)
    (hm : ∀ i, (A.rows s).Ordinary ((A.rows s).mark i) ∨ (A.rows s).mark i ∈ B) :
    A.Triple s := by
  refine A.triple_of_indep s ![Set.range A.unit, A.treeRows s, B] ?_ ?_
  · intro k
    fin_cases k
    · exact A.unit_indep
    · exact A.treeRows_indep hs cut
    · exact hB
  · intro row hne h
    have hord : (A.rows s).Ordinary row ∨ row ∈ B := by
      rcases h with h|⟨i, rfl⟩
      · exact .inl h
      · exact hm i
    rcases hord with h|h
    · rcases A.ordinary_cover s hne h with h'|h'
      · exact ⟨0, h'⟩
      · exact ⟨1, h'⟩
    · exact ⟨2, h⟩

/-- A sharper form: some marks may join the tree rows. If the tree rows together
with `B₁` are linearly independent, `B₂` is linearly independent, and every mark is
an ordinary row or lies in `B₁ ∪ B₂`, there is a covering triple. In graph terms
`B₁` holds marks of groups whose right members can be deleted from the cotree
without disconnecting it, and `B₂` holds marks with no whole-group cut among them. -/
theorem triple_of_split [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (B₁ B₂ : Set (A.Chord → F)) (h₁ : LinearIndepOn F id (A.treeRows s ∪ B₁))
    (h₂ : LinearIndepOn F id B₂)
    (hm : ∀ i, (A.rows s).Ordinary ((A.rows s).mark i) ∨ (A.rows s).mark i ∈ B₁ ∨
      (A.rows s).mark i ∈ B₂) :
    A.Triple s := by
  refine A.triple_of_indep s ![Set.range A.unit, A.treeRows s ∪ B₁, B₂] ?_ ?_
  · intro k
    fin_cases k
    · exact A.unit_indep
    · exact h₁
    · exact h₂
  · intro row hne h
    have hord : (A.rows s).Ordinary row ∨ row ∈ B₁ ∨ row ∈ B₂ := by
      rcases h with h|⟨i, rfl⟩
      · exact .inl h
      · exact hm i
    rcases hord with h|h|h
    · rcases A.ordinary_cover s hne h with h'|h'
      · exact ⟨0, h'⟩
      · exact ⟨1, .inl h'⟩
    · exact ⟨1, .inr h⟩
    · exact ⟨2, h⟩

theorem mark_eq (s : Sides (I := I) (n := n)) (i : I) :
    (A.rows s).mark i = A.treeRow s (some i) - A.unit (.inl i) := by
  funext j
  simp only [rows, edgeRows, treeRow, unit, basis, Pi.sub_apply]
  congr 1
  split_ifs with h <;> simp [h]

/-- The chords that stay when the right members of the groups in `K` are removed:
the right members of the other groups and every extra other than the root. -/
def Kept (K : Set I) (j : A.Chord) : Prop := Sum.elim (fun i => i ∉ K) (fun _ => True) j

/-- A vanishing combination of the tree rows and the marks of the groups in `K`,
when the kept chords connect all cities: its cut function is constant across every
kept chord, hence on all cities, so every coefficient is the crossing of that
function at its own edge and vanishes, except possibly the one of the twin edge. -/
theorem kept_coeff [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) (K : Set I)
    (conn : ∀ u v : Fin n, Relation.ReflTransGen
      (fun a b => ∃ j, A.Kept K j ∧ Across (A.basis.chord j) a b) u.castSucc v.castSucc)
    (g : Option I ⊕ K → F)
    (hg : ∑ x, g x • Sum.elim (A.treeRow s) (fun i : K => (A.rows s).mark i) x = 0) :
    (∀ i, g (.inl (some i)) = 0) ∧ (∀ k, g (.inr k) = 0) ∧
      g (.inl none) • A.treeRow s none = 0 := by
  let f : Fin (n+1) → F := fun u =>
    (∑ o, g (.inl o) * s o u) + ∑ i : K, g (.inr i) * s (some i.val) u
  have hd : ∀ e : Fin (n+1) × Fin (n+1), diff f e =
      (∑ o, g (.inl o) * diff (s o) e) + ∑ i : K, g (.inr i) * diff (s (some i.val)) e := by
    intro e
    simp only [diff, f, mul_sub, sum_sub_distrib]
    ring
  have hj : ∀ j, diff f (A.basis.chord j) =
      ∑ i : K, g (.inr i) * A.unit (.inl i.val) j := by
    intro j
    have h := congrFun hg j
    simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, Pi.zero_apply, A.mark_eq, Pi.sub_apply, mul_sub,
      sum_sub_distrib] at h
    rw [hd]
    simp only [treeRow] at h
    linear_combination h
  have zero : ∀ j, A.Kept K j → diff f (A.basis.chord j) = 0 := by
    intro j hk
    rw [hj]
    refine sum_eq_zero fun i _ => ?_
    cases j with
    | inl k =>
      have : k ≠ i.val := fun e => hk (e ▸ i.2)
      simp [unit, this]
    | inr e => simp [unit]
  have walk : ∀ u v, Relation.ReflTransGen
      (fun a b => ∃ j, A.Kept K j ∧ Across (A.basis.chord j) a b) u v → f u = f v := by
    intro u v h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      obtain ⟨j, hk, ha⟩ := step
      have h0 := zero j hk
      rw [ih]
      rcases ha with h|h <;> rw [h] at h0 <;> simp only [diff] at h0
      · exact sub_eq_zero.mp h0
      · exact (sub_eq_zero.mp h0).symm
  have city : ∀ u v : Fin n, f u.castSucc = f v.castSucc := fun u v => walk _ _ (conn u v)
  have hm : ∀ i : K, g (.inr i) = 0 := by
    intro i
    have h := hj (.inl i.val)
    have h0 : diff f (A.basis.chord (.inl i.val)) = 0 := by
      simp only [diff, basis, Sum.elim_inl, liftPair]
      rw [city (A.r i.val).1 (A.r i.val).2, sub_self]
    rw [h0, Finset.sum_eq_single i] at h
    · simpa [unit] using h.symm
    · intro i' _ ne
      have : i.val ≠ i'.val := fun e => ne (Subtype.ext e.symm)
      simp [unit, this]
    · simp
  have cut' : ∀ o k, diff (s o) (A.basis.tree k) = if k = o then 1 else 0 := cut
  have ht : ∀ i, g (.inl (some i)) = 0 := by
    intro i
    have h := hd (A.basis.tree (some i))
    have h0 : diff f (A.basis.tree (some i)) = 0 := by
      simp only [diff, basis, Option.elim, liftPair]
      rw [city (A.l i).1 (A.l i).2, sub_self]
    rw [h0] at h
    simp only [hm, cut', mul_ite, mul_one, mul_zero, ite_self, sum_const_zero,
      add_zero, Finset.sum_ite_eq, mem_univ, ite_true] at h
    exact h.symm
  refine ⟨ht, hm, ?_⟩
  rw [Fintype.sum_sum_type, Fintype.sum_option] at hg
  simpa [ht, hm] using hg

theorem kept_indepOn [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) (K : Set I)
    (conn : ∀ u v : Fin n, Relation.ReflTransGen
      (fun a b => ∃ j, A.Kept K j ∧ Across (A.basis.chord j) a b) u.castSucc v.castSucc) :
    LinearIndepOn F id (A.treeRows s ∪ Set.range (fun i : K => (A.rows s).mark i)) := by
  by_cases hz : A.treeRow s none = 0
  · have h : LinearIndependent F (Sum.elim (fun i => A.treeRow s (some i))
        (fun i : K => (A.rows s).mark i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg x
      have key := A.kept_coeff cut K conn (Sum.elim (fun o => o.elim 0 (fun i => g (.inl i)))
        (fun k => g (.inr k))) (by
          rw [Fintype.sum_sum_type, Fintype.sum_option]
          rw [Fintype.sum_sum_type] at hg
          simpa [hz] using hg)
      rcases x with i|k
      · simpa using key.1 i
      · simpa using key.2.1 k
    refine h.linearIndepOn_id.mono ?_
    rintro v (⟨⟨o, rfl⟩, hv⟩|⟨i, rfl⟩)
    · cases o with
      | none => exact absurd hz hv
      | some i => exact ⟨.inl i, rfl⟩
    · exact ⟨.inr i, rfl⟩
  · have h : LinearIndependent F (Sum.elim (A.treeRow s) (fun i : K => (A.rows s).mark i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg x
      obtain ⟨h1, h2, h3⟩ := A.kept_coeff cut K conn g hg
      rcases x with (_|i)|k
      · exact (smul_eq_zero.mp h3).resolve_right hz
      · exact h1 i
      · exact h2 k
    refine h.linearIndepOn_id.mono ?_
    rintro v (⟨⟨o, rfl⟩, _⟩|⟨i, rfl⟩)
    · exact ⟨.inl o, rfl⟩
    · exact ⟨.inr i, rfl⟩

/-- The split criterion in graph form for its first half: if the right members of
the groups outside `K` and the extras other than the root connect all vertices,
and the marks of the groups outside `K` that are not ordinary rows lie in one
linearly independent set, there is a covering triple. -/
theorem triple_of_kept [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s) (K : Set I)
    (conn : ∀ u v : Fin n, Relation.ReflTransGen
      (fun a b => ∃ j, A.Kept K j ∧ Across (A.basis.chord j) a b) u.castSucc v.castSucc)
    (B : Set (A.Chord → F)) (hB : LinearIndepOn F id B)
    (hm : ∀ i, i ∉ K → (A.rows s).Ordinary ((A.rows s).mark i) ∨ (A.rows s).mark i ∈ B) :
    A.Triple s := by
  refine A.triple_of_split (Set.range (fun i : K => (A.rows s).mark i)) B
    (A.kept_indepOn cut K conn) hB fun i => ?_
  by_cases hi : i ∈ K
  · exact .inr (.inl ⟨⟨i, hi⟩, rfl⟩)
  · rcases hm i hi with h|h
    · exact .inl h
    · exact .inr (.inr h)

/-- In particular, if the extras other than the root connect all cities, there
is a covering triple. -/
theorem triple_of_extras [Fintype I] [Fintype E] {s : Sides (I := I) (n := n)}
    (cut : A.Elementary s)
    (conn : ∀ u v : Fin n, Relation.ReflTransGen
      (fun a b => ∃ e : {e : E // e ≠ A.root}, Across (A.extra e.val) a b)
      u.castSucc v.castSucc) :
    A.Triple s := by
  refine A.triple_of_kept cut Set.univ ?_ ∅ (linearIndepOn_empty F id)
    fun i hi => absurd (Set.mem_univ i) hi
  intro u v
  refine Relation.ReflTransGen.mono ?_ _ _ (conn u v)
  rintro a b ⟨e, he⟩
  exact ⟨.inr e, trivial, he⟩

end Physical
end Reservations.Cover.CycleTree

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix
open scoped Classical

variable {n : ℕ} {I P C : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n I P C} {H : Cells (Cities n) V} (D : Diagram F H)
    [Fintype I] [Fintype C] [Fintype P] [DecidableEq I]
    [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)] {c : Edge n → ℝ}

/-- On every purchased system, three linearly independent sets of rows contain
every nonzero ordinary row and every nonzero mark (Edmonds' covering condition). -/
def CoverAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    ∃ B : Fin 3 → Set (A.Chord → CycleTree.F), (∀ k, LinearIndepOn CycleTree.F id (B k)) ∧
      ∀ row : A.Chord → CycleTree.F, row ≠ 0 →
        ((A.rows s).Ordinary row ∨ ∃ i, (A.rows s).mark i = row) → ∃ k, row ∈ B k

/-- On every purchased system, the marks that are not ordinary rows lie in one
linearly independent set. -/
def MarksAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    ∃ B : Set (A.Chord → CycleTree.F), LinearIndepOn CycleTree.F id B ∧
      ∀ i, (A.rows s).Ordinary ((A.rows s).mark i) ∨ (A.rows s).mark i ∈ B

/-- On every purchased system the marks that are not ordinary rows split into a
set independent together with the tree rows and an independent set. -/
def SplitAt (D : Diagram F H) (c : Edge n → ℝ) : Prop :=
  ∀ {x : C → ℝ} {take : Dir I ↪ Units x} (M : Packets c x take (costs F c))
    (m : F.Issued M) (r : F.Root M)
    (s : Physical.Sides (I := I) (n := n)),
    let A := m.physical r
    (∃ S : ∀ p, Finset (Test (V p)), (∀ p X, X ∈ S p ↔ X.Valid (D.adj p)) ∧
      x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S)) →
    (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) →
    Spans M.groups Set.univ → Fintype.card I + 1 = n →
    A.basis.Deletable → A.Elementary s →
    ∃ B₁ B₂ : Set (A.Chord → CycleTree.F),
      LinearIndepOn CycleTree.F id (A.treeRows s ∪ B₁) ∧ LinearIndepOn CycleTree.F id B₂ ∧
      ∀ i, (A.rows s).Ordinary ((A.rows s).mark i) ∨ (A.rows s).mark i ∈ B₁ ∨
        (A.rows s).mark i ∈ B₂

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem SplitAt.toTripleAt (h : D.SplitAt c) : D.TripleAt c := by
  intro x take M m r s A feasible bound span size del cut
  obtain ⟨B₁, B₂, h₁, h₂, hm⟩ := h M m r s feasible bound span size del cut
  exact A.triple_of_split B₁ B₂ h₁ h₂ hm

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem SplitAt.toProjAt (h : D.SplitAt c) : D.ProjAt c :=
  TripleAt.toProjAt D (SplitAt.toTripleAt D h)

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem CoverAt.toTripleAt (h : D.CoverAt c) : D.TripleAt c := by
  intro x take M m r s A feasible bound span size del cut
  obtain ⟨B, hB, cov⟩ := h M m r s feasible bound span size del cut
  exact A.triple_of_indep s B hB cov

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem MarksAt.toTripleAt (h : D.MarksAt c) : D.TripleAt c := by
  intro x take M m r s A feasible bound span size del cut
  obtain ⟨B, hB, hm⟩ := h M m r s feasible bound span size del cut
  exact A.triple_of_marks span cut B hB hm

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem MarksAt.toProjAt (h : D.MarksAt c) : D.ProjAt c :=
  TripleAt.toProjAt D (MarksAt.toTripleAt D h)

omit [Fintype P] [∀ p, Fintype (V p)] in
theorem CoverAt.toProjAt (h : D.CoverAt c) : D.ProjAt c :=
  TripleAt.toProjAt D (CoverAt.toTripleAt D h)

end Reservations.Purchase.Offer.Diagram
