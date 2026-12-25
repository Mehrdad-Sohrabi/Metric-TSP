import Reservations.Network
import Reservations.Uncrossing

/-!
# From a laminar family of cover tests to the directed-path matrix

Each test is an upward edge of its containment forest. A primary direction
is represented by an extra outgoing leaf at the parent of its designated test.
A copy enters a consecutive chain of tests. The chain can be restricted to
an order-convex interval, as is needed for primaries and auxiliary columns.
-/

noncomputable section
namespace Reservations.Wall

open Finset Reservations.Network Reservations.Cover
open scoped Classical

variable {R D C V : Type} [Fintype R] [DecidableEq R] [PartialOrder R]

def height (x : R) := (univ.filter fun y => y ≤ x).card
def above (x : R) := univ.filter fun y => x < y

omit [DecidableEq R] in
theorem height_mono {x y : R} (h : x < y) : height x < height y := by
  apply card_lt_card
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2.trans h.le⟩
  · intro hsub
    exact h.not_ge (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ y, le_rfl⟩))).2

omit [DecidableEq R] in
theorem above_lt {x y : R} (h : x < y) : (above y).card < (above x).card := by
  apply card_lt_card
  constructor
  · intro z hz
    exact mem_filter.mpr ⟨mem_univ _, h.trans (mem_filter.mp hz).2⟩
  · intro hsub
    exact (lt_irrefl y) (mem_filter.mp (hsub (mem_filter.mpr ⟨mem_univ y, h⟩))).2

def Forest (R : Type) [PartialOrder R] : Prop :=
  ∀ x y z : R, x ≤ y → x ≤ z → y ≤ z ∨ z ≤ y

structure Parent (R : Type) [PartialOrder R] where
  up : R → Option R
  strict : ∀ x y, up x = some y → x < y
  depth : R → ℕ
  decreases : ∀ x y, up x = some y → depth y < depth x
  first : ∀ x z, x < z → ∃ y, up x = some y ∧ y ≤ z

omit [DecidableEq R] in
theorem parent_exists (h : Forest R) : Nonempty (Parent R) := by
  classical
  have each (x : R) : ∃ p : Option R, (∀ y, p = some y → x < y) ∧
      ∀ z, x < z → ∃ y, p = some y ∧ y ≤ z := by
    by_cases hn : (above x).Nonempty
    · obtain ⟨y, hy, hmin⟩ := (above x).exists_min_image height hn
      have hxy := (mem_filter.mp hy).2
      refine ⟨some y, fun u hu => (Option.some.inj hu) ▸ hxy, fun z hz => ⟨y, rfl, ?_⟩⟩
      rcases h x y z hxy.le hz.le with hyz | hzy
      · exact hyz
      by_contra bad
      have hgt := lt_of_le_of_ne hzy (fun eq => bad (le_of_eq eq.symm))
      exact (height_mono hgt).not_ge (hmin z (mem_filter.mpr ⟨mem_univ _, hz⟩))
    · exact ⟨none, fun _ hbad => (nomatch hbad), fun z hz =>
        (hn ⟨z, mem_filter.mpr ⟨mem_univ _, hz⟩⟩).elim⟩
  choose up strict first using each
  exact ⟨⟨up, strict, fun x => (above x).card, fun x y h => above_lt (strict x y h), first⟩⟩

def Convex (S : Finset R) : Prop :=
  ∀ x ∈ S, ∀ z ∈ S, ∀ y, x ≤ y → y ≤ z → y ∈ S

def Chain (S : Finset R) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≤ y ∨ y ≤ x

omit [DecidableEq R] in
theorem extremes {S : Finset R} (hne : S.Nonempty) (hc : Chain S) :
    ∃ x ∈ S, ∃ z ∈ S, ∀ y ∈ S, x ≤ y ∧ y ≤ z := by
  obtain ⟨x, hx, hmin⟩ := S.exists_min_image height hne
  obtain ⟨z, hz, hmax⟩ := S.exists_max_image height hne
  refine ⟨x, hx, z, hz, ?_⟩
  intro y hy
  constructor
  · rcases hc x hx y hy with h | h
    · exact h
    by_contra bad
    have hg := lt_of_le_of_ne h (fun eq => bad (le_of_eq eq.symm))
    exact (height_mono hg).not_ge (hmin _ hy)
  · rcases hc y hy z hz with h | h
    · exact h
    by_contra bad
    have hg := lt_of_le_of_ne h (fun eq => bad (le_of_eq eq.symm))
    exact (height_mono hg).not_ge (hmax _ hy)

variable [DecidableEq D]
namespace Parent
variable (P : Parent R) (attach : D → R)

def upper (P : Parent R) (x : R) : Option (R ⊕ D) := (P.up x).map Sum.inl

def tail (P : Parent R) (attach : D → R) : R ⊕ D → Option (R ⊕ D)
  | .inl x => some (.inl x)
  | .inr d => P.upper (attach d)

def head (P : Parent R) : R ⊕ D → Option (R ⊕ D)
  | .inl x => P.upper x
  | .inr d => some (.inr d)

omit [Fintype R] [DecidableEq R] [DecidableEq D] in
theorem reaches_test (x : R) :
    Relation.ReflTransGen (Undirected (P.tail attach) P.head) none (some (.inl x)) := by
  cases hu : P.up x with
  | none =>
    exact .single ⟨.inl x, .inr ⟨rfl, by simp [head, upper, hu]⟩⟩
  | some y =>
    exact (reaches_test y).tail ⟨.inl x, .inr ⟨rfl, by simp [head, upper, hu]⟩⟩
termination_by P.depth x
decreasing_by exact P.decreases x y hu

omit [Fintype R] [DecidableEq R] [DecidableEq D] in
theorem connected (i : R ⊕ D) :
    Relation.ReflTransGen (Undirected (P.tail attach) P.head) none (some i) := by
  cases i with
  | inl x => exact P.reaches_test attach x
  | inr d =>
    have hv : Relation.ReflTransGen (Undirected (P.tail attach) P.head) none
        (P.upper (attach d)) := by
      unfold upper
      cases P.up (attach d) with
      | none => exact .refl
      | some x => exact P.reaches_test attach x
    exact hv.tail ⟨.inr d, .inl ⟨rfl, rfl⟩⟩

omit [Fintype R] in
/-- A consecutive nonempty chain is precisely the upward path from its
least member to the upper endpoint of its greatest member. -/
theorem realize_chain (S : Finset R) (x z : R) (hx : x ∈ S) (hz : z ∈ S)
    (hr : ∀ y ∈ S, x ≤ y ∧ y ≤ z) (hc : Convex S) :
    ∃ l : List (R ⊕ D), Path (P.tail attach) P.head (some (.inl x)) l (P.upper z) ∧
      (∀ i, l.count (.inl i) = if i ∈ S then 1 else 0) ∧
      (∀ d, l.count (.inr d) = 0) := by
  by_cases he : x = z
  · subst z
    have hs : S = {x} := by
      ext i
      rw [mem_singleton]
      exact ⟨fun hi => le_antisymm (hr i hi).2 (hr i hi).1, fun h => h.symm ▸ hx⟩
    refine ⟨[.inl x], Path.cons (a := P.tail attach) (b := P.head) (Sum.inl x) (.nil _), ?_, ?_⟩
    · intro i
      by_cases h : i = x
      · simp [hs, h]
      · simp [hs, h, Ne.symm h]
    · intro d
      simp
  have hlt := lt_of_le_of_ne (hr z hz).1 he
  obtain ⟨y, hy, hyz⟩ := P.first x z hlt
  have hxy := P.strict x y hy
  have hyS := hc x hx z hz y hxy.le hyz
  have hy' := mem_erase.mpr ⟨hxy.ne', hyS⟩
  have hz' := mem_erase.mpr ⟨Ne.symm he, hz⟩
  have bounds : ∀ i ∈ S.erase x, y ≤ i ∧ i ≤ z := by
    intro i hi
    obtain ⟨hne, hi'⟩ := mem_erase.mp hi
    obtain ⟨u, hu, hui⟩ := P.first x i (lt_of_le_of_ne (hr i hi').1 hne.symm)
    have eq := Option.some.inj (hu.symm.trans hy)
    exact ⟨eq ▸ hui, (hr i hi').2⟩
  have cv : Convex (S.erase x) := by
    intro a ha b hb i hai hib
    have hxa := lt_of_le_of_ne (hr a (mem_erase.mp ha).2).1 (mem_erase.mp ha).1.symm
    exact mem_erase.mpr ⟨(hxa.trans_le hai).ne',
      hc a (mem_erase.mp ha).2 b (mem_erase.mp hb).2 i hai hib⟩
  obtain ⟨l, hl, li, ld⟩ := realize_chain (S.erase x) y z hy' hz' bounds cv
  refine ⟨.inl x :: l, Path.cons (a := P.tail attach) (b := P.head) (Sum.inl x) ?_, ?_, ?_⟩
  · simpa [head, upper, hy] using hl
  · intro i
    by_cases h : i = x
    · subst i
      simp [li, hx]
    · simp [li, h, Ne.symm h]
  · intro d
    simp [ld]
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hx

end Parent

omit [Fintype R] [DecidableEq R] [PartialOrder R] in
theorem append_edge {a b : R → Option R} {u v : Option R} {l : List R}
    (h : Path a b u l v) (i : R) (hi : v = a i) :
    Path a b u (l ++ [i]) (b i) := by
  induction h with
  | nil =>
    rw [hi]
    exact .cons i (.nil _)
  | cons j _ ih => exact .cons j (ih hi)


def layer (S : Finset R) (target : Option D) : R ⊕ D → ℕ
  | .inl i => if i ∈ S then 1 else 0
  | .inr d => if target = some d then 1 else 0

theorem realize (P : Parent R) (attach : D → R)
    (S : Finset R) (target : Option D) (hchain : Chain S) (hc : Convex S)
    (ht : ∀ d, target = some d → S.Nonempty →
      attach d ∈ S ∧ ∀ i ∈ S, i ≤ attach d) :
    ∃ (l : List (R ⊕ D)) (u v : Option (R ⊕ D)),
      Path (P.tail attach) P.head u l v ∧ ∀ i, l.count i = layer S target i := by
  classical
  by_cases hn : S.Nonempty
  · obtain ⟨x, hx, z, hz, bounds⟩ := extremes hn hchain
    obtain ⟨l, hl, hi, hd⟩ := P.realize_chain attach S x z hx hz bounds hc
    cases target with
    | none =>
      refine ⟨l, _, _, hl, ?_⟩
      rintro (i | d)
      · exact hi i
      · simp [layer, hd]
    | some d =>
      obtain ⟨h₁, h₂⟩ := ht d rfl hn
      have eq := le_antisymm (h₂ z hz) (bounds _ h₁).2
      have link : P.upper z = P.tail attach (.inr d) := by simp [Parent.tail, eq]
      refine ⟨_, _, _, append_edge hl (.inr d) link, ?_⟩
      rintro (i | j)
      · simp [List.count_append, hi, layer]
      · simp [List.count_append, hd, layer, List.count_cons]
  have hs := not_nonempty_iff_eq_empty.mp hn
  subst S
  cases target with
  | none =>
    refine ⟨[], none, none, .nil _, ?_⟩
    rintro (i | d) <;> simp [layer]
  | some d =>
    refine ⟨[.inr d], _, _, Path.cons (a := P.tail attach) (b := P.head) (Sum.inr d) (.nil _), ?_⟩
    rintro (i | j) <;> simp [layer, List.count_cons]

def matrix (sets : C → Finset R) (target : C → Option D) : Matrix (R ⊕ D) C ℝ :=
  Matrix.of fun i j => (layer (sets j) (target j) i : ℝ)

variable [Fintype D]

private theorem count_eq {A : Type} (a : A) (l : List A)
    [b : BEq A] [LawfulBEq A] [d : DecidableEq A] :
    @List.count A (@instBEqOfDecidableEq A d) a l = @List.count A b a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    rw [@List.count_cons A (@instBEqOfDecidableEq A d) a x xs, @List.count_cons A b a x xs, ih]
    simp

/-- Paths are constructed from the containment order. No path decomposition
or incidence matrix for the tree needs to be supplied. -/
theorem matrix_tu (hforest : Forest R) (attach : D → R)
    (sets : C → Finset R) (target : C → Option D)
    (hs : ∀ c, Chain (sets c)) (hc : ∀ c, Convex (sets c))
    (ht : ∀ c d, target c = some d → (sets c).Nonempty →
      attach d ∈ sets c ∧ ∀ i ∈ sets c, i ≤ attach d) :
    (matrix sets target).IsTotallyUnimodular := by
  classical
  obtain ⟨P⟩ := parent_exists hforest
  choose path start finish hp hcount using
    fun c => realize P attach (sets c) (target c) (hs c) (hc c) (ht c)
  have eq : matrix sets target = pathMatrix path := by
    ext i j
    simp only [matrix, pathMatrix, Matrix.of_apply]
    have eqcount := (count_eq i (path j)).trans (hcount j i)
    exact congrArg (fun n : ℕ => (n : ℝ)) eqcount.symm
  rw [eq]
  exact directed_paths_tu _ _ (P.connected attach) path start finish hp

section Tests

variable [DecidableEq V]

/-- A column is enabled on a convex window. Ordinary extras have the full
window. An auxiliary is local to a single owner. For a primary copy the
window stops at its designated child. -/
def tests (row : R → Test V) (arc : C → Option (V × Option V))
    (window : C → Finset R) (c : C) : Finset R :=
  univ.filter fun i => i ∈ window c ∧ Test.coeff (arc c) (row i) = 1

omit [Fintype R] [DecidableEq R] [PartialOrder R] [DecidableEq D] in
theorem same_head (arc : Option (V × Option V)) (X Y : Test V)
    (hx : Test.coeff arc X = 1) (hy : Test.coeff arc Y = 1) :
    (X.inside ∩ Y.inside).Nonempty := by
  rcases arc with _ | ⟨v, _ | e⟩
  · simp [Test.coeff] at hx
  · simp [Test.coeff] at hx hy
    exact ⟨v, mem_inter.mpr ⟨hx,hy⟩⟩
  · simp [Test.coeff] at hx hy
    exact ⟨v, mem_inter.mpr ⟨hx.1,hy.1⟩⟩

/-- A laminar family of directed tests yields a totally unimodular covering
matrix, including one extra row for each required primary direction. The
containment order and the ordinary entering tests are the only row data. -/
theorem cover_matrix_tu (row : R → Test V)
    (order : ∀ i j, i ≤ j ↔ (row i).Below (row j))
    (ne : ∀ i, (row i).inside.Nonempty)
    (lam : ∀ i j, ((row i).inside ∩ (row j).inside).Nonempty →
      i ≤ j ∨ j ≤ i)
    (attach : D → R) (arc : C → Option (V × Option V))
    (window : C → Finset R) (convex : ∀ c, Convex (window c))
    (target : C → Option D)
    (primary : ∀ c d, target c = some d →
      attach d ∈ window c ∧ Test.coeff (arc c) (row (attach d)) = 1 ∧
      ∀ i ∈ window c, i ≤ attach d) :
    (matrix (tests row arc window) target).IsTotallyUnimodular := by
  have hforest : Forest R := by
    intro i j k hij hik
    obtain ⟨v, hv⟩ := ne i
    exact lam _ _ ⟨v, mem_inter.mpr
      ⟨((order i j).mp hij).1 hv, ((order i k).mp hik).1 hv⟩⟩
  apply matrix_tu hforest attach
  · intro c i hi j hj
    exact lam i j (same_head (arc c) _ _ (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2)
  · intro c i hi k hk j hij hjk
    obtain ⟨hiw, hia⟩ := (mem_filter.mp hi).2
    obtain ⟨hkw, hka⟩ := (mem_filter.mp hk).2
    exact mem_filter.mpr ⟨mem_univ _, convex c i hiw k hkw j hij hjk,
      Test.consecutive (arc c) ((order i j).mp hij) ((order j k).mp hjk) hia hka⟩
  · intro c d h _
    obtain ⟨ha, hb, hmax⟩ := primary c d h
    exact ⟨mem_filter.mpr ⟨mem_univ _, ha, hb⟩, fun i hi => hmax i (mem_filter.mp hi).2.1⟩

end Tests
section Local

variable [DecidableEq V] [Fintype V]

def positive (y : Test V → ℝ) : Finset (Test V) := univ.filter fun t => 0 < y t

def entryMatrix (F : Finset (Test V)) (arc : C → Option (V × Option V)) :
    Matrix (↥F) C ℝ := Matrix.of fun t c => Test.coeff (arc c) t.val

omit [Fintype V] in
theorem entry_tu (F : Finset (Test V)) (arc : C → Option (V × Option V))
    (hne : ∀ X ∈ F, X.inside.Nonempty)
    (hl : ∀ X ∈ F, ∀ Y ∈ F, (X.inside ∩ Y.inside).Nonempty →
      X.Below Y ∨ Y.Below X) :
    (entryMatrix F arc).IsTotallyUnimodular := by
  classical
  let _ : PartialOrder (↥F) := PartialOrder.lift
    (fun t : ↥F => (t.val.inside, t.val.outside)) (by
      rintro ⟨⟨a,b⟩, ha⟩ ⟨⟨c,d⟩, hb⟩ h
      have h' : a = c ∧ b = d := Prod.mk.inj h
      rcases h' with ⟨rfl, rfl⟩
      rfl)
  have ord : ∀ i j : ↥F, i ≤ j ↔ i.val.Below j.val := fun _ _ => Iff.rfl
  have lam : ∀ i j : ↥F, (i.val.inside ∩ j.val.inside).Nonempty → i ≤ j ∨ j ≤ i :=
    fun i j h => (hl i.val i.property j.val j.property h).imp
      (ord i j).mpr (ord j i).mpr
  have tu := cover_matrix_tu (fun i : ↥F => i.val) ord
    (fun i => hne _ i.property) lam (Empty.elim : Empty → ↥F) arc
    (fun _ => univ) (fun _ _ _ _ _ _ _ _ => mem_univ _)
    (fun _ => none) (fun _ d => nomatch d)
  have h := tu.submatrix (Sum.inl : ↥F → ↥F ⊕ Empty) id
  convert h using 1
  ext i j
  have bit : Test.coeff (arc j) i.val = 0 ∨ Test.coeff (arc j) i.val = 1 := by
    cases arc j with
    | none => exact .inl rfl
    | some p =>
      rcases p with ⟨v, _ | e⟩ <;> simp only [Test.coeff] <;> split_ifs <;> simp
  rcases bit with hb | hb <;> simp [entryMatrix, matrix, layer, tests, hb]

/-- One-node dual reduction. All arc columns are retained, including
repetitions. Their loads weakly decrease, the objective is unchanged,
and the matrix on the positive tests is totally unimodular. -/
theorem uncross_tu {adj : V → V → Prop}
    (conn : ∀ d e, Relation.ReflTransGen adj d e)
    (z : Test V → ℝ) (hz : Test.Supported adj z)
    (arc : C → Option (V × Option V)) :
    ∃ y : Test V → ℝ, Test.Supported adj y ∧
      (∀ a, Test.pair y (Test.coeff a) ≤ Test.pair z (Test.coeff a)) ∧
      Test.pair y Test.demand = Test.pair z Test.demand ∧
      (entryMatrix (positive y) arc).IsTotallyUnimodular := by
  obtain ⟨y, hy, ha, hd, hl⟩ := Test.uncross conn z hz
  refine ⟨y, hy, ha, hd, entry_tu _ _ ?_ ?_⟩
  · intro X hx
    have hv : X.Valid adj := by
      by_contra bad
      exact (mem_filter.mp hx).2.ne' ((hy X).2 bad)
    exact hv.1.nonempty
  · intro X hx Y hy'
    exact hl X Y (mem_filter.mp hx).2 (mem_filter.mp hy').2

end Local

section Scope

variable {P : Type} [PartialOrder P] [DecidableEq P] [DecidableEq V]

/-- Ordinary copies use every test, primary copies stop at their designated
child, and auxiliary copies count only at their owner. -/
inductive Scope (D P : Type) where
  | extra
  | primary (d : D)
  | auxiliary (p : P)

def Scope.direction : Scope D P → Option D
  | .primary d => some d
  | _ => none

def Scope.enabled (attach : D → R) (owner : R → P) : Scope D P → Finset R
  | .extra => univ
  | .primary d => univ.filter (fun i => i ≤ attach d)
  | .auxiliary p => univ.filter (fun i => owner i = p)

omit [DecidableEq R] [DecidableEq D] [Fintype D] in
theorem Scope.convex (attach : D → R) (owner : R → P) (ho : Monotone owner)
    (s : Scope D P) : Convex (s.enabled attach owner) := by
  cases s with
  | extra => exact fun _ _ _ _ _ _ _ => mem_univ _
  | primary d =>
    intro i _ k hk j _ hjk
    exact mem_filter.mpr ⟨mem_univ _, hjk.trans (mem_filter.mp hk).2⟩
  | auxiliary p =>
    intro i hi k hk j hij hjk
    have lo : p ≤ owner j := (mem_filter.mp hi).2 ▸ ho hij
    have up : owner j ≤ p := (mem_filter.mp hk).2 ▸ ho hjk
    exact mem_filter.mpr ⟨mem_univ _, le_antisymm up lo⟩

def scopedMatrix (row : R → Test V) (owner : R → P) (attach : D → R)
    (arc : C → Option (V × Option V)) (scope : C → Scope D P) :=
  matrix (tests row arc (fun c => (scope c).enabled attach owner))
    (fun c => (scope c).direction)

/-- A laminar support extended with dummy nodes gives a TU matrix for the
three column types. The owner labels are ordered by hierarchy containment.
The designated row of a primary must be entered by its copy. -/
theorem scoped_tu (row : R → Test V)
    (order : ∀ i j, i ≤ j ↔ (row i).Below (row j))
    (ne : ∀ i, (row i).inside.Nonempty)
    (lam : ∀ i j, ((row i).inside ∩ (row j).inside).Nonempty → i ≤ j ∨ j ≤ i)
    (owner : R → P) (ho : Monotone owner) (attach : D → R)
    (arc : C → Option (V × Option V)) (scope : C → Scope D P)
    (primary : ∀ c d, scope c = .primary d →
      Test.coeff (arc c) (row (attach d)) = 1) :
    (scopedMatrix row owner attach arc scope).IsTotallyUnimodular := by
  apply cover_matrix_tu row order ne lam attach arc _ (fun c => (scope c).convex attach owner ho)
  intro c d h
  change (scope c).direction = some d at h
  have he : scope c = .primary d := by
    cases hsc : scope c <;> simp [hsc, Scope.direction] at h ⊢
    exact h
  rw [he]
  exact ⟨mem_filter.mpr ⟨mem_univ _, le_rfl⟩, primary c d he,
    fun _ hi => (mem_filter.mp hi).2⟩


/-- The original exclusions in the covering matrix. A primary is excluded
only at its owner. An auxiliary is included only at its owner. -/
def Scope.counts (parent : D → P) (p : P) : Scope D P → Prop
  | .extra => True
  | .primary d => p ≠ parent d
  | .auxiliary q => p = q

def actualMatrix (row : R → Test V) (owner : R → P) (parent : D → P)
    (arc : C → Option (V × Option V)) (scope : C → Scope D P) : Matrix (R ⊕ D) C ℝ :=
  Matrix.of fun a c => match a with
    | .inl i => if (scope c).counts parent (owner i) then Test.coeff (arc c) (row i) else 0
    | .inr d => if (scope c).direction = some d then 1 else 0

/-- Dummy nodes can be dropped afterwards by submatrix restriction.
The strict-ancestor condition says that each higher test containing the
designated child either belongs to the excluded owner or contains the tail
in its outer set, so that its entering coefficient vanishes. -/
theorem actual_tu (row : R → Test V)
    (order : ∀ i j, i ≤ j ↔ (row i).Below (row j))
    (ne : ∀ i, (row i).inside.Nonempty)
    (lam : ∀ i j, ((row i).inside ∩ (row j).inside).Nonempty → i ≤ j ∨ j ≤ i)
    (owner : R → P) (ho : Monotone owner) (attach : D → R) (parent : D → P)
    (lower : ∀ d, owner (attach d) < parent d)
    (arc : C → Option (V × Option V)) (scope : C → Scope D P)
    (primary : ∀ c d, scope c = .primary d → Test.coeff (arc c) (row (attach d)) = 1)
    (ancestor : ∀ c d, scope c = .primary d → ∀ i, attach d < i →
      owner i ≠ parent d → Test.coeff (arc c) (row i) = 0) :
    (actualMatrix row owner parent arc scope).IsTotallyUnimodular := by
  have ht := scoped_tu row order ne lam owner ho attach arc scope primary
  convert ht using 1
  ext a c
  cases a with
  | inr d =>
    simp [actualMatrix, scopedMatrix, matrix, layer]
  | inl i =>
    have bit : Test.coeff (arc c) (row i) = 0 ∨ Test.coeff (arc c) (row i) = 1 := by
      cases arc c with
      | none => exact .inl rfl
      | some p =>
        rcases p with ⟨v, _ | e⟩ <;> simp only [Test.coeff] <;> split_ifs <;> simp
    rcases bit with h0 | h1
    · simp [actualMatrix, scopedMatrix, matrix, tests, layer, h0]
    have count : (scope c).counts parent (owner i) ↔ i ∈ (scope c).enabled attach owner := by
      cases hs : scope c with
      | extra => simp [Scope.counts, Scope.enabled]
      | auxiliary p => simp [Scope.counts, Scope.enabled]
      | primary d =>
        simp only [Scope.counts, Scope.enabled, mem_filter, mem_univ, true_and]
        refine ⟨?_, fun h => (lt_of_le_of_lt (ho h) (lower d)).ne⟩
        intro h
        rcases lam i (attach d) (same_head _ _ _ h1 (primary c d hs)) with hlo | hhi
        · exact hlo
        by_contra hb
        have hlt := lt_of_le_of_ne hhi (fun he => hb he.symm.le)
        exact zero_ne_one ((ancestor c d hs i hlt h).symm.trans h1)
    simp [actualMatrix, scopedMatrix, matrix, tests, layer, h1, count]


/-- Integer solutions of square tight bases of the restricted packing dual.
The input specifies the actual endpoint locations of primary copies.
The map keep drops any dummy test rows. The active basis may use both
nonnegativity and column constraints. -/
theorem integral_packing {Q : Type} [Fintype Q] [DecidableEq Q]
    (row : R → Test V) (order : ∀ i j, i ≤ j ↔ (row i).Below (row j))
    (ne : ∀ i, (row i).inside.Nonempty)
    (lam : ∀ i j, ((row i).inside ∩ (row j).inside).Nonempty → i ≤ j ∨ j ≤ i)
    (owner : R → P) (ho : Monotone owner) (attach : D → R) (parent : D → P)
    (lower : ∀ d, owner (attach d) < parent d)
    (arc : C → Option (V × Option V)) (scope : C → Scope D P)
    (locations : ∀ c d, scope c = .primary d → ∃ v w, arc c = some (v, some w) ∧
      v ∈ (row (attach d)).inside ∧ w ∉ (row (attach d)).outside ∧
      ∀ i, attach d < i → owner i ≠ parent d → w ∈ (row i).outside)
    (keep : Q → R ⊕ D) (active : Q → Q ⊕ C) (z : Q → ℝ) :
    let M := (actualMatrix row owner parent arc scope).submatrix keep id
    let A := (Matrix.fromRows 1 M.transpose).submatrix active id
    A.det ≠ 0 → (∀ i, ∃ b : ℤ, A.mulVec z i = b) → ∀ i, ∃ b : ℤ, z i = b := by
  have primary : ∀ c d, scope c = .primary d → Test.coeff (arc c) (row (attach d)) = 1 := by
    intro c d h
    obtain ⟨v,w,he,hv,hw,_⟩ := locations c d h
    simp [he, Test.coeff, hv, hw]
  have ancestor : ∀ c d, scope c = .primary d → ∀ i, attach d < i →
      owner i ≠ parent d → Test.coeff (arc c) (row i) = 0 := by
    intro c d h i hi hneq
    obtain ⟨v,w,he,_,_,hw⟩ := locations c d h
    simp [he, Test.coeff, hw i hi hneq]
  have tu := actual_tu row order ne lam owner ho attach parent lower arc scope primary ancestor
  exact packing_basis_integral _ (tu.submatrix keep id) active z

end Scope
end Reservations.Wall
#print axioms Reservations.Wall.cover_matrix_tu
#print axioms Reservations.Wall.uncross_tu
#print axioms Reservations.Wall.actual_tu
#print axioms Reservations.Wall.integral_packing
