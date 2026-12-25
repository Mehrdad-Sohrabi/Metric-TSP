import Reservations.Cover

/-!
# The fundamental cut matrix on the split graph

A labeling of the vertices by bits is determined by its value at one vertex
and its differences on the tree. Counting bits gives all elementary cuts.
An expansion in these cuts proves the parity identity for each chord.
-/
noncomputable section
namespace Reservations.Cover
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 900000

variable {V I E K J : Type} {n : ℕ}

namespace CycleTree

abbrev F := ZMod 2

def diff (f : V → F) (e : V × V) := f e.1 - f e.2

def Connected (t : I → V × V) : Prop :=
  ∀ f : V → F, (∀ i, f (t i).1 = f (t i).2) → ∀ u v, f u = f v

theorem cuts [Fintype V] [Fintype I] {t : I → V × V}
    (hc : Connected t) (count : Fintype.card V = Fintype.card I + 1) (v : V) :
    ∃ s : I → V → F, ∀ i k, diff (s i) (t k) = if k = i then 1 else 0 := by
  let L : (V → F) → (Option I → F) :=
    fun f => fun a => a.elim (f v) (fun k => diff f (t k))
  have hi : Function.Injective L := by
    intro f g h
    have he : f v = g v := congrFun h none
    have hh : ∀ k, (f - g) (t k).1 = (f - g) (t k).2 := by
      intro k
      have h' : diff f (t k) = diff g (t k) := congrFun h (some k)
      simp only [Pi.sub_apply, diff] at h' ⊢
      exact sub_eq_sub_iff_sub_eq_sub.mp h'
    funext u
    have eq := hc _ hh u v
    simpa only [Pi.sub_apply, he, sub_self, sub_eq_zero] using eq
  have hs : Function.Surjective L := by
    exact ((Fintype.bijective_iff_injective_and_card L).mpr
      ⟨hi, by simp only [Fintype.card_fun, Fintype.card_option, count]⟩).2
  choose s h using fun i : I => hs (fun k => if k = some i then 1 else 0)
  refine ⟨s, fun i k => ?_⟩
  have hh : diff (s i) (t k) = if some k = some i then 1 else 0 := congrFun (h i) (some k)
  simpa using hh

theorem expand [Fintype I] {t : I → V × V} (hc : Connected t)
    {s : I → V → F} (hs : ∀ i k, diff (s i) (t k) = if k = i then 1 else 0)
    (f : V → F) (a : V × V) :
    ∑ i, diff f (t i) * diff (s i) a = diff f a := by
  let g := fun u => ∑ i, diff f (t i) * s i u
  have hd (e : V × V) : diff g e = ∑ i, diff f (t i) * diff (s i) e := by
    simp only [diff, g, mul_sub, sum_sub_distrib]
  have he : ∀ k, (g - f) (t k).1 = (g - f) (t k).2 := by
    intro k
    have hh : diff g (t k) = diff f (t k) := by
      rw [hd]
      simp [hs]
    exact sub_eq_sub_iff_sub_eq_sub.mp hh
  rw [← hd]
  exact sub_eq_sub_iff_sub_eq_sub.mp (hc _ he a.1 a.2)


def asBool (a : F) := decide (a ≠ 0)

def column (j : J) (row : J → F) := asBool (row j)

theorem asBool_xor : ∀ a b : F, asBool (a-b) = (asBool a ^^ asBool b) := by decide

theorem bool_cast : ∀ a : F, (if asBool a then (1 : F) else 0) = a := by decide

theorem char : ∀ a : F, a+a = 0 := by decide

theorem asBool_diff (f : V → F) (e : V × V) :
    asBool (diff f e) = (asBool (f e.1) ^^ asBool (f e.2)) := asBool_xor _ _

theorem at_zero (j : J) : column j 0 = false := by simp [column, asBool]

def edgeRows (_t : Option I → V × V) (s : Option I → V → F)
    (q : J → V × V) (partner : I → J) (extra : K → J → F) :
    Rows I K (J → F) where
  left i j := diff (s (some i)) (q j)
  right i j := if j = partner i then 1 else 0
  mark i j := diff (s (some i)) (q j) - if j = partner i then 1 else 0
  extra := extra

theorem at_mark (t : Option I → V × V) (s : Option I → V → F)
    (q : J → V × V) (partner : I → J) (extra : K → J → F) (j : J) (i : I) :
    column j ((edgeRows t s q partner extra).mark i) =
    (column j ((edgeRows t s q partner extra).left i) ^^
     column j ((edgeRows t s q partner extra).right i)) :=
  asBool_xor _ _

theorem fundamental (B : Basis V I J) (s : Option I → V → F)
    (hs : ∀ i k, diff (s i) (B.tree k) = if k = i then 1 else 0) (extra : K → J → F) :
    B.Fundamental (edgeRows B.tree s B.chord B.partner extra) column := by
  constructor
  · intro i
    refine ⟨fun v => asBool (s (some i) v), ?_, ?_, fun j => asBool_diff _ _⟩
    · have h := asBool_diff (s (some i)) (B.tree (some i))
      rw [hs, ite_eq_left rfl] at h
      intro he
      dsimp only at he
      rw [he] at h
      simp [asBool] at h
    · intro t ht
      exact congrArg asBool (sub_eq_zero.mp ((hs (some i) t).trans (ite_eq_right ht)))
  · intro i j
    simp [column, edgeRows, asBool]

/-- Degree contributions modulo two, for a row evaluated at one chord. -/
theorem degree [Fintype I] (label : I → Edge n) (r : I → J → F) (j : J) (v : Fin n) :
    (mdeg (copies (chosen (fun i => column j (r i))) label) v : F) =
      ∑ i, (if v ∈ label i then (1:F) else 0) * r i j := by
  rw [degree_chosen, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases hv : v ∈ label i
  · simp only [hv, ite_true, one_mul, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, column]
    exact bool_cast _
  · simp [hv]

def test (f : V → Fin n) (v : Fin n) (u : V) : F := if v = f u then 1 else 0

theorem incident {f : V → Fin n} {v : Fin n} {a : V × V} {e : Edge n}
    (label : e = s(f a.1, f a.2)) (off : ¬ e.IsDiag) :
    (if v ∈ e then (1:F) else 0) = diff (test f v) a := by
  subst e
  simp only [Sym2.mk_isDiag_iff] at off
  by_cases ha : v = f a.1
  · have hb : v ≠ f a.2 := fun h => off (ha.symm.trans h)
    simp [diff, test, ha, off]
  by_cases hb : v = f a.2
  · have h : (0:F)-1 = 1 := by decide
    simp [diff, test, hb, Ne.symm off, h]
  simp [diff, test, ha, hb]


/-- Extras are indexed before identification. The embedding keeps exactly
the extras not contracted to loops. -/
structure Physical (G : Groups n I K) (E : Type) where
  l : I → Fin n × Fin n
  r : I → Fin n × Fin n
  extra : E → Fin (n+1) × Fin (n+1)
  root : E
  head : Fin n
  twin : extra root = (head.castSucc,Fin.last n)
  merge : Fin (n+1) → Fin n
  old : ∀ a, merge (Fin.castSucc a) = a
  keep : K ↪ E
  left : ∀ i, G.left i = s((l i).1,(l i).2)
  right : ∀ i, G.right i = s((r i).1,(r i).2)
  kept : ∀ k, G.extra k = s(merge (extra (keep k)).1,merge (extra (keep k)).2)
  drop : ∀ e, e ∉ Set.range keep → merge (extra e).1 = merge (extra e).2

namespace Physical
variable {G : Groups n I K} (A : Physical G E)

def liftPair (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) :=
  (e.1.castSucc,e.2.castSucc)

abbrev Chord := I ⊕ {e : E // e ≠ A.root}

def basis : Basis (Fin (n+1)) I A.Chord where
  tree t := t.elim (A.extra A.root) (fun i => liftPair (A.l i))
  chord j := Sum.elim (fun i => liftPair (A.r i)) (fun e => A.extra e.val) j
  partner := Sum.inl

theorem joins_const {X Y : Set (Fin n)} {e : Edge n} {p : Fin n × Fin n}
    (hj : Joins e X Y) (eq : e = s(p.1,p.2)) (f : Fin n → F) (he : f p.1 = f p.2) :
    ∃ x ∈ X, ∃ y ∈ Y, f x = f y := by
  obtain ⟨x,hx,y,hy,_,hx'⟩ := hj
  refine ⟨x,hx,y,hy,?_⟩
  rcases Sym2.eq_iff.mp (hx'.symm.trans eq) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact he
  · exact he.symm

theorem constant {X : Set (Fin n)} (hs : Spans G X) (f : Fin n → F)
    (he : ∀ i, f (A.l i).1 = f (A.l i).2 ∨ f (A.r i).1 = f (A.r i).2) :
    ∀ x ∈ X, ∀ y ∈ X, f x = f y := by
  induction hs with
  | singleton a =>
    intro x hx y hy
    rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]
  | @merge X Y i _ _ l r _ hx hy =>
    obtain ⟨x,hx',y,hy',h⟩ : ∃ x ∈ X, ∃ y ∈ Y, f x = f y := by
      rcases he i with hi|hi
      · exact joins_const l (A.left i) f hi
      · exact joins_const r (A.right i) f hi
    intro u hu v hv
    rcases hu with hu|hu <;> rcases hv with hv|hv
    · exact hx u hu v hv
    · exact (hx u hu x hx').trans (h.trans (hy y hy' v hv))
    · exact (hy u hu y hy').trans (h.symm.trans (hx x hx' v hv))
    · exact hy u hu v hv

theorem connected (hs : Spans G Set.univ) : Connected A.basis.tree := by
  intro f he u v
  have hold := A.constant hs (fun i => f i.castSucc) (fun i => .inl (he (some i)))
  have hh : f A.head.castSucc = f (Fin.last n) := by
    have h : f (A.extra A.root).1 = f (A.extra A.root).2 := he none
    rw [A.twin] at h
    exact h
  have ha : ∀ w, f w = f (Fin.last n) := by
    intro w
    refine Fin.lastCases rfl (fun i => ?_) w
    exact (hold i (Set.mem_univ _) A.head (Set.mem_univ _)).trans hh
  exact (ha u).trans (ha v).symm

abbrev Sides := Option I → Fin (n+1) → F

def Elementary (s : Sides (I := I) (n := n)) : Prop :=
  ∀ i k, diff (s i) (A.basis.tree k) = if k = i then 1 else 0

theorem exists_cuts [Fintype I] (hs : Spans G Set.univ) (size : Fintype.card I + 1 = n) :
    ∃ s, A.Elementary s := by
  obtain ⟨s,h⟩ := cuts (A.connected hs) (by simp [size]) (Fin.last n)
  refine ⟨s,fun i k => ?_⟩
  rw [h]
  split <;> simp_all

/-- Replacing the chosen tree edge by its partner is another transversal.
Consequently that partner crosses its own elementary cut. -/
theorem pair_crosses (hs : Spans G Set.univ) {s} (h : A.Elementary s) (i : I) :
    diff (s (some i)) (A.basis.chord (.inl i)) ≠ 0 := by
  intro hn
  let f := fun u : Fin n => s (some i) u.castSucc
  have c : ∀ k, f (A.l k).1 = f (A.l k).2 ∨ f (A.r k).1 = f (A.r k).2 := by
    intro k
    by_cases hk : k = i
    · subst k
      exact .inr (sub_eq_zero.mp hn)
    · exact .inl (sub_eq_zero.mp ((h (some i) (some k)).trans
        (ite_eq_right (by simpa using hk))))
  have eq := A.constant hs f c (A.l i).1 (Set.mem_univ _) (A.l i).2 (Set.mem_univ _)
  have he : diff (s (some i)) (A.basis.tree (some i)) = 0 := sub_eq_zero.mpr eq
  rw [h, ite_eq_left rfl] at he
  exact one_ne_zero he

def extraRow (s : Sides (I := I) (n := n)) (e : E) (j : A.Chord) : F :=
  (if e = A.root then diff (s none) (A.basis.chord j) else 0) +
  Sum.elim (fun _ => 0) (fun k => if e = k.val then 1 else 0) j

def rows (s : Sides (I := I) (n := n)) : Rows I K (A.Chord → F) :=
  edgeRows A.basis.tree s A.basis.chord A.basis.partner (fun k => A.extraRow s (A.keep k))

theorem extras_degree [Fintype E] [Fintype K] (hl : G.Loopless)
    (s : Sides (I := I) (n := n)) (j : A.Chord) (v : Fin n) :
    let f := test A.merge v
    ∑ k, (if v ∈ G.extra k then (1:F) else 0) * (A.rows s).extra k j =
      diff f (A.basis.tree none) * diff (s none) (A.basis.chord j) +
      Sum.elim (fun _ => (0 : F)) (fun k => diff f (A.extra k.val)) j := by
  intro f
  let u := fun e => diff f (A.extra e) * A.extraRow s e j
  calc
    _ = ∑ k, u (A.keep k) := by
      refine sum_congr rfl fun k _ => ?_
      rw [incident (a := A.extra (A.keep k)) (f := A.merge) (A.kept k) (hl.2.2.2 k)]
      rfl
    _ = ∑ e, u e := by
      rw [← sum_image A.keep.injective.injOn]
      refine sum_subset (subset_univ _) fun e _ he => ?_
      have eq := A.drop e (by
        rintro ⟨k,rfl⟩
        exact he (mem_image.mpr ⟨k,mem_univ _,rfl⟩))
      simp only [u, diff, f, test, eq, sub_self, zero_mul]
    _ = _ := by
      cases j with
      | inl i =>
        simp [u,extraRow, mul_ite, basis]
      | inr k =>
        simp [u,extraRow,mul_add,mul_ite,sum_add_distrib,basis]

/-- Identification takes degrees modulo two by summing the corresponding
incidences. In particular twin links have zero contribution. -/
theorem even [Fintype I] [Fintype E] [Fintype K] (hl : G.Loopless)
    (hs : Spans G Set.univ) {s} (h : A.Elementary s) (j : A.Chord) (v : Fin n) :
    Even (mdeg (G.used ((A.rows s).read (column j))) v) := by
  let f := test A.merge v
  have left : ∀ i, (if v ∈ G.left i then (1:F) else 0) =
      diff f (A.basis.tree (some i)) := by
    intro i
    apply incident _ (hl.1 i)
    simp [basis, liftPair, A.old, A.left]
  have right : ∀ i, (if v ∈ G.right i then (1:F) else 0) =
      diff f (A.basis.chord (.inl i)) := by
    intro i
    apply incident _ (hl.2.1 i)
    simp [basis, liftPair, A.old, A.right]
  have key := expand (s := s) (A.connected hs) (by
    intro i k
    rw [h]
    split <;> simp_all) f (A.basis.chord j)
  rw [Fintype.sum_option] at key
  have eq : (∑ i, diff f (A.basis.chord (.inl i)) * (A.rows s).right i j) +
      Sum.elim (fun _ => (0:F)) (fun k => diff f (A.extra k.val)) j =
      diff f (A.basis.chord j) := by
    cases j <;> simp [rows,edgeRows,basis,mul_ite]
  rw [← ZMod.natCast_eq_zero_iff_even]
  simp only [Groups.used, Rows.read, mdeg_add, Nat.cast_add]
  rw [degree, degree, degree, A.extras_degree hl]
  simp only [left, right]
  change (∑ i, diff f (A.basis.tree (some i)) * diff (s (some i)) (A.basis.chord j)) +
      (∑ i, diff f (A.basis.chord (.inl i)) * (A.rows s).right i j) +
      (diff f (A.basis.tree none) * diff (s none) (A.basis.chord j) +
       Sum.elim (fun _ => (0:F)) (fun k => diff f (A.extra k.val)) j) = 0
  rw [add_add_add_comm, add_comm (∑ i, diff f (A.basis.tree (some i)) * _), key, eq, char]

end Physical
end CycleTree
end Reservations.Cover
#print axioms Reservations.Cover.CycleTree.Physical.even
