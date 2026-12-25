import Reservations.MultiLevel
import Reservations.Cover

/-!
# Purchasing the physical occurrences of §7

One primary per direction is distinguished. The remaining occurrences are
separate even if several use the same underlying edge. A column can emit
up to two physical labels, allowing auxiliary purchases on opposite sides
of the prescribed split. Absent labels represent unused slots, including
loops discarded when the two root copies are identified.
-/
noncomputable section
namespace Reservations.Purchase
open Finset Cover Multi TSPGap Matrix
open scoped Classical
set_option maxHeartbeats 1500000

variable {I C P : Type} {V : P → Type} {n : ℕ}

abbrev Dir (I : Type) := I × Bool

def mult (t : ℝ) : ℕ := if t = 0 then 0 else if t = 1 then 1 else 2
abbrev Units (x : C → ℝ) := Σ j, Fin (mult (x j))

theorem cast_mult {t : ℝ} (h : t = 0 ∨ t = 1 ∨ t = 2) :
    (mult t : ℝ) = t := by
  rcases h with rfl | rfl | rfl <;> norm_num [mult]

variable [Fintype C] [Fintype I] [DecidableEq I] [Fintype P] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))} {arcs : LocalArcs V C}
    {target : C → Option (Dir I)} {x : C → ℝ}

omit [Fintype I] [Fintype P] in
theorem choose_primary (hx : x ∈ TDI.cover (incidence S arcs target) (demand S)) :
    ∃ take : Dir I ↪ Units x, ∀ d, target (take d).1 = some d := by
  have exists_unit (d : Dir I) : ∃ a : Units x, target a.1 = some d := by
    have hd : (1 : ℝ) ≤ ∑ j, (if target j = some d then (1:ℝ) else 0)*x j :=
      hx.2 (.inr d)
    obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero (zero_lt_one.trans_le hd).ne'
    by_cases h : target j = some d
    · have h' : x j ≠ 0 := by simpa [h] using hj
      have hp : 0 < mult (x j) := by unfold mult; split_ifs <;> simp_all
      exact ⟨⟨j,0,hp⟩,h⟩
    · simp [h] at hj
  choose f hf using exists_unit
  refine ⟨⟨f,fun i j h => Option.some.inj ?_⟩,hf⟩
  exact (hf i).symm.trans ((congrArg (fun a : Units x => target a.1) h).trans (hf j))

def price (c : Edge n → ℝ) : Option (Edge n) → ℝ
  | some e => c e
  | none => 0

/-- Packet data for one realized cover. The first slot of a primary
is its designated label. The cost of every packet is bounded separately. -/
structure Packets (c : Edge n → ℝ) (x : C → ℝ) (take : Dir I ↪ Units x)
    (cost : C → ℝ) where
  emit : Units x × Bool → Option (Edge n)
  main : Dir I → Edge n
  least : I → Edge n
  kept : ∀ d, emit (take d,false) = some (main d)
  cheap : ∀ d : Dir I, c (least d.1) ≤ c (main d)
  usable : ∀ k e, emit k = some e → ¬e.IsDiag
  off : ∀ i, ¬(least i).IsDiag
  cap : ∀ a : Units x, p*(price c (emit (a,true))+price c (emit (a,false))) ≤ cost a.1

variable {c : Edge n → ℝ} {cost : C → ℝ} {take : Dir I ↪ Units x}

namespace Packets
variable (M : Packets c x take cost)

def keep (take : Dir I ↪ Units x) : Dir I ↪ Units x × Bool :=
  ⟨fun d => (take d,false),fun _ _ h => take.injective (congrArg Prod.fst h)⟩

def rest (M : Packets c x take cost) : Finset (Units x × Bool) :=
  (univ \ univ.image (keep take)).filter fun a => (M.emit a).isSome

def groups (M : Packets c x take cost) : Groups n I ↥(rest M) where
  left i := M.main (i,false)
  right i := M.main (i,true)
  repair := M.least
  extra k := (M.emit k.val).get (mem_filter.mp k.property).2

omit [DecidableEq I] in
theorem loopless : M.groups.Loopless := by
  refine ⟨fun i => M.usable _ _ (M.kept (i,false)), fun i => M.usable _ _ (M.kept (i,true)),
    M.off, fun k => M.usable k.val _ ?_⟩
  exact (Option.some_get (mem_filter.mp k.property).2).symm

omit [DecidableEq I] in
theorem cheapest : M.groups.Cheapest c := fun i => ⟨M.cheap (i,false),M.cheap (i,true)⟩

omit [DecidableEq I] in
theorem physical_eq : M.groups.physical c = ∑ a, price c (M.emit a) := by
  let f := fun a => price c (M.emit a)
  let kept := univ.image (keep take)
  have lo : (∑ k, c (M.groups.extra k)) = ∑ a ∈ univ \ kept, f a := by
    rw [← sum_filter_of_ne (p := fun a => (M.emit a).isSome = true) (f := f) (by
      intro a _ h
      cases he : M.emit a with
      | some e => rfl
      | none => simp [f,he,price] at h)]
    change (∑ k, c (M.groups.extra k)) = ∑ a ∈ M.rest, f a
    rw [← sum_coe_sort M.rest f]
    refine sum_congr rfl fun k _ => ?_
    have eq : M.emit k.val = some (M.groups.extra k) :=
      (Option.some_get (mem_filter.mp k.property).2).symm
    simp [f,eq,price]
  have hi : (∑ a ∈ kept, f a) =
      (∑ i, c (M.groups.left i)) + ∑ i, c (M.groups.right i) := by
    unfold kept
    rw [sum_image (keep take).injective.injOn,Fintype.sum_prod_type]
    have eq (d : Dir I) : f (keep take d) = c (M.main d) := by
      change price c (M.emit (take d,false)) = _
      rw [M.kept]; rfl
    simp only [eq,Fintype.sum_bool,sum_add_distrib]
    exact add_comm _ _
  unfold Groups.physical
  rw [lo,← hi,add_comm]
  exact sum_sdiff (subset_univ _)

omit [DecidableEq I] in
theorem physical_le (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) :
    p * M.groups.physical c ≤ cost ⬝ᵥ x := by
  rw [M.physical_eq,Fintype.sum_prod_type,mul_sum]
  calc
    _ ≤ ∑ a : Units x, cost a.1 := by
      refine sum_le_sum fun a _ => ?_
      rw [Fintype.sum_bool]
      exact M.cap a
    _ = cost ⬝ᵥ x := by
      rw [Fintype.sum_sigma]
      refine sum_congr rfl fun j _ => ?_
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cast_mult (h j),mul_comm]

end Packets


section Realized
variable {U : Type} {q : P} [∀ q, Fintype (V q)]

/- The number of distinct entering occurrences satisfies each requirement. -/
omit [Fintype P] [Fintype I] [∀ q, Fintype (V q)] in
theorem count (hx : x ∈ TDI.cover (incidence S arcs target) (demand S))
    (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) (X : Test (V q)) (hX : X ∈ S q) :
    X.demand ≤ ((univ.filter fun a : Units x =>
      Test.coeff (arcs q a.1) X = 1).card : ℝ) := by
  let i : Rows S ⊕ Dir I := .inl ⟨q,X,hX⟩
  refine (hx.2 i).trans ?_
  change (∑ j, incidence S arcs target i j * x j) ≤ _
  have eq : (∑ a : Units x, incidence S arcs target i a.1) =
      ∑ j, incidence S arcs target i j * x j := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun j _ => ?_
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,cast_mult (h j),mul_comm]
  rw [← eq]
  let A := fun a : Units x => incidence S arcs target i a.1
  have r : (∑ a, A a) = ∑ a ∈ univ.filter (fun a => A a = 1), (1:ℝ) := by
    rw [sum_filter]
    refine sum_congr rfl fun a _ => ?_
    change A a = if A a = 1 then 1 else 0
    have hb : A a = 0 ∨ A a = 1 := Multi.binary _ _
    rcases hb with e|e <;> norm_num [e]
  rw [r,sum_const,nsmul_eq_mul,mul_one]
  exact le_rfl

omit [Fintype P] [Fintype I] [∀ q, Fintype (V q)] in
theorem entering (hx : x ∈ TDI.cover (incidence S arcs target) (demand S))
    (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) (X : Test (V q))
    (hX : X ∈ S q) (hs : 0 < X.demand) :
    ∃ a : Units x, Test.coeff (arcs q a.1) X = 1 := by
  have hc := hs.trans_le (count hx h X hX)
  have hh : 0 < (univ.filter fun a : Units x => Test.coeff (arcs q a.1) X = 1).card :=
    by exact_mod_cast hc
  obtain ⟨a,ha⟩ := card_pos.mp hh
  exact ⟨a,(mem_filter.mp ha).2⟩

/- The full row forces two different occurrences, even if their labels
coincide. This argument tolerates failure of one arbitrary occurrence. -/
omit [Fintype P] [Fintype I] in
theorem full (hx : x ∈ TDI.cover (incidence S arcs target) (demand S))
    (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2)
    (L : Level U (V q)) (R : U → U → Prop)
    (complete : (⟨univ,univ⟩ : Test (V q)) ∈ S q)
    (bad : Finset (Units x)) (one : bad.card ≤ 1)
    (live : ∀ a : Units x, a ∉ bad → ∀ d, arcs q a.1 = some (d,none) →
        ∃ u v, L.part u = some d ∧ R u v ∧ L.part v = none) : L.FullTest R := by
  let X : Test (V q) := ⟨univ,univ⟩
  let J := univ.filter fun a : Units x => Test.coeff (arcs q a.1) X = 1
  have hc : (2:ℝ) ≤ J.card := by
    simpa [Test.demand, Test.wallSize,J,X] using count hx h X complete
  have two : 2 ≤ J.card := by exact_mod_cast hc
  have hn : ¬ J ⊆ bad := fun sub => by have := card_le_card sub; omega
  obtain ⟨a,ha,hb⟩ := not_subset.mp hn
  have he := (mem_filter.mp ha).2
  rcases e : arcs q a.1 with _|⟨d,_|t⟩
  · simp [e,Test.coeff] at he
  · exact ⟨d,live a hb d e⟩
  · simp [e,Test.coeff,X] at he

/- Interpret each contributing occurrence by a surviving connection.
Only connections with both endpoints off the specified wall are needed. -/
omit [Fintype P] [Fintype I] in
theorem wall (hx : x ∈ TDI.cover (incidence S arcs target) (demand S))
    (h : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2)
    (L : Level U (V q)) (R : U → U → Prop)
    (all : ∀ X, X ∈ S q ↔ X.Valid L.adj)
    (w : V q)
    (live : ∀ W : Set (V q), L.Inner w W → ∀ a : Units x, ∀ d t,
        arcs q a.1 = some (d,t) → d ∈ W → (∀ e, t = some e → e ≠ w ∧ e ∉ W) →
        ∃ u v, L.part u = some d ∧ R u v ∧ L.part v = t) :
    L.WallTest R w := by
  intro W hW
  let I₀ := W.toFinset
  have mem (d : V q) : d ∈ I₀ ↔ d ∈ W := Set.mem_toFinset
  have hw : w ∉ I₀ := fun h => hW.2.1 ((mem w).mp h)
  let X : Test (V q) := ⟨I₀,insert w I₀⟩
  have ws : X.wallSize = 1 := by simp [X,Test.wallSize,card_insert_of_notMem hw]
  have hX : X ∈ S q := by
    apply (all X).mpr
    refine ⟨⟨?_,subset_insert _ _,?_⟩,ws.le⟩
    · obtain ⟨d,hd⟩ := hW.1
      exact ⟨d,(mem d).mpr hd⟩
    · intro d hd e he
      by_cases hew : e = w
      · exact mem_insert.mpr (.inl hew)
      · exact mem_insert.mpr (.inr ((mem e).mpr (hW.2.2 d ((mem d).mp hd) e he hew)))
  obtain ⟨a,ha⟩ := entering hx h X hX (by norm_num [Test.demand,ws])
  rcases e : arcs q a.1 with _|⟨d,_|t⟩
  · simp [e,Test.coeff] at ha
  · have hd : d ∈ W := by simpa [Test.coeff,e,X,I₀] using ha
    obtain ⟨u,v,hu,hv,hp⟩ := live W hW a d none e hd (fun _ => nofun)
    exact ⟨d,hd,u,v,hu,hv,.inl hp⟩
  · have a₁ : d ∈ W ∧ (t ≠ w ∧ t ∉ W) := by simpa [Test.coeff,e,X,I₀] using ha
    obtain ⟨u,v,hu,hv,hp⟩ := live W hW a d (some t) e a₁.1
      (fun _ h => (Option.some.inj h) ▸ a₁.2)
    exact ⟨d,a₁.1,u,v,hu,hv,.inr ⟨t,hp,a₁.2⟩⟩

end Realized


/-- A witness for a single common split, with two sides available at each end.
The first Boolean indexes the two incident adjacencies. The second indexes
the two sides of the split. -/
structure Split (n : ℕ) (I : Type) where
  direction : Bool → Dir I
  side : Bool → Edge n → Bool
  label : Bool → Bool → Edge n
  correct : ∀ i b, side i (label i b) = b
  usable : ∀ i b, ¬(label i b).IsDiag
  upper : Bool → ℝ

def Split.other (A : Split n I) (main : Dir I → Edge n) (i : Bool) :=
  A.label i (!(A.side i (main (A.direction i))))

omit [Fintype I] [DecidableEq I] in
theorem Split.opposite (A : Split n I) (main : Dir I → Edge n) (i : Bool) :
    A.side i (A.other main i) ≠ A.side i (main (A.direction i)) := by
  rw [other, A.correct]
  cases A.side i (main (A.direction i)) <;> decide

inductive Buy (n : ℕ) (I : Type) where
  | primary (d : Dir I) (e : Edge n)
  | extra (e : Option (Edge n))
  | auxiliary (A : Split n I)

namespace Buy

def direction : Buy n I → Option (Dir I)
  | .primary d _ => some d
  | _ => none

def value (c : Edge n → ℝ) : Buy n I → ℝ
  | .primary _ e => p*c e
  | .extra e => p*price c e
  | .auxiliary A => p*(A.upper true + A.upper false)

def make (main : Dir I → Edge n) : Buy n I → Bool → Option (Edge n)
  | .primary _ e,b => if b then none else some e
  | .extra e,b => if b then none else e
  | .auxiliary A,b => some (A.other main b)

def Good (c : Edge n → ℝ) (least : I → Edge n) : Buy n I → Prop
  | .primary d e => ¬e.IsDiag ∧ c (least d.1) ≤ c e
  | .extra e => ∀ a, e = some a → ¬a.IsDiag
  | .auxiliary A => ∀ i b, c (A.label i b) ≤ A.upper i

variable {least : I → Edge n}

omit [Fintype I] [DecidableEq I] in
theorem paid {j : Buy n I} (g : j.Good c least) (main : Dir I → Edge n) :
    p*(price c (j.make main true)+price c (j.make main false)) ≤ j.value c := by
  cases j with
  | primary d e => simp [make,price,value]
  | extra e => simp [make,price,value]
  | auxiliary A =>
    exact mul_le_mul_of_nonneg_left (add_le_add (g true _) (g false _)) (by norm_num [p])

omit [Fintype I] [DecidableEq I] in
theorem off {j : Buy n I} (g : j.Good c least) (main : Dir I → Edge n)
    (b : Bool) (e : Edge n) (he : j.make main b = some e) : ¬e.IsDiag := by
  cases j with
  | primary d a =>
    cases b
    · exact (Option.some.inj he) ▸ g.1
    · contradiction
  | extra a =>
    cases b
    · exact g e he
    · contradiction
  | auxiliary A =>
    have h : A.other main b = e := Option.some.inj he
    rw [← h]
    exact A.usable _ _

omit [Fintype I] [DecidableEq I] [Fintype C] in
theorem packets (buy : C → Buy n I) (g : ∀ j, (buy j).Good c least)
    (hl : ∀ i, ¬(least i).IsDiag)
    (ht : ∀ d, (buy (take d).1).direction = some d) :
    ∃ M : Packets c x take (fun j => (buy j).value c), M.least = least ∧
      (∀ d, buy (take d).1 = .primary d (M.main d)) ∧
      (∀ a : Units x, ∀ b, M.emit (a,b) = (buy a.1).make M.main b) := by
  have ex (d : Dir I) : ∃ e, buy (take d).1 = .primary d e := by
    have h := ht d
    cases he : buy (take d).1 with
    | primary d' e =>
      rw [he] at h
      exact ⟨e,by rw [show d' = d from Option.some.inj h]⟩
    | extra _ | auxiliary _ => simp [he,direction] at h
  choose main hm using ex
  let M : Packets c x take (fun j => (buy j).value c) :=
    { emit := fun a => (buy a.1.1).make main a.2
      main := main
      least := least
      kept := fun d => by simp [hm,make]
      cheap := fun d => by
        have h := g (take d).1
        rw [hm] at h
        exact h.2
      usable := fun k => off (g k.1.1) main k.2
      off := hl
      cap := fun a => paid (g a.1) main }
  exact ⟨M,rfl,hm,fun _ _ => rfl⟩

end Buy

/-- The original merger tree is specified before directions are chosen.
Every eligible label must cross its own merger. -/
inductive Original (buy : C → Buy n I) (least : I → Edge n) : Set (Fin n) → Prop where
  | singleton (v : Fin n) : Original buy least {v}
  | merge {A B : Set (Fin n)} (i : I) (a : Original buy least A) (b : Original buy least B)
      (base : Joins (least i) A B)
      (labels : ∀ j t e, buy j = .primary (i,t) e → Joins e A B) : Original buy least (A ∪ B)

omit [DecidableEq I] in
theorem Original.spans {buy : C → Buy n I} {least : I → Edge n}
    (M : Packets c x take cost) (eq : M.least = least)
    (hm : ∀ d, buy (take d).1 = .primary d (M.main d)) {A : Set (Fin n)}
    (h : Original buy least A) : Spans M.groups A := by
  induction h with
  | singleton v => exact .singleton v
  | merge i _ _ base labels ha hb =>
    refine .merge i ha hb (labels _ _ _ (hm (i,false))) (labels _ _ _ (hm (i,true))) ?_
    rw [← eq] at base
    exact base

section FromLP
variable {U R : Type} [PartialOrder P] [DecidableEq P] [PartialOrder R]
    [Fintype R] [DecidableEq R] [DecidableEq U] [∀ q, Fintype (V q)]
    {adj : ∀ q, V q → V q → Prop} {least : I → Edge n}

/-- Derive a loopless physical cover and its price directly from a
fractional offer for each laminar packing. Its groups and extras retain
their labeling, so the wall and parity arguments can use these same units. -/
theorem purchased (buy : C → Buy n I) (g : ∀ j, (buy j).Good c least)
    (hl : ∀ i, ¬(least i).IsDiag) (tree : Original buy least Set.univ)
    (L : Lift S arcs (fun j => (buy j).direction) U R)
    (conn : ∀ q d e, Relation.ReflTransGen (adj q) d e)
    (allTests : ∀ q X, X ∈ S q ↔ X.Valid (adj q))
    (hc : ∀ j, 0 ≤ (buy j).value c)
    (available : ∀ i, ∃ j, incidence S arcs (fun k => (buy k).direction) i j = 1)
    {cap : ℝ}
    (offer : let A := incidence S arcs (fun j => (buy j).direction)
             let f := fun j => (buy j).value c
             ∀ y ∈ TDI.packing A f, Laminar y → ∃ u : C → ℝ, 0 ≤ u ∧
               (∀ i, 0 < y i → demand S i ≤ (A *ᵥ u) i) ∧
               f ⬝ᵥ u + (2-3*p)*(∑ i, c (least i)) ≤ cap) :
    ∃ x ∈ TDI.cover (incidence S arcs (fun j => (buy j).direction)) (demand S),
      (∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) ∧
      ∃ (take : Dir I ↪ Units x) (M : Packets c x take (fun j => (buy j).value c)),
        M.least = least ∧ (∀ d, buy (take d).1 = .primary d (M.main d)) ∧
        (∀ a : Units x, ∀ b, M.emit (a,b) = (buy a.1).make M.main b) ∧
        M.groups.Loopless ∧ M.groups.Cheapest c ∧ Spans M.groups Set.univ ∧
        p*M.groups.physical c + (2-3*p)*M.groups.minimum c ≤ cap := by
  let f := fun j => (buy j).value c
  obtain ⟨x,hx,hb,hp⟩ := Multi.priced L conn allTests (cost := f) hc available
    (cap := cap-(2-3*p)*(∑ i, c (least i))) (by
      intro y hy lam
      obtain ⟨u,hu,paid,cost⟩ := offer y hy lam
      exact ⟨u,hu,paid,le_sub_iff_add_le.mpr cost⟩)
  obtain ⟨take,ht⟩ := choose_primary hx
  obtain ⟨M,eq,hm,em⟩ := Buy.packets buy g hl ht
  refine ⟨x,hx,hb,take,M,eq,hm,em,M.loopless,M.cheapest,tree.spans M eq hm,?_⟩
  have hmin : M.groups.minimum c = ∑ i, c (least i) := by
    change ∑ i, c (M.least i) = _
    rw [eq]
  rw [hmin]
  exact le_sub_iff_add_le.mp ((M.physical_le hb).trans hp)

end FromLP
end Reservations.Purchase
