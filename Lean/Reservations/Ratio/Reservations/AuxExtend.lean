import Reservations.FullPrices
import Reservations.AdvanceSweep
import Reservations.RuleThree

/-!
# Adding auxiliary columns to an offer

Special walls need auxiliary arcs (§"The covering argument", auxiliary arcs
between the opposite designated children of two flexible directions at a wall).
The threshold offer of `ThresholdOffer` has none. Here any offer `F` is extended
by a family of auxiliary columns `aux : Aux → AuxCol`, on the column type
`C ⊕ Aux`, and everything proved about `F` and its diagram carries over:

* `Offer.withAux`, with `joined_withAux` and `original_withAux` (both only look at
  primary columns);
* `Diagram.withAux`: the same hierarchy, regions, heads and virtual edges;
  `withAux_admissible` reduces `Admissible` to a `SplitData` for each new column
  when `F` has no auxiliary columns; `withAux_nested`, `withAux_virtual`;
* `PrimaryFlow.withAux`: the same pools; `withAux_column_cost` keeps the price
  of every restored label portion when extras are unique per arc;
* `withAux_good`, `costs_aux`: an auxiliary column costs `p(u₀ + u₁)`;
* `incidence_aux`: an auxiliary column enters a test at its node exactly when its
  head is inside and its tail outside; `incidence_nonneg`.

Nothing here depends on the choice of heads or pools.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C Aux : Type}

/-- The data of one auxiliary column: its split, its arc, its node and its arm labels. -/
structure AuxCol (n : ℕ) (I P : Type) where
  split : Split n I
  edge : Pair n
  room : P
  arm : Bool → Bool → Fin n × Fin n
  tail : edge.2 ≠ Fin.last n
  label : ∀ i b, split.label i b = s((arm i b).1,(arm i b).2)

/-- An offer extended by auxiliary columns. -/
def withAux (F : Offer n I P C) (aux : Aux → AuxCol n I P) : Offer n I P (C ⊕ Aux) where
  root := F.root
  owner := F.owner
  buy := Sum.elim F.buy fun a => .auxiliary (aux a).split
  edge := Sum.elim F.edge fun a => (aux a).edge
  old := Sum.elim F.old fun _ => (F.root,F.root)
  room := Sum.elim F.room fun a => (aux a).room
  arm := Sum.elim F.arm fun a => (aux a).arm
  primary := by
    rintro (j|a) d e h
    · exact F.primary j d e h
    · simp at h
  extra := by
    rintro (j|a) e h
    · exact F.extra j e h
    · simp at h
  auxiliary := by
    rintro (j|a) A h
    · exact F.auxiliary j A h
    · simp only [Sum.elim_inr,Buy.auxiliary.injEq] at h
      subst h
      exact ⟨(aux a).tail,(aux a).label⟩

variable (F : Offer n I P C) (aux : Aux → AuxCol n I P)

theorem withAux_buy_inr (a : Aux) : (F.withAux aux).buy (.inr a) = .auxiliary (aux a).split :=
  rfl

theorem withAux_scope_inl (j : C) : (F.withAux aux).scope (.inl j) = F.scope j := rfl

theorem withAux_scope_inr (a : Aux) :
    (F.withAux aux).scope (.inr a) = .auxiliary (aux a).room := rfl

theorem joined_withAux {X : Set (Cities n)} (h : F.Joined X) : (F.withAux aux).Joined X := by
  induction h with
  | singleton x => exact .singleton x
  | merge i _ _ link iha ihb =>
    refine .merge i iha ihb ?_
    rintro (j|a) e hj
    · exact link j e hj
    · simp [withAux] at hj

theorem original_withAux {least : I → Edge n} {X : Set (Fin n)}
    (h : Original F.buy least X) : Original (F.withAux aux).buy least X := by
  induction h with
  | singleton v => exact .singleton v
  | merge i _ _ base labels iha ihb =>
    refine .merge i iha ihb base ?_
    rintro (j|a) t e hj
    · exact labels j t e hj
    · simp [withAux] at hj

theorem withAux_good {c : Edge n → ℝ} {least : I → Edge n} (good : ∀ j, (F.buy j).Good c least)
    (agood : ∀ a i b, c ((aux a).split.label i b) ≤ (aux a).split.upper i) :
    ∀ j, ((F.withAux aux).buy j).Good c least := by
  rintro (j|a)
  · exact good j
  · exact agood a

theorem costs_inl (c : Edge n → ℝ) (j : C) :
    Diagram.costs (F.withAux aux) c (.inl j) = Diagram.costs F c j := rfl

/-- An auxiliary column costs `p` times the sum of its two upper prices. -/
theorem costs_aux (c : Edge n → ℝ) (a : Aux) :
    Diagram.costs (F.withAux aux) c (.inr a) =
      p * ((aux a).split.upper true + (aux a).split.upper false) := rfl

variable [PartialOrder P] {V : P → Type} {H : Cells (Cities n) V}

/-- The same diagram on the extended offer. -/
def Diagram.withAux (D : Diagram F H) : Diagram (F.withAux aux) H where
  top := D.top
  exterior := D.exterior
  above := D.above
  partition := D.partition
  rootChild := D.rootChild
  internal p d := joined_withAux F aux (D.internal p d)
  region := D.region
  original i b := joined_withAux F aux (D.original i b)
  disjoint := D.disjoint
  within := D.within
  design := D.design
  child := D.child
  contained := D.contained
  eligible := by
    rintro (j|a) i b e h
    · exact D.eligible j i b e h
    · simp [Reservations.Purchase.Offer.withAux] at h
  adj := D.adj
  connected := D.connected
  virtual := D.virtual

variable {F aux} (D : Diagram F H)

/-- With no auxiliary column in `F`, the extended diagram is admissible as soon as every new
column has its split data. -/
theorem withAux_admissible (noaux : ∀ j A, F.buy j ≠ .auxiliary A)
    (data : ∀ a, Nonempty (SplitData (D.withAux F aux) (.inr a) (aux a).split)) :
    (D.withAux F aux).Admissible := by
  rintro (j|a) A h
  · exact absurd h (noaux j A)
  · simp only [withAux,Sum.elim_inr,Buy.auxiliary.injEq] at h
    subst h
    exact data a

theorem withAux_nested (lam : D.Nested) : (D.withAux F aux).Nested := lam

theorem withAux_virtual (vir : D.Virtual) : (D.withAux F aux).Virtual :=
  ⟨vir.edge,vir.union,vir.linked⟩

theorem withAux_tail (d : Dir I) : (D.withAux F aux).tail d = D.tail d := rfl

section Pools
variable {x c : Edge n → ℝ} {s : I → ℝ} [Fintype I]

variable (aux) in
/-- The same pools on the extended offer. -/
def PrimaryFlow.withAux (A : PrimaryFlow F x c s) : PrimaryFlow (F.withAux aux) x c s where
  a := A.a
  u := A.u
  v := A.v
  nn := A.nn
  vol := A.vol
  split := A.split
  prim d h t hne := by
    obtain ⟨j,hs,he⟩ := A.prim d h t hne
    exact ⟨.inl j,hs,he⟩
  pick d := by
    obtain ⟨j,hs,he⟩ := A.pick d
    exact ⟨.inl j,hs,he⟩
  price := A.price
  extras h t h1 h2 := by
    obtain ⟨j,hs,he⟩ := A.extras h t h1 h2
    exact ⟨.inl j,hs,he⟩

omit [PartialOrder P] in
/-- When the extras of `F` with one arc all cost the same, every restored label portion
keeps its price on the extended offer. -/
theorem PrimaryFlow.withAux_column_cost (A : PrimaryFlow F x c s)
    (uniq : ∀ j j', F.scope j = .extra → F.scope j' = .extra → F.edge j = F.edge j' →
      Diagram.costs F c j = Diagram.costs F c j')
    {l : PrimaryFlow.LabelPart n I} (hl : 0 < (A.withAux aux).weight l) :
    Diagram.costs (F.withAux aux) c ((A.withAux aux).column l) =
      Diagram.costs F c (A.column l) := by
  have hl' : 0 < A.weight l := hl
  obtain ⟨s1,e1⟩ := (A.withAux aux).column_eq hl
  obtain ⟨s2,e2⟩ := A.column_eq hl'
  rcases h : (A.withAux aux).column l with j|a
  · rw [h] at s1 e1
    exact uniq j _ s1 s2 (e1.trans e2.symm)
  · rw [h,withAux_scope_inr] at s1
    exact absurd s1 (by simp)

omit [PartialOrder P] in
theorem PrimaryFlow.withAux_loss (A : PrimaryFlow F x c s) (m : I → ℝ) :
    (A.withAux aux).loss m = A.loss m := rfl

end Pools

section Incidence
variable (S : ∀ q, Finset (Test (V q)))

/-- Incidence entries of any offer are nonnegative. -/
theorem incidence_nonneg {C' : Type} (G : Offer n I P C') (r : Rows S ⊕ Dir I) (j : C') :
    0 ≤ incidence S (G.arcs H) G.target r j := by
  rcases r with ⟨q,X⟩|d
  · exact Test.coeff_pos _ _
  · unfold incidence
    simp only [Matrix.of_apply]
    split_ifs <;> norm_num

/-- An auxiliary column enters a test at its node when its head is inside the test and its
tail outside. -/
theorem incidence_aux {q : P} (X : ↥(S q)) (a : Aux) (hq : q = (aux a).room)
    (hh : (aux a).edge.1 ∈ H.expand X.val.inside) (ht : (aux a).edge.2 ∉ H.expand X.val.outside) :
    incidence S ((F.withAux aux).arcs H) (F.withAux aux).target (.inl ⟨q,X⟩) (.inr a) = 1 := by
  subst hq
  show Test.coeff ((F.withAux aux).arcs H (aux a).room (.inr a)) X.val = 1
  unfold arcs Cells.arcs
  rw [if_pos (show ((F.withAux aux).scope (.inr a)).counts (F.withAux aux).parent (aux a).room
    from rfl),H.local_coeff]
  show (if (aux a).edge.1 ∈ H.expand X.val.inside ∧ (aux a).edge.2 ∉ H.expand X.val.outside
    then (1:ℝ) else 0) = 1
  exact if_pos ⟨hh,ht⟩

/-- An auxiliary column enters no test away from its node. -/
theorem incidence_aux_off {q : P} (X : ↥(S q)) (a : Aux) (hq : q ≠ (aux a).room) :
    incidence S ((F.withAux aux).arcs H) (F.withAux aux).target (.inl ⟨q,X⟩) (.inr a) = 0 := by
  show Test.coeff ((F.withAux aux).arcs H q (.inr a)) X.val = 0
  unfold arcs Cells.arcs
  rw [if_neg (show ¬((F.withAux aux).scope (.inr a)).counts (F.withAux aux).parent q from hq)]
  rfl

end Incidence

end Reservations.Purchase.Offer
