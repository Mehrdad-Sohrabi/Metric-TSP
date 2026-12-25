import Reservations.CycleTree
import Reservations.LocalWalls
import Reservations.Purchase
import Reservations.Hierarchy
import TSPGap.Split

/-!
# The physical occurrence graph of a purchased directed solution

Occurrences are indexed by LP units and packet positions. Both positions
of an auxiliary packet are used. The extras include the twin links before
identification. The full row at the root provides the additional tree edge.
-/
noncomputable section
namespace Reservations.Purchase
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall
open scoped Classical
set_option maxHeartbeats 1200000

variable {n : ℕ} {I P C : Type} {V : P → Type}

abbrev Cities (n : ℕ) := Fin (n+1)
abbrev Pair (n : ℕ) := Cities n × Cities n

def collapse (r : Fin n) (e : Pair n) : Option (Edge n) :=
  if mergeMap r e.1 = mergeMap r e.2 then none else some s(mergeMap r e.1,mergeMap r e.2)

theorem collapse_old (r : Fin n) (a : Fin n × Fin n) {e : Edge n}
    (h : e = s(a.1,a.2)) (off : ¬ e.IsDiag) :
    collapse r (Physical.liftPair a) = some e := by
  subst e
  simp [collapse,Physical.liftPair,mergeMap_castSucc,Sym2.mk_isDiag_iff] at off ⊢
  exact off

/-- Ordered positions of the original candidate arcs and of the links
offered for a split. The distinguished end is always the first one. -/
structure Offer (n : ℕ) (I P C : Type) where
  root : Fin n
  owner : I → P
  buy : C → Buy n I
  edge : C → Pair n
  old : C → Fin n × Fin n
  room : C → P
  arm : C → Bool → Bool → Fin n × Fin n
  primary : ∀ j d e, buy j = .primary d e →
    edge j = Physical.liftPair (old j) ∧ e = s((old j).1,(old j).2)
  extra : ∀ j e, buy j = .extra e → collapse root (edge j) = e
  auxiliary : ∀ j A, buy j = .auxiliary A → (edge j).2 ≠ Fin.last n ∧
    ∀ i b, A.label i b = s((arm j i b).1,(arm j i b).2)

namespace Offer
variable (F : Offer n I P C)

def scope (j : C) : Scope (Dir I) P :=
  match F.buy j with
  | .primary d _ => .primary d
  | .extra _ => .extra
  | .auxiliary _ => .auxiliary (F.room j)

def parent (d : Dir I) := F.owner d.1
def target (j : C) := (F.buy j).direction

theorem target_eq : F.target = fun j => (F.scope j).direction := by
  funext j
  unfold target scope
  cases F.buy j <;> rfl

def raw (main : Dir I → Edge n) (j : C) (b : Bool) : Pair n :=
  match F.buy j with
  | .auxiliary A => Physical.liftPair (F.arm j b (!(A.side b (main (A.direction b)))))
  | _ => F.edge j

def Paid (j : C) (b : Bool) : Prop := b = false ∨ ∃ A, F.buy j = .auxiliary A

variable [Fintype I] [Fintype C]
    {c : Edge n → ℝ} {cost : C → ℝ} {x : C → ℝ} {take : Dir I ↪ Units x}
    (M : Packets c x take cost)

structure Issued (F : Offer n I P C) (M : Packets c x take cost) : Prop where
  main : ∀ d, F.buy (take d).1 = .primary d (M.main d)
  emit : ∀ a : Units x, ∀ b, M.emit (a,b) = (F.buy a.1).make M.main b

def free (take : Dir I ↪ Units x) (a : Units x × Bool) : Prop :=
  ∀ d, a ≠ (take d,false)

abbrev Slot (take : Dir I ↪ Units x) :=
  {a : Units x × Bool // free take a ∧ F.Paid a.1.1 a.2}

def occurrence (a : F.Slot take) : Pair n := F.raw M.main a.val.1.1 a.val.2

variable {M F}

omit [Fintype I] [Fintype C] in
theorem Issued.collapse (m : F.Issued M) (a : F.Slot take) :
    Purchase.collapse F.root (F.occurrence M a) = M.emit a.val := by
  rcases a with ⟨⟨u,b⟩,_,h⟩
  change Purchase.collapse F.root (F.raw M.main u.1 b) = _
  rw [m.emit]
  change F.Paid u.1 b at h
  unfold raw
  cases he : F.buy u.1 with
  | primary d e =>
    have hb : b = false := by simpa [Paid,he] using h
    subst b
    have ho : M.emit (u,false) = some e := by rw [m.emit,he]; rfl
    obtain ⟨hp,hl⟩ := F.primary _ _ _ he
    rw [hp]
    exact collapse_old _ _ hl (M.usable _ _ ho)
  | extra e =>
    have hb : b = false := by simpa [Paid,he] using h
    subst b
    exact F.extra _ _ he
  | auxiliary A =>
    exact collapse_old _ _ ((F.auxiliary _ _ he).2 _ _) (A.usable _ _)

omit [Fintype I] [Fintype C] in
theorem Issued.valid (m : F.Issued M) (a : Units x × Bool) (ha : (M.emit a).isSome) :
    F.Paid a.1.1 a.2 := by
  rcases a with ⟨u,_|_⟩
  · exact .inl rfl
  rw [m.emit] at ha
  cases he : F.buy u.1 with
  | primary d e | extra e => simp [he, Buy.make] at ha
  | auxiliary A => exact .inr ⟨A,he⟩

def Issued.keep (m : F.Issued M) : ↥M.rest ↪ F.Slot take where
  toFun k := ⟨k.val,by
    intro d h
    exact (mem_sdiff.mp (mem_filter.mp k.property).1).2
      (mem_image.mpr ⟨d,mem_univ d,h.symm⟩),m.valid _ (mem_filter.mp k.property).2⟩
  inj' _ _ h := Subtype.ext (congrArg (fun a : F.Slot take => a.val) h)

theorem Issued.kept (m : F.Issued M) (k : ↥M.rest) :
    M.groups.extra k = s(mergeMap F.root (F.occurrence M (m.keep k)).1,
      mergeMap F.root (F.occurrence M (m.keep k)).2) := by
  have h : Purchase.collapse F.root (F.occurrence M (m.keep k)) = some (M.groups.extra k) :=
    (m.collapse _).trans (Option.some_get (mem_filter.mp k.property).2).symm
  unfold Purchase.collapse at h
  split at h
  · contradiction
  · exact (Option.some.inj h).symm

theorem Issued.drop (m : F.Issued M) (a : F.Slot take) (ha : a ∉ Set.range m.keep) :
    mergeMap F.root (F.occurrence M a).1 = mergeMap F.root (F.occurrence M a).2 := by
  by_contra he
  have e : (M.emit a.val).isSome := by rw [← m.collapse]; simp [Purchase.collapse,he]
  have h : a.val ∈ M.rest := by
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,?_⟩,e⟩
    intro h
    obtain ⟨d,_,hd⟩ := mem_image.mp h
    exact a.property.1 d hd.symm
  exact ha ⟨⟨a.val,h⟩,rfl⟩

/-- An extra occurrence chosen at the root before contracting the twins. -/
structure Root (F : Offer n I P C) (M : Packets c x take cost) where
  a : F.Slot take
  v : Fin n
  same : F.occurrence M a = (v.castSucc, Fin.last n)

def Issued.physical (m : F.Issued M) (r : F.Root M) : Physical M.groups (F.Slot take) where
  l i := F.old (take (i,false)).1
  r i := F.old (take (i,true)).1
  extra := F.occurrence M
  root := r.a
  head := r.v
  twin := r.same
  merge := mergeMap F.root
  old := mergeMap_castSucc _
  keep := m.keep
  left i := (F.primary _ _ _ (m.main (i,false))).2
  right i := (F.primary _ _ _ (m.main (i,true))).2
  kept := m.kept
  drop := m.drop

theorem Issued.main_eq (m : F.Issued M) (r : F.Root M) (d : Dir I) :
    (m.physical r).basis.primary d.1 d.2 = F.edge (take d).1 := by
  rw [(F.primary _ _ _ (m.main d)).1]
  rcases d with ⟨i,_|_⟩ <;> rfl

theorem Issued.extra_live (m : F.Issued M) (r : F.Root M) (a : F.Slot take) :
    (m.physical r).basis.Extra (F.occurrence M a) := by
  by_cases ha : a = r.a
  · subst a
    exact .inl rfl
  exact .inr ⟨.inr ⟨a,ha⟩,fun _ => nofun,rfl⟩

omit [Fintype I] [Fintype C] in
theorem Issued.unkept (m : F.Issued M) (a : Units x) (ha : F.target a.1 = none)
    (b : Bool) : free take (a,b) := by
  intro d hd
  have e : a = take d := congrArg Prod.fst hd
  simp [target,e,m.main,Buy.direction] at ha

theorem Issued.ordinary (m : F.Issued M) (r : F.Root M) (a : Units x)
    (free' : free take (a,false)) (hs : ¬ ∃ A, F.buy a.1 = .auxiliary A) :
    (m.physical r).basis.Extra (F.edge a.1) := by
  let z : F.Slot take := ⟨(a,false),free',.inl rfl⟩
  have he : F.occurrence M z = F.edge a.1 := by
    change F.raw M.main a.1 false = _
    unfold raw
    cases h : F.buy a.1 with
    | auxiliary A => exact False.elim (hs ⟨A,h⟩)
    | primary _ _ | extra _ => rfl
  exact he ▸ m.extra_live r z

theorem Issued.bought (m : F.Issued M) (r : F.Root M)
    (a : Units x) {A : Split n I} (ha : F.buy a.1 = .auxiliary A) (b : Bool) :
    (m.physical r).basis.Extra
      (Physical.liftPair (F.arm a.1 b (!(A.side b (M.main (A.direction b)))))) := by
  let z : F.Slot take := ⟨(a,b),m.unkept a (by rw [target,ha]; rfl) b,.inr ⟨A,ha⟩⟩
  simpa only [occurrence,z,raw,ha] using m.extra_live r z


section Rows
variable [PartialOrder P]
    {H : Cells (Cities n) V} {p : P} {d : V p} {t : Option (V p)} {j : C}

def arcs (F : Offer n I P C) (H : Cells (Cities n) V) : LocalArcs V C :=
  H.arcs F.scope F.parent F.edge

omit [Fintype I] [Fintype C] in
theorem unpack (h : F.arcs H p j = some (d,t)) :
    (F.scope j).counts F.parent p ∧ H.locate p (F.edge j).1 = some d ∧
    H.locate p (F.edge j).2 = t := by
  unfold arcs Cells.arcs at h
  split at h
  · rename_i c
    simp only [Cells.project,Option.map_eq_some_iff] at h
    obtain ⟨k,hk,h⟩ := h
    cases h
    exact ⟨c,hk,rfl⟩
  · contradiction

omit [Fintype I] [Fintype C] in
theorem old_of_ne {v : Cities n} (h : v ≠ Fin.last n) : ∃ u : Fin n, v = u.castSucc := by
  induction v using Fin.lastCases with
  | last => exact False.elim (h rfl)
  | cast u => exact ⟨u,rfl⟩

variable [DecidableEq I] [∀ p, DecidableEq (V p)] [∀ p, Fintype (V p)]
    {S : ∀ p, Finset (Test (V p))}

/- The full top row supplies an actual extra at the twin, including when
that occurrence becomes a loop after identification. -/
omit [Fintype I] in
theorem Issued.root_exists (m : F.Issued M) (top : P)
    (out : ∀ v, H.locate top v = none ↔ v = Fin.last n)
    (full : (⟨univ,univ⟩ : Test (V top)) ∈ S top)
    (hx : x ∈ TDI.cover (incidence S (F.arcs H) F.target) (demand S))
    (hb : ∀ j, x j = 0 ∨ x j = 1 ∨ x j = 2) : Nonempty (F.Root M) := by
  obtain ⟨a,ha⟩ := entering hx hb _ full (by norm_num [Test.demand,Test.wallSize])
  rcases e : F.arcs H top a.1 with _|⟨d,_|t⟩
  · simp [e,Test.coeff] at ha
  · obtain ⟨_,h1,h2⟩ := unpack e
    have ht := (out _).mp h2
    have hn : (F.edge a.1).1 ≠ Fin.last n := fun eq => by
      have he := (out _).mpr eq
      rw [he] at h1
      contradiction
    obtain ⟨v,hv⟩ := old_of_ne hn
    cases h : F.buy a.1 with
    | primary d l =>
      rw [(F.primary _ _ _ h).1] at ht
      exact False.elim (Fin.castSucc_ne_last _ ht)
    | auxiliary A => exact False.elim ((F.auxiliary _ _ h).1 ht)
    | extra l =>
      have free' := m.unkept a (by rw [target,h]; rfl) false
      refine ⟨⟨⟨(a,false),free',.inl rfl⟩,v,?_⟩⟩
      change F.raw M.main a.1 false = _
      unfold raw
      rw [h]
      exact Prod.ext hv ht
  · simp [e,Test.coeff] at ha

end Rows
end Offer
end Reservations.Purchase
#print axioms Reservations.Purchase.Offer.Issued.root_exists
#print axioms Reservations.Purchase.Offer.Issued.physical
