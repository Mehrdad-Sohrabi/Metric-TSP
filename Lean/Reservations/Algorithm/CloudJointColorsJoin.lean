import CloudJointColors

/-! # Combining the colors while preserving a specified separation -/
namespace Reservations.Paper.Cable.Coloring
open Manuscript.Sparse Classical Finset
set_option maxHeartbeats 1000000

variable {ι : Type*} [LinearOrder ι] {S A B P Q U V : Finset ι}
  {parts : ι → Finset Key} {r : ι → Row} {u v : Key} {i j : ι}

structure Mark (S : Finset ι) (parts : ι → Finset Key) (r : ι → Row) : Prop where
  rank : ∀ i ∈ S, ∀ j ∈ S, (r i).1 = (r j).1 → i = j
  memx : ∀ i ∈ S, x (r i) ∈ parts i
  memy : ∀ i ∈ S, y (r i) ∈ parts i
  nx : ∀ i ∈ S, x (r i) ≠ z (r i)
  ny : ∀ i ∈ S, y (r i) ≠ z (r i)
  lit : ∀ i ∈ S, shade (r i) (x (r i)) = true
  dark : ∀ i ∈ S, shade (r i) (y (r i)) = false
  prior : ∀ i ∈ S, ∀ j ∈ S, j < i → ∀ a ∈ parts j, a ≠ z (r i) →
    ∀ b ∈ parts j, b ≠ z (r i) → shade (r i) a = shade (r i) b

theorem Mark.sub (M : Mark S parts r) (s : A ⊆ S) : Mark A parts r where
  rank i hi j hj := M.rank i (s hi) j (s hj)
  memx i hi := M.memx i (s hi)
  memy i hi := M.memy i (s hi)
  nx i hi := M.nx i (s hi)
  ny i hi := M.ny i (s hi)
  lit i hi := M.lit i (s hi)
  dark i hi := M.dark i (s hi)
  prior i hi j hj := M.prior i (s hi) j (s hj)

theorem Mark.cuts (M : Mark S parts r) : MarkedCuts S parts (x ∘ r) (y ∘ r) := by
  intro i hi
  refine ⟨M.memx i hi,M.memy i hi,z (r i),fun a => shade (r i) a = true,
    M.nx i hi,M.ny i hi,M.lit i hi,by simp [M.dark i hi],?_⟩
  intro j hj lt a ha na b hb nb
  dsimp only
  rw [M.prior i hi j hj lt a ha na b hb nb]

theorem Mark.classify (M : Mark S parts r) (hi : i ∈ S) (hj : j ∈ S) (lt : j < i)
    (a : Key) (ha : a ∈ parts j) (ne : a ≠ z (r i)) :
    shade (r i) a = here (r i) (r j) := by
  have h : x (r j) ≠ y (r j) := by
    intro e
    have q := M.lit j hj
    rw [e,M.dark j hj] at q
    contradiction
  unfold here side
  split
  · exact M.prior i hi j hj lt a ha ne _ (M.memy j hj) (by exact fun e => h (by grind))
  exact M.prior i hi j hj lt a ha ne _ (M.memx j hj) (by assumption)

structure Good (S : Finset ι) (parts : ι → Finset Key) (r : ι → Row)
    (P Q : Finset ι) (u v : Key) : Prop where
  red : P ⊆ S
  blue : Q ⊆ S
  first : FreeCuts P parts (x ∘ r) (y ∘ r)
  second : FreeCuts Q parts (x ∘ r) (y ∘ r)
  apart : Apart Q parts u v

theorem Good.join (M : Mark S parts r) (hi : i ∈ S)
    (last : ∀ j ∈ S, j ≤ i)
    (sa : A ⊆ S) (sb : B ⊆ S)
    (ax : ∀ j ∈ A, ∀ t ∈ parts j, t ≠ z (r i) → shade (r i) t = side (r i) u v)
    (bx : ∀ j ∈ B, ∀ t ∈ parts j, t ≠ z (r i) → shade (r i) t ≠ side (r i) u v)
    (a : Good A parts r P Q u (stay (r i) u v))
    (b : Good B parts r U V (other (r i) (side (r i) u v)) (z (r i))) :
    Good S parts r (insert i (P ∪ V)) (Q ∪ U) u v := by
  let p := fun t => shade (r i) t = side (r i) u v
  have l (j) (hj : j ∈ P) := ax j (a.red hj)
  have h (j) (hj : j ∈ V) := bx j (b.blue hj)
  have l' (j) (hj : j ∈ Q) := ax j (a.blue hj)
  have h' (j) (hj : j ∈ U) := bx j (b.red hj)
  have ps := a.red.trans sa
  have qs := a.blue.trans sa
  have vs := b.blue.trans sb
  have us := b.red.trans sb
  have newRed : Apart (P ∪ V) parts (x (r i)) (y (r i)) := by
    let d := side (r i) u v
    let w := other (r i) d
    let w' := if d then x (r i) else y (r i)
    have pw : ¬p w := by
      change shade (r i) (other (r i) d) ≠ d
      cases d <;> simp [other,M.lit i hi,M.dark i hi]
    have pw' : p w' := by
      change shade (r i) (if d then x (r i) else y (r i)) = d
      cases d <;> simp [M.lit i hi,M.dark i hi]
    have ar : Apart (V ∪ P) parts w w' := by
      apply Apart.lift (z:=z (r i)) (fun t => ¬p t) h
        (fun k hk t ht nt => not_not.mpr (l k hk t ht nt)) pw
      rw [ite_eq_right (not_not.mpr pw')]
      exact b.apart
    rw [union_comm]
    cases e : d
    · simpa only [w,w',e,other,reduceCtorEq,↓reduceIte] using ar
    simpa only [w,w',e,other,↓reduceIte] using ar.symm
  have cuts := FreeCuts.union_branch M.cuts ps vs a.first b.second p l h
  have cuts' := FreeCuts.union_branch M.cuts qs us a.second b.first p l' h'
  refine ⟨insert_subset hi (union_subset ps vs),union_subset qs us,
    cuts.insert_top (fun j hj => last j (union_subset ps vs hj)) newRed,cuts',?_⟩
  by_cases e : u = z (r i)
  · apply Apart.symm
    apply Apart.lift (z:=z (r i)) p l' h' (by simp [p,side,e])
    have ar := a.apart.symm
    simp only [stay,e,↓reduceIte] at ar ⊢
    simpa using ar
  apply Apart.lift (z:=z (r i)) p l' h' (by simp [p,side,e])
  by_cases q : shade (r i) v = side (r i) u v <;> simpa only [stay,e,↓reduceIte,p,q] using a.apart

end Reservations.Paper.Cable.Coloring
#print axioms Reservations.Paper.Cable.Coloring.Good.join
