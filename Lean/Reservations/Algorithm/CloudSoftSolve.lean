import CloudSoftSelector
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Interval optimization with fixed boundary states

A table stores the chosen states, never a cumulative weight. Each
test recomputes its score directly from the original rationals.
This also gives a uniform size bound on invalid inputs. -/
namespace Reservations.Paper.Polygon
open Finset
open Reservations.Exterior.Code (choose choose_spec)
set_option maxHeartbeats 1350000
set_option maxRecDepth 7200

def read (T : Table) (k : Key) :=
  (((T.filter fun z => decide (z.1 = k)).map Prod.snd).getD 0 [])

def value (E : Scores) (W : Choice) :=
  (E.map fun e => if W.contains e.1 && W.contains e.2.1 then e.2.2 else 0).sum

def combine (T : Table) (k : Key) (c : State) :=
  read T (k.1,c) ++ read T (c,k.2)

def options (A : Choice) (E : Scores) (T : Table) (k : Key) :=
  let h := pivot E k.1.1 k.2.1
  (A.filter fun s => decide (s.1 = h)).map (combine T k)

def move (A : Choice) (E : Scores) (T : Table) (k : Key) :=
  if decide (k.1.1+1 < k.2.1) then choose (value E) (options A E T k) [] else [k.1,k.2]

def update (A : Choice) (E : Scores) (T : Table) (k : Key) :=
  A.filter (move A E T k).contains

def Wins (A : Choice) (E : Scores) (a b : State) (W : Choice) : Prop :=
  Window A a b W.toFinset ∧ ∀ X, Window A a b X → score E X ≤ value E W

def Valid (A : Choice) (E : Scores) (T : Table) (d : ℕ) :=
  ∀ a ∈ A, ∀ b ∈ A, a.1 < b.1 → b.1 ≤ a.1 + d → Wins A E a b (read T (a,b))

variable {A : Choice} {a b c : State} {E : Scores} {T : Table} {d : ℕ}

theorem value_eq (E : Scores) (W : Choice) : value E W = score E W.toFinset := by
  unfold value score earn
  simp only [List.mem_toFinset,Bool.and_eq_true,List.contains_iff_mem]

theorem op_iff {W : Choice} : W ∈ options A E T (a,b) ↔
    ∃ c ∈ A, c.1 = pivot E a.1 b.1 ∧ combine T (a,b) c = W := by
  simp only [options,List.mem_map,List.mem_filter,decide_eq_true_eq,and_assoc]

theorem update_wins
    (ordered : Ordered E) (planar : Planar E) (defined : ∀ i, a.1 < i → i < b.1 → ∃ u ∈ A, u.1 = i)
    (h : Valid A E T d) (ha : a ∈ A) (hb : b ∈ A) (lt : a.1 < b.1) (hi : b.1 ≤ a.1 + (d+1)) :
    Wins A E a b (update A E T (a,b)) := by
  suffices good : Wins A E a b (move A E T (a,b)) by
    have repr : (update A E T (a,b)).toFinset = (move A E T (a,b)).toFinset := by
      ext u
      simp only [update,List.mem_toFinset,List.mem_filter,List.contains_iff_mem]
      exact and_iff_right_of_imp fun hu => good.1.has _ (List.mem_toFinset.mpr hu)
    refine ⟨repr.symm ▸ good.1,fun X hX => ?_⟩
    rw [value_eq,repr,←value_eq]
    exact good.2 X hX
  simp only [move,decide_eq_true_eq]
  split
  case isFalse no =>
    have adj : b.1 = a.1 + 1 := by omega
    refine ⟨by simpa using Window.two ha hb adj,?_⟩
    intro X hX
    rw [hX.unique_two adj,value_eq]
    simp
  rename_i step
  obtain ⟨left,right,sep⟩ := separates planar step
  obtain ⟨u,hu,v⟩ := defined _ left right
  have ne := List.ne_nil_of_mem (op_iff (T:=T) (a:=a) (b:=b) (E:=E) |>.mpr
    (show ∃ c ∈ A, c.1 = pivot E a.1 b.1 ∧ combine T (a,b) c = combine T (a,b) u
      from ⟨u,hu,v,rfl⟩))
  have parts (p) (hp : p ∈ A) (eq : p.1 = pivot E a.1 b.1) :
      Wins A E a p (read T (a,p)) ∧ Wins A E p b (read T (p,b)) :=
    ⟨h a ha p hp (by omega) (by omega),h p hp b hb (by omega) (by omega)⟩
  obtain ⟨hit,max⟩ := choose_spec (value E) (options A E T (a,b)) [] ne
  constructor
  · obtain ⟨p,hp,eq,win⟩ := op_iff.mp hit
    have w := parts p hp eq
    rw [←win,combine,List.toFinset_append]
    exact w.1.1.join w.2.1
  intro X hX
  obtain ⟨p,hp,eq,Y,Z,l,r,rfl⟩ := hX.cut _ left.le right.le
  obtain ⟨winL,winR⟩ := parts p hp eq
  apply le_trans _ (max _ (op_iff.mpr ⟨p,hp,eq,rfl⟩))
  rw [value_eq,combine,List.toFinset_append]
  have l₁ := winL.2 _ l
  have r₁ := winR.2 _ r
  rw [value_eq] at l₁ r₁
  exact sub_nonpos.mp (by
    rw [score_split l r winL.1 winR.1 ordered (eq.symm ▸ sep)]
    exact add_nonpos (sub_nonpos.mpr l₁) (sub_nonpos.mpr r₁))

end Reservations.Paper.Polygon
#print axioms Reservations.Paper.Polygon.update_wins
