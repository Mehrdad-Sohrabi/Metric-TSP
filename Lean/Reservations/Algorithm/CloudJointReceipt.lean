import CloudJointTable
import CloudJointDispatch
import CloudJointPaidRows
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # A static menu for adaptive batches

The principal rows use their original alternative and principal
class. Each secondary row uses its winning class and both winning
links. The connector table has just four tests per site, accounting
for the possibility of a reversed active row. -/
namespace Reservations.Paper.Cable.Receipt
open Flex Market ChoicesAt
set_option maxHeartbeats 770000
set_option maxRecDepth 8400

abbrev Card := Special × Source
abbrev Ticket := ℕ × Index × City
abbrev Stock := Quotes × List Card × List Ticket
abbrev Input := Stock × Dispatch × Result

def price (qs : Quotes) (e : Index) : ℚ :=
  ((qs.filter fun q => equal e q.2).getD 0 (0,(0,0))).1

def lowPrice (qs : Quotes) (e f : Index) :=
  if price qs e ≤ price qs f then e else f

def pairs (X Y : City) : Rows :=
  X.flatMap fun u => Y.map fun v => (u,v)

def fallback : Command := default

def sold (r : Command) (x : Ticket) : Index × City :=
  if r.1 then x.2 else
    let b := orderFrom r.2.2
    (b.2.2.2.2.1,unmask b.2.2.1)

def ordinary (qs : Quotes) (es : Rows) (cmd : List Command) (t : Ticket) : Source :=
  let r := cmd.reverse.getD t.1 fallback
  let p := (command r).1
  let q := sold r t
  let res := if equal (es.getD t.1 (0,0)) p.2.1 then p.2.2 else p.2.1
  (lowPrice qs res q.1,p.1,pairs p.1 q.2)

def other (s : History) (p : List Face) (t : Card) : Source :=
  let f := p.getD t.1.1 default
  if live s f.1 && f.2.2 then t.2 else special s t.1

def issue (x : Input) : List Source :=
  x.1.2.1.map (other x.2.2.1 x.2.1.2.2.2) ++
  x.1.2.2.map (ordinary x.1.1 x.2.2.2 x.2.1.2.2.1)

noncomputable section
open TSPGap RecursiveTSP.Pricing Finset
variable {n m : ℕ} {qs : Quotes} {d : Vec n}

structure Tariff (d : Vec n) (qs : Quotes) : Prop where
  ranks : ∀ (e f : Label n) (u v : Index), Names e u → Names f v →
    (price qs u ≤ price qs v ↔ d e ≤ d f)

theorem compare_spec {e f : Label n} {u v : Index}
    (h : Tariff d qs) (he : Names e u) (hf : Names f v) :
    Names (ChoicesAt.cheaper d e f) (lowPrice qs u v) := by
  rw [lowPrice,if_congr (h.ranks _ _ _ _ he hf) rfl rfl, ChoicesAt.cheaper]
  split
  · exact he
  exact hf

theorem pairs_spec {U V : Piece n} {X Y : City} (hu : Side U X) (hv : Side V Y) :
    Marks (betweenEdges U V) (pairs X Y) := by
  intro u v
  simp [pairs,List.mem_flatMap,hu u,hu v,hv u,hv v,mem_betweenEdges_pair]

theorem reverse_row {α : Type} (r : Fin m → α) (a : α) (k : ℕ) (bound : k ≤ m)
    (i : Fin m) (live : m ≤ k + i.val) :
    ((descending m k).map r).reverse.getD (i.val+k-m) a = r i := by
  induction k with
  | zero => omega
  | succ k ih =>
    have small : k < m := bound
    rw [descending,dite_eq_left small,List.map_append,List.reverse_append]
    by_cases eq : i.val + (k+1) = m
    · have id : (⟨m-(k+1),by omega⟩ : Fin m) = i := Fin.ext (by change m-(k+1) = i.val; omega)
      rw [eq,Nat.sub_self,id]
      rfl
    rw [show i.val + (k+1) - m = (i.val + k - m) + 1 by omega]
    exact ih small.le (by omega)

theorem command_at (r : Fin m → Command) (i : Fin m) :
    ((descending m m).map r).reverse.getD i.val fallback = r i := by
  simpa using reverse_row r fallback m le_rfl i (by omega)

theorem ordinary_spec {cmd : List Command} {t : Ticket} {es : Rows} {r : Command}
    {U C : Piece n} {a b alt held : Label n}
    (tariff : Tariff d qs)
    (hit : cmd.reverse.getD t.1 fallback = r)
    (left : Side U (command r).1.1)
    (mate : Names a (command r).1.2.1)
    (link : Names b (command r).1.2.2)
    (swap : Names alt (sold r t).1)
    (classSide : Side C (sold r t).2)
    (kept : Names held (es.getD t.1 (0,0))) :
    Good (ChoicesAt.cheaper d (if held = a then b else a) alt) U (betweenEdges U C)
      (ordinary qs es cmd t) := by
  unfold ordinary
  rw [hit]
  refine ⟨compare_spec tariff ?_ swap,left,pairs_spec left classSide⟩
  rw [if_congr (equal_iff kept mate) rfl rfl]
  split
  · exact link
  exact mate

end
end Reservations.Paper.Cable.Receipt
#print axioms Reservations.Paper.Cable.Receipt.ordinary_spec
