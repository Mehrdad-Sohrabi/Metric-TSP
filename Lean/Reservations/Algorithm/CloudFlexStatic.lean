import CloudJointInputSpec
import CloudJointMarkSetup
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Ordinary bridge and marker rows in their two required orders

The input consists of all scheduled sites in global order. Dropping
the chosen sites leaves the complement in increasing order. We use
this order for ticket numbers and its reverse for parity decisions.
-/
namespace Reservations.Paper.Cable.OldRows
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Batch.Network
open Flex
set_option maxHeartbeats 1350000
set_option maxRecDepth 9500

abbrev Faces := (City × City) × City × City
abbrev Keys := Index × Index × Index
abbrev Sample := (Index × ℚ × Bool) × Faces × Keys
abbrev Line := Sample × Rows
abbrev Rule := List ℕ × List Line

def skip (chosen : List ℕ) (l : Line) := !(chosen.contains l.1.1.1.1)

def remain (r : Rule) := r.2.filter (skip r.1)

def oldPair (s : Sample) : PairRow := (s.2.1.1.1,s.2.2.1,s.2.2.2.1)

def item (v : Vectors) (l : Line) : Board.Item :=
  (l.1.1.1,(l.1.1.2.2,oldPair l.1),(v,l.1.1.2.1,l.1.2.1.1),l.1.2.1.2.1,l.2)

def coupon (s : Sample) (k : ℕ) : Receipt.Ticket := (k,s.2.2.2.2,s.2.1.2.2)

def items (v : Vectors) (r : Rule) := ((remain r).map (item v)).reverse

def issue (a : List Line) (k : ℕ) : Receipt.Ticket := coupon (a.getD k default).1 k

def tickets (r : Rule) := (List.range (remain r).length).map (issue (remain r))

def recover (a : List Line) (k : ℕ) : MarkerBuild.Rest :=
  (issue a k, oldPair (a.getD k default).1)

def marker (r : Rule) := ((List.range (remain r).length).map (recover (remain r))).reverse

noncomputable section
open scoped Classical
variable {m n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {T : Labels (n+1)} {W : Realized L T}
  {code : ℤ ↪ ℕ} {S : Finset (Fin L.m)} {i : Fin L.m}
  {r : Rule} {v : Vectors} {l : Line} {s : Sample}

structure At (W : Realized L T) (code : ℤ ↪ ℕ) (i : Fin L.m) (s : Sample) : Prop where
  rank : s.1.1.1 = i.val
  level : s.1.1.2 = code (L.site i).level
  price : (s.1.2.1 : ℝ) = L.topPrice i
  main : s.1.2.2 = true ↔ L.Principal i
  left : Side (L.U i) s.2.1.1.1
  right : Side (L.V i) s.2.1.1.2
  rest : Side (L.rest i) s.2.1.2.1
  centre : Side (L.C i) s.2.1.2.2
  link : Names (W.plan.a i) s.2.2.1
  mate : Names (W.plan.b i) s.2.2.2.1
  alt : Names (W.plan.alt i) s.2.2.2.2

structure Book (W : Realized L T) (code : ℤ ↪ ℕ) (S : Finset (Fin L.m)) (r : Rule) : Prop where
  selected : ∀ i : Fin L.m, i.val ∈ r.1 ↔ i ∈ S
  listing : ∃ a : Fin L.m → Line, r.2 = (List.finRange L.m).map a ∧
    ∀ i, At W code i (a i).1 ∧ Records (L.pre i) (a i).2

theorem filtered {S : Finset (Fin m)} {p : Fin m → Bool}
    (hp : ∀ i, p i = true ↔ i ∉ S) :
    (List.finRange m).filter p = (List.finRange Sᶜ.card).map (Sᶜ.orderEmbOfFin rfl) := by
  apply List.Pairwise.eq_of_mem_iff ((List.pairwise_lt_finRange m).filter p)
  · exact (List.pairwise_lt_finRange _).map _ (fun _ _ h => (Sᶜ.orderEmbOfFin rfl).strictMono h)
  intro i
  simp only [List.mem_filter,List.mem_finRange,true_and,hp,List.mem_map]
  constructor
  · intro hi
    obtain ⟨j,hj⟩ : ∃ j, Sᶜ.orderEmbOfFin rfl j = i :=
      (Sᶜ.range_orderEmbOfFin rfl).ge (mem_compl.mpr hi)
    exact ⟨j,hj⟩
  rintro ⟨j,rfl⟩
  exact mem_compl.mp (Sᶜ.orderEmbOfFin_mem rfl j)

theorem Book.order (h : Book W code S r) :
    ∃ a : Fin Sᶜ.card → Line, remain r = (List.finRange Sᶜ.card).map a ∧
      ∀ j, At W code (Sᶜ.orderEmbOfFin rfl j) (a j).1 ∧
        Records (L.pre (Sᶜ.orderEmbOfFin rfl j)) (a j).2 := by
  obtain ⟨a,eq,ok⟩ := h.listing
  refine ⟨fun j => a (Sᶜ.orderEmbOfFin rfl j),?_,fun j => ok _⟩
  have hp : ∀ i, (skip r.1 ∘ a) i = true ↔ i ∉ S := by
    intro i
    simp [skip,(ok i).1.rank,h.selected]
  rw [remain,eq,List.filter_map,filtered hp,List.map_map]
  rfl

theorem numbered {α : Type} (a : Fin m → Line) (g : List Line → ℕ → α) :
    (List.range ((List.finRange m).map a).length).map (g ((List.finRange m).map a)) =
      (List.finRange m).map (fun j => g ((List.finRange m).map a) j.val) := by
  apply List.ext_getElem
  · simp
  intro j hj hk
  simp

theorem Book.bridge (B : Batch W) (h : Book W code B.sites r)
    (sz : v.1 = n+1) (cost : edgeVec (n+1) v.2.1 = c)
    (mass : edgeVec (n+1) v.2.2 = x) :
    (∃ a, (∀ j, Initial W code (B.keep j) (a j)) ∧
      items v r = (descending B.sitesᶜ.card B.sitesᶜ.card).map a) ∧
    (∃ t, tickets r = (List.finRange B.sitesᶜ.card).map t ∧ ∀ j, B.TicketAt j (t j)) := by
  obtain ⟨a,eq,ok⟩ := h.order
  constructor
  · refine ⟨fun j => item v (a j),fun j => ?_,?_⟩
    · obtain ⟨f,pre⟩ := ok j
      exact ⟨f.main,f.link,fun _ => ⟨f.left,f.mate⟩,fun _ =>
        ⟨f.rank,f.level,⟨sz,cost,mass,f.price,f.left,f.right,f.rest⟩,pre⟩⟩
    rw [items,eq,List.map_map]
    apply List.reverse_inj.mp
    rw [List.reverse_reverse,MarkerBuild.descending_reverse]
    rfl
  refine ⟨fun j => coupon (a j).1 j.val,?_,fun j => ⟨rfl,fun _ => ⟨(ok j).1.alt,(ok j).1.centre⟩⟩⟩
  rw [tickets,eq,numbered]
  apply List.map_congr_left
  intro j _
  simp [issue,List.getD_eq_getElem?_getD,j.isLt]

theorem Book.mark (B : Selection W) (h : Book W code B.sites r)
    {ctx : MarkerBuild.Context} {p : Fin B.sites.card → MarkerBuild.Event}
    {old : Fin L.m → MarkerBuild.Past}
    (input : MarkerBuild.Input B code ctx p old) :
    ∃ t, MarkerBuild.RowsAt B code (ctx,marker r) p old t := by
  obtain ⟨a,eq,ok⟩ := h.order
  let t : Fin B.sitesᶜ.card → MarkerBuild.Rest :=
    fun j => (coupon (a j).1 j.val,oldPair (a j).1)
  refine ⟨t,input,?_,fun j => rfl,fun j => (ok j).1.link,fun j => (ok j).1.mate,
    fun j => (ok j).1.alt,fun j => (ok j).1.left,fun j => (ok j).1.centre⟩
  change marker r = _
  rw [marker,eq,numbered]
  apply List.reverse_inj.mp
  rw [List.reverse_reverse,MarkerBuild.descending_reverse]
  apply List.map_congr_left
  intro j _
  simp [recover,issue,List.getD_eq_getElem?_getD,j.isLt,t]

end
end Reservations.Paper.Cable.OldRows
#print axioms Reservations.Paper.Cable.OldRows.Book.bridge

#print axioms Reservations.Paper.Cable.OldRows.Book.mark

