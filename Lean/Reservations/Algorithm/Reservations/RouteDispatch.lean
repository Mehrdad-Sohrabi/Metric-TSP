import Reservations.RouteHierarchy

/-! # Feasible local choices with a trace of their exterior edges -/
noncomputable section
namespace Reservations.Bands
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price Residual Route Region.Schedule
open RecursiveTSP.Pricing
set_option maxHeartbeats 2200000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R S : Region d}
  {U V W A : Piece n} {e : Label n} {w : Vec n} {G : Edges n}

structure Dispatch (n : ℕ) where
  prior : Edges n
  opening : Kit n
  forest : Kit n

def Dispatch.packet (f : Dispatch n) := f.opening + f.forest

def Dispatch.actual (f : Dispatch n) := f.prior + f.opening.1

def Dispatch.trace (S : Finset d.Region) (f : d.Region → Dispatch n) (R : d.Region) :=
  ∀ e ∈ (f R).prior, ∃ T ∈ S, R.level ≤ T.level ∧ R ≠ T ∧ e ∈ (f T).packet.1

def packets (S : Finset d.Region) (f : d.Region → Dispatch n) := ∑ R ∈ S, (f R).packet

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  {w w' : d.Region → Vec n} {P : d.Region → ℝ} {Y : Finset d.Region} {f : d.Region → Dispatch n}

namespace Schedules

structure Feasible (L : d.Schedules hx) (w w' : d.Region → Vec n) (P : d.Region → ℝ)
    (R : d.Region) (g : Dispatch n) : Prop where
  routed : (L.localPlan R).Routed g.prior g.opening g.forest
  paid : Charge (w' R) c x g.opening + Charge (w R) c x g.forest ≤
    P R + toll*R.price*(L.localPlan R).unpaid g.actual

structure Collection (L : d.Schedules hx) (w w' : d.Region → Vec n) (P : d.Region → ℝ)
    (Y : Finset d.Region) (f : d.Region → Dispatch n) : Prop where
  each : ∀ R ∈ Y, L.Feasible w w' P R (f R)
  trace : ∀ R ∈ Y, Dispatch.trace Y f R
  odd : OddAfter 0 (packets Y f)

variable {L} {g : Dispatch n}

theorem Feasible.quiet (h : L.Feasible w w' P R g)
    (hn : R ≠ S) (hl : S.level ≤ R.level)
    {e} (he : ∀ i ∈ e, i ∈ S.P) {r} (hr : r ∈ g.packet.2) : e ∉ cutEdges r.shore :=
  (smaller_flat (h.routed.witness hr) hn hl).no_cross he

theorem Collection.silent (h : L.Collection w w' P Y f)
    (hn : R ∉ Y) (hl : ∀ T ∈ Y, R.level ≤ T.level) (k : L.Feasible w w' P R g) :
    Silent g.packet.1 (packets Y f) := by
  intro r hr e he
  rw [packets,Prod.snd_sum,Multiset.mem_sum] at hr
  obtain ⟨S,hs,hr⟩ := hr
  exact (h.each S hs).quiet (S := R) (fun eq => hn (eq ▸ hs)) (hl _ hs) (k.routed.contained he) hr

theorem Collection.clean (h : L.Collection w w' P Y f) : Clean (packets Y f) :=
  clean_sum (fun S hs => (h.each S hs).routed.clean)

theorem Collection.prepend (h : L.Collection w w' P Y f)
    (hn : R ∉ Y) (hl : ∀ T ∈ Y, R.level ≤ T.level)
    (k : L.Feasible w w' P R g) (eq : g.prior = (packets Y f).1) :
    L.Collection w w' P (insert R Y) (Function.update f R g) := by
  let F := Function.update f R g
  have atR : F R = g := Function.update_self _ _ _
  have atY (T) (hT : T ∈ Y) : F T = f T :=
    Function.update_of_ne (show T ≠ R from fun e => hn (e ▸ hT)) _ _
  have heq : packets (insert R Y) F = packets Y f + g.packet := by
    rw [packets,sum_insert hn,atR,add_comm,packets]
    exact congrArg (· + g.packet) (sum_congr rfl (fun T hT => by rw [atY _ hT]))
  change L.Collection w w' P (insert R Y) F
  constructor
  · intro S hs
    rcases mem_insert.mp hs with rfl|h'
    · rwa [atR]
    rw [atY _ h']
    exact h.each _ h'
  · intro S hs e he
    rcases mem_insert.mp hs with e'|hs
    · subst S
      rw [atR,eq,packets,Prod.fst_sum,Multiset.mem_sum] at he
      obtain ⟨T,ht,he⟩ := he
      exact ⟨T,mem_insert_of_mem ht,hl _ ht,fun e => hn (e.symm ▸ ht),by rwa [atY _ ht]⟩
    rw [atY _ hs] at he
    obtain ⟨T,ht,h1,h2,h3⟩ := h.trace _ hs _ he
    exact ⟨T,mem_insert_of_mem ht,h1,h2,by rwa [atY _ ht]⟩
  rw [heq]
  refine h.odd.seq ?_ (h.silent hn hl k)
  rw [zero_add,← eq]
  exact k.routed.odd

end Schedules

end Reservations.Bands
