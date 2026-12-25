import CloudFlexWiringJob
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Construct the mandatory and residual adjacency lists from a removal log

Each row specifies the surviving indices, the two removed indices and
the contacts requested at this deletion, written from the removed side
to the surviving side. Requests may be repeated. A mate stage is
inserted exactly when all requests in the row designate the same link.
-/
namespace Reservations.Paper.Attach
open Flex Cable Finset TSPGap RecursiveTSP RecursiveTSP.Price Paths.Graphic
open Bands Bands.Region
set_option maxHeartbeats 1050000

abbrev Entry := Cell × Cell × Rows
abbrev Input := Tree × Rows × List Entry

def within (U : Cell) (p : Index) := U.contains p.1 && U.contains p.2

def single (L : Rows) := (L.filter fun p => p != L.headD (0,0)).isEmpty

def residual (F : Rows) (a : Entry) := F.filter (within a.1)

def extraStage (F : Rows) (a : Entry) :=
  residual F a ++ (F.filter (within a.2.1))

def levelsAt (F : Rows) (a : Entry) : Stages :=
  residual F a :: (if single a.2.2 then [extraStage F a] else [])

def both (a : Entry) := a.2.2 ++ a.2.2.map Prod.swap

def packet (p : Input) : Packet :=
  (p.1,p.2.1 ++ p.2.2.flatMap both,p.2.2.flatMap (levelsAt p.1.2))

def connect (p : Input) := run (packet p)

theorem single_iff (L : Rows) :
    single L = true ↔ ∀ p ∈ L, ∀ q ∈ L, p = q := by
  simp only [single,List.isEmpty_iff,List.filter_eq_nil_iff,bne_iff_ne,not_not]
  constructor
  · intro h p hp q hq
    exact (h p hp).trans (h q hq).symm
  intro h p hp
  cases L with
  | nil => exact (List.not_mem_nil hp).elim
  | cons u l => exact h p hp u (List.mem_cons_self ..)

noncomputable section
open scoped Classical
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : Region d}
    {q : Schedule R R.children} {I : Type} [Fintype I]
    {P : q.TimedContacts I} {B : q.BlockTrees} {σ : Equiv.Perm (Fin R.children.card)}
    {s : Step n} {a : Entry} {p : Input}

def indexOf (σ : Equiv.Perm (Fin R.children.card)) (P : q.TimedContacts I) (i : I) : Index :=
  ((σ.symm (P.source i)).val,(σ.symm (P.target i)).val)

structure Describes (σ : Equiv.Perm (Fin R.children.card)) (P : q.TimedContacts I)
    (s : Step n) (a : Entry) : Prop where
  remains : ∀ u : Fin R.children.card, u.val ∈ a.1 ↔ R.childAt (σ u) ∈ s.rest
  removed : ∀ u : Fin R.children.card, u.val ∈ a.2.1 ↔ R.childAt (σ u) ∈ s.ends
  wants : ∀ e, e ∈ a.2.2 ↔ ∃ i, P.whenAt i = s ∧ indexOf σ P i = e

structure Valid (σ : Equiv.Perm (Fin R.children.card)) (P : q.TimedContacts I)
    (B : q.BlockTrees) (p : Input) : Prop where
  size : p.1.1.length = R.children.card
  full : Records (encoded σ R.fullEdges) p.1.2
  base : Records (encoded σ (q.liftEdges B.all)) p.2.1
  listed : ∀ a ∈ p.2.2, ∃ s ∈ q.steps, Describes σ P s a
  complete : ∀ s ∈ q.steps, ∃ a ∈ p.2.2, Describes σ P s a

theorem Describes.single (h : Describes σ P s a) :
    single a.2.2 = true ↔ P.oneAt s := by
  rw [single_iff]
  constructor
  · intro H i j hi hj
    have eq := H _ ((h.wants _).mpr ⟨i,hi,rfl⟩) _ ((h.wants _).mpr ⟨j,hj,rfl⟩)
    have h₁ := σ.symm.injective (Fin.ext (Prod.mk.inj eq).1)
    have h₂ := σ.symm.injective (Fin.ext (Prod.mk.inj eq).2)
    apply P.link_injective
    rw [Schedule.TimedContacts.link,Schedule.TimedContacts.link,h₁,h₂]
  · intro H e he f hf
    obtain ⟨i,hi,rfl⟩ := (h.wants _).mp he
    obtain ⟨j,hj,rfl⟩ := (h.wants _).mp hf
    exact congrArg (indexOf σ P) (H i j hi hj)

theorem filter_edges {G : Rows} (h : Records (encoded σ R.fullEdges) G)
    {V : Finset (Finset (Fin n))} {L : Cell}
    (hl : ∀ u : Fin R.children.card, u.val ∈ L ↔ R.childAt (σ u) ∈ V) :
    Records (encoded σ (R.fullEdges.filter fun e => ∀ u ∈ e, R.childAt u ∈ V))
      (G.filter (within L)) := by
  intro u v
  rw [List.mem_filter,h u v,encoded_edge,encoded_edge,mem_filter,within,
    Bool.and_eq_true,List.contains_iff_mem,List.contains_iff_mem,hl,hl]
  refine and_congr_right fun _ => ?_
  refine ⟨fun H w hw => ?_,fun H => ⟨H _ (Sym2.mem_mk_left ..),H _ (Sym2.mem_mk_right ..)⟩⟩
  rcases Sym2.mem_iff.mp hw with rfl|rfl
  · exact H.1
  exact H.2

theorem Describes.after {G : Rows} (h : Describes σ P s a)
    (hg : Records (encoded σ R.fullEdges) G) :
    Records (encoded σ (R.afterEdges s)) (residual G a) := filter_edges hg h.remains

theorem Describes.mate {G : Rows} (h : Describes σ P s a)
    (hg : Records (encoded σ R.fullEdges) G) :
    Records (encoded σ (R.withMate s)) (extraStage G a) := by
  rw [withMate,encoded_union]
  exact (h.after hg).append (filter_edges hg h.removed)

theorem Valid.requested (h : Valid σ P B p) :
    Records (encoded σ (univ.image P.link)) (p.2.2.flatMap both) := by
  intro u v
  rw [List.mem_flatMap,encoded_edge,mem_image]
  constructor
  · rintro ⟨a,ha,he⟩
    obtain ⟨s,hs,hd⟩ := h.listed a ha
    rcases List.mem_append.mp he with he|he
    · obtain ⟨i,_,ei⟩ := (hd.wants _).mp he
      have h₁ := Fin.ext (Prod.mk.inj ei).1
      have h₂ := Fin.ext (Prod.mk.inj ei).2
      refine ⟨i,mem_univ _,?_⟩
      simp only [Schedule.TimedContacts.link,← h₁,← h₂,Equiv.apply_symm_apply]
    · obtain ⟨w,hw,eq⟩ := List.mem_map.mp he
      obtain ⟨i,_,rfl⟩ := (hd.wants _).mp hw
      have h₁ := Fin.ext (Prod.mk.inj eq).1
      have h₂ := Fin.ext (Prod.mk.inj eq).2
      refine ⟨i,mem_univ _,?_⟩
      rw [← h₁,← h₂,Equiv.apply_symm_apply,Equiv.apply_symm_apply]
      exact Sym2.eq_swap
  · rintro ⟨i,_,he⟩
    obtain ⟨a,ha,hd⟩ := h.complete _ (P.scheduled i)
    have hm := (hd.wants _).mpr ⟨i,rfl,rfl⟩
    refine ⟨a,ha,List.mem_append.mpr ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨h₁,h₂⟩|⟨h₁,h₂⟩
    · left
      simpa only [indexOf,h₁,h₂,Equiv.symm_apply_apply] using hm
    · right
      exact List.mem_map.mpr ⟨_,hm,by simp [indexOf,h₁,h₂]⟩

end
end Reservations.Paper.Attach
#print axioms Reservations.Paper.Attach.Valid.requested
