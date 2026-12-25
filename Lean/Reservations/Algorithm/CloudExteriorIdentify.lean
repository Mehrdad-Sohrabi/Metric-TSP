import CloudExteriorNumbers
import CloudExteriorCanonical
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! Partitioning active samples by a fixed-length tuple. The first
coordinate is the exterior count of the region, not of the child. -/
namespace Reservations.Exterior.Code
open Finset TSPGap Trees Exchange Paper.Flex Paper.SmallCut RecursiveTSP.Pricing
open Trees.RegionList
open scoped Classical
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

variable {n : ℕ}

theorem core_sum {test : Pair → Bool} {D : Finset (Label (n+1))} (render : Renders test D)
    (T : Sample n) (r : Pair → ℕ) :
    stat (fun e => if test e then r e else 0) T =
      ∑ e ∈ D ∩ core T, r (code e) := by
  have eq : D ∩ core T = (core T).filter (· ∈ D) := by ext; simp [and_comm]
  have same (e : Edge n) : code ((liftLabel n) e) = code e := by
    induction e using Sym2.ind with | _ i j => rfl
  rw [eq,sum_filter,core,sum_map,stat]
  simp only [← render _,same]

theorem core_count {test : Pair → Bool} {D : Finset (Label (n+1))} (render : Renders test D)
    (T : Sample n) :
    stat (fun e => (test e).toNat) T = (D ∩ core T).card := by
  have eq : (fun e => (test e).toNat) = (fun e => if test e then 1 else 0) := by
    funext e
    cases test e <;> rfl
  rw [eq,core_sum render T (fun _ => 1)]
  simp

theorem cut_renders (n : ℕ) (P : Cell) :
    Renders (outward P P) (cutEdges (members n P)) := by
  intro e
  rw [outward_renders,outer]
  induction e using Sym2.ind with
  | _ i j => simp [mem_betweenEdges_pair,mem_cutEdges_pair]

theorem induced_iff {P : Cell} (hp : Fin.last n ∉ members (n+1) P)
    (ne : (members (n+1) P).Nonempty) (T : Sample n) (a : RootLabel n) :
    InducesTreeOn (members (n+1) P) (firstAttachment T a) ↔
      stat (fun e => (inside P e).toNat) T = size (n+1) P - 1 := by
  have h : a.val ∉ internalEdges (members (n+1) P) := by
    obtain ⟨i,hi⟩ := root_end a
    rw [hi]
    exact fun e => hp (mem_internalEdges_pair.mp e).2.1
  have eq : internalEdges (members (n+1) P) ∩ firstAttachment T a =
      internalEdges (members (n+1) P) ∩ core T := by
    ext e
    by_cases he : e = a.val
    · subst e
      simp [h]
    simp [firstAttachment,core,he]
  rw [inducesTreeOn_iff_card (attached_tree T a),eq,core_count (inside_renders (n+1) P),size_eq]
  have := card_pos.mpr ne
  omega

def Event.condition (E : Event) (n : ℕ) (costs : List ℚ) (s ρ : ℚ) (a b : Pair)
    (P U : Cell) (z : State) :=
  let F := E.restrict n (inside P) (size (n+1) P - 1)
  let H := F.imposeCount n a b (outward P P) z.1
  let J := H.imposeCount n a b (outward P U) 1
  let K := J.restrict n (inside (rest P U)) z.2.1
  let M := K.restrict n (inward P U) z.2.2.1
  let R := M.prescribe (n*1000000) (premium n costs s ρ P U) z.2.2.2.1
  let S := R.prescribe (n*n) (coordinate P U true) z.2.2.2.2.1
  S.prescribe (n*n) (coordinate P U false) z.2.2.2.2.2

noncomputable def snapshot (costs : List ℚ) (s ρ : ℚ) (a b : RootLabel n)
    (P U : Cell) (T : Sample n) : State :=
  (Exchange.count (sampled T a b) (cutEdges (members (n+1) P)),
   stat (fun e => (inside (rest P U) e).toNat) T,
   stat (fun e => (inward P U e).toNat) T,
   stat (premium n costs s ρ P U) T,
   stat (coordinate P U true) T,stat (coordinate P U false) T)

variable {c x : Vec (n+1)} {D : Finset (Shore (n+1))} {L : RegionList c x D}
    {P U : Cell} (hn : 2 ≤ n) (costs : List ℚ) (s ρ : ℚ) (a b : RootLabel n)
    (hp : members (n+1) P ∈ D) (hu : members (n+1) U ∈ L.children (members (n+1) P))

include hn hp hu in
theorem condition_iff (E : Event) (z : State) (hz : z ∈ states n) (T : Sample n) :
    (E.condition n costs s ρ (code a.val) (code b.val) P U z).Holds T ↔
      E.Holds T ∧ members (n+1) U ∈ L.proposals T a b (members (n+1) P) ∧
      snapshot costs s ρ a b P U T = z := by
  have off : Fin.last n ∉ members (n+1) P := by
    obtain ⟨d,eq,_⟩ := L.checked _ hp _ hu
    rw [eq]
    exact last_not_mem _
  have ne : (members (n+1) P).Nonempty := by
    obtain ⟨d,eq,_⟩ := L.checked _ hp _ hu
    rw [eq]
    exact (d.left.mono d.sub).image _
  obtain ⟨k,m,h,t,i,j⟩ := z
  have le := (states_iff.mp hz).1
  simp only [Event.condition,Event.prescribe_iff _ _ _ _ T (coordinate_le T P U false),
    Event.prescribe_iff _ _ _ _ T (coordinate_le T P U true),
    Event.prescribe_iff _ _ _ _ T (premium_le T costs s ρ P U),Event.restrict_iff hn,
    Event.imposeCount_iff hn _ (outward_renders _ P U),
    Event.imposeCount_iff hn _ (cut_renders _ P),RegionList.proposals,mem_filter,hu,true_and,
    induced_iff off ne,snapshot,Prod.mk.injEq]
  constructor
  · rintro ⟨⟨⟨⟨⟨⟨⟨⟨he,hi⟩,hk⟩,ho⟩,hm⟩,hh⟩,ht⟩,hx⟩,hy⟩
    exact ⟨he,⟨hi,hk.trans_le le,ho⟩,hk,hm,hh,ht,hx,hy⟩
  rintro ⟨he,⟨hi,_,ho⟩,hk,hm,hh,ht,hx,hy⟩
  exact ⟨⟨⟨⟨⟨⟨⟨⟨he,hi⟩,hk⟩,ho⟩,hm⟩,hh⟩,ht⟩,hx⟩,hy⟩

include hn in
theorem snapshot_mem {T : Sample n}
    (h : members (n+1) U ∈ L.proposals T a b (members (n+1) P)) :
    snapshot costs s ρ a b P U T ∈ states n :=
  states_mem (mem_filter.mp h).2.2.1 (Event.count_lt hn _ T) (Event.count_lt hn _ T)
    (premium_le T costs s ρ P U) (coordinate_le T P U true) (coordinate_le T P U false)

end Reservations.Exterior.Code
#print axioms Reservations.Exterior.Code.condition_iff
