import Reservations.SpokeAdvancePrior

/-! Every remaining attachment class is hit by a retained tree edge.
Different classes need different labels, none of which is the mate.
Consequently the number of new purchases is no larger than the
number of retained labels at this stage. -/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Quotient
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes Incidence Incidence.Plan
set_option maxHeartbeats 2500000
set_option maxRecDepth 9100
open PriorityRefund Incidence.Plan.Interleaved
variable {n : ℕ} [NeZero n] {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i : Fin L.m}
  {h : ℝ} {j : ℤ} {e : Label n} {P : Fin n → Prop}
  (J : Finset ℤ) (A : ∀ j, Board L j) (hh : h ∈ Set.Ioc 0 0.07204)
  (hT : Bands.Greedy L.priorityKey T) (W : Realized L T)
  {C : Piece n}
local notation "ℛ" => retainedAt J A hh hT W
local notation "𝓕" => prior J A hh
local notation "𝒦" => classes J A hh

theorem hits_class (off : i ∉ used J A hh) (mem : C ∈ (𝒦 i).pieces) :
    ∃ e ∈ (ℛ i).erase (W.plan.a i), e ∈ links L i C := by
  by_contra empty
  have part : C ∈ parts L i (𝓕 i) := mem
  obtain ⟨f,hf⟩ := (𝒦 i).touches C mem
  obtain ⟨a,ha,b,hb,rfl⟩ := ends_part hf
  let P : Fin n → Prop := (edgeGraph (𝓕 i)).Reachable b
  have away {z : Fin n} (hz : z ∈ L.U i ∪ L.V i) : ¬ P z := by
    intro reach
    exact disjoint_left.mp (members_rest L i)
      (((prior_stable J A hh off).path reach).mpr hz) (part_sub part hb)
  have prev : Stable P (𝓕 i) := by
    intro u v he
    by_cases eq : u = v
    · rw [eq]
    have path := (edgeGraph_adj.mpr ⟨he,eq⟩).reachable
    exact ⟨fun p => p.trans path,fun p => p.trans path.symm⟩
  have now : Stable P (ℛ i) := by
    intro u v he
    have live := (mem_inter.mp (mem_sdiff.mp he).1).2
    rcases classify (𝓕 i) live with link|⟨D,hD,link⟩
    · rcases mem_betweenEdges_pair.mp link with p|p
      · exact iff_of_false (away (mem_union_left _ p.1)) (away (mem_union_right _ p.2))
      exact iff_of_false (away (mem_union_right _ p.2)) (away (mem_union_left _ p.1))
    have other : s(u,v) ≠ W.plan.a i := by
      have sub := part_sub hD
      have no := (mem_union.mp link).elim (not_mate (mem_insert_self ..) sub)
        (not_mate (mem_insert_of_mem (mem_singleton_self _)) sub)
      intro eq
      rw [eq] at no
      exact no (Slot.original W i).pair
    obtain ⟨x,hx,y,hy,eq⟩ := ends_part link
    have out : ¬P y := by
      intro reach
      have dest : y ∈ C := by
        rw [part_of_mem part hb]
        exact mem_inter.mpr ⟨part_sub hD hy,spanAt_mem.mpr reach⟩
      have id := (part_of_mem hD hy).trans (part_of_mem part dest).symm
      exact empty ⟨_,mem_erase.mpr ⟨other,he⟩,id ▸ link⟩
    rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact iff_of_false (away hx) out
    exact iff_of_false out (away hx)
  exact away ha ((retained_covers J A hh hT W off prev now a b
    (link_all (part_sub part) hf)).mpr .rfl)

theorem count_purchase {D : Slot L i} {Y : Labels n}
    (off : i ∉ used J A hh) (Q : Purchase W (𝒦 i) D Y) :
    (bought D Y).card ≤ (ℛ i).card := by
  choose! q hit belongs using fun C (hc : C ∈ (𝒦 i).pieces) =>
    hits_class J A hh hT W off hc
  have inj : Set.InjOn q (𝒦 i).pieces := by
    intro C hC E hE eq
    exact (𝒦 i).separate _ hC _ hE _ (belongs C hC) (eq.symm ▸ belongs E hE)
  have sub : (𝒦 i).pieces.card ≤ ((ℛ i).erase (W.plan.a i)).card :=
    card_le_card_of_injOn q (fun _ h => hit _ h) inj
  rw [Q.count_all]
  exact (Nat.add_le_add_right sub _).trans_eq (card_erase_add_one (mate_in J A hh hT W i))

structure Cart where
  take : ∀ i : Fin L.m, Slot L i
  more : Fin L.m → Labels n
  paid : ∀ i, Purchase W (𝒦 i) (take i) (more i)

theorem cart_exists : Nonempty (Cart J A hh W) := by
  choose D Y done using fun i => purchase_exists W (𝒦 i)
  exact ⟨⟨D,Y,done⟩⟩

end Reservations.Assembly.Discount.Cutoff.Quotient
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.count_purchase
#print axioms Reservations.Assembly.Discount.Cutoff.Quotient.cart_exists
