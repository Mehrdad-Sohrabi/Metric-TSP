import Reservations.CloudKruskalPairSum
import Reservations.PathCycleSet

/-! # Weighting the two associated links at each terminal -/
noncomputable section
namespace Reservations.Bands.Region.Schedule
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Residual SimpleGraph Paths.Graphic Exposure
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {R : d.Region}
  {q : Schedule R R.children} {J A B : Finset (Piece n)} {U V W : Piece n}
  {H T F : Labels q.final.card} {e p : Label q.final.card}
open Paths.Search
variable {r z : Label q.final.card}
open Paths.Polygon.Problem (ρ rho_nn)
variable {Q : Book q.F q.U}

def cycleRate (q : Schedule R R.children) (Q : Book q.F q.U) (J)
    (e : Label q.final.card) :=
  if e ∈ (q.circuit J).pool then Q.average x e else ρ

theorem average_heavy (Q : Book q.F q.U) (hx : x ∈ subtourLP n) (hq : q.Full)
    (he : e ∈ q.heavyPool J) : 0 ≤ Q.average x e ∧ Q.average x e ≤ ρ := by
  have hs := (mem_inter.mp he).1
  exact Q.average_range hx (mem_filter.mp hs).1
    (q.prescribed_bound hx hq _ (mem_union_left _ hs))

theorem cycleRate_range (Q : Book q.F q.U) (hx : x ∈ subtourLP n) (hq : q.Full)
    (he : e ∈ q.heavyPool J) : 0 ≤ q.cycleRate Q J e ∧ q.cycleRate Q J e ≤ ρ := by
  unfold cycleRate
  split
  · exact average_heavy Q hx hq he
  exact ⟨rho_nn,le_rfl⟩

structure RimPairs (q : Schedule R R.children) (Q : Book q.F q.U)
    (J : Finset (Piece n)) (H : Labels q.final.card) where
  site : Label q.final.card → Piece n
  one : Label q.final.card → Label q.final.card
  two : Label q.final.card → Label q.final.card
  terminal : ∀ p ∈ q.poolOmitted H J, site p ∈ q.terminals J
  first : ∀ p ∈ q.poolOmitted H J, one p ∈ q.linksAt H (site p)
  second : ∀ p ∈ q.poolOmitted H J, two p ∈ q.linksAt H (site p)
  first_le : ∀ p ∈ q.poolOmitted H J, q.cycleRate Q J (one p) ≤ Q.average x p
  second_le : ∀ p ∈ q.poolOmitted H J, q.cycleRate Q J (two p) ≤ Q.average x p
  inj : Set.InjOn one (↑(q.poolOmitted H J) : Set _)
  apart : ∀ p ∈ q.poolOmitted H J, ∀ r ∈ q.poolOmitted H J, one p ≠ two r

theorem rimPairs_of_exchange (hx : x ∈ subtourLP n) (hq : q.Full)
    (hj : q.relevant J) (hord : SearchTree (q.heavyPool J) (q.endPrice Q J) H)
    (exchange : ∀ e ∈ H, ∀ p ∈ q.poolOmitted H J, ¬Paths.Search.joined (H.erase e) p →
      Forest (insert p (H.erase e)) (q.heavyPool J) ∧ e ∈ (q.circuit J).pool) :
    Nonempty (q.RimPairs Q J H) := by
  have h := q.first_search Q hx hq hord
  let : Nonempty (Fin q.final.card) := ⟨⟨0,card_pos.mpr q.final_nonempty⟩⟩
  let : Nonempty (Label q.final.card) := ⟨s(Classical.arbitrary _,Classical.arbitrary _)⟩
  choose! v vt pair using fun p hp => paired_terminal hj h (p:=p) hp
  choose! a ha pair' using pair
  choose! b hb props using pair'
  have weight {e p : Label q.final.card} (hp : p ∈ q.poolOmitted H J)
      (he : e ∈ q.linksAt H (v p)) (sep : ¬Paths.Search.joined (H.erase e) p) :
      q.cycleRate Q J e ≤ Q.average x p := by
    have hv := (mem_sdiff.mp (vt p hp)).2
    have hn : e ∉ q.insideLinks J := by
      intro hi
      obtain ⟨W,eq⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp he).2
      induction e using Sym2.ind with
      | _ i j =>
        change s(q.U i,q.U j) = s(v p,W) at eq
        rcases Sym2.eq_iff.mp eq with eq|eq
        · exact hv (eq.1 ▸ (mem_filter.mp hi).2 i (Sym2.mem_mk_left _ _))
        exact hv (eq.2 ▸ (mem_filter.mp hi).2 j (Sym2.mem_mk_right _ _))
    rw [cycleRate,ite_eq_left (exchange _ (mem_filter.mp he).1 _ hp sep).2]
    exact omitted_priority hord hx hq hn (mem_sdiff.mp hp).1 sep
  have unique {p r : Label q.final.card} (hp : p ∈ q.poolOmitted H J)
      (hr : r ∈ q.poolOmitted H J) (sep : ¬Paths.Search.joined (H.erase (a p)) r) :
      p = r := by
    by_contra ne
    have hap := (mem_filter.mp (ha p hp)).1
    have hex := (exchange _ hap _ hr sep).1
    obtain ⟨A,hs,hpA,haA⟩ := (props p hp).2.1
    have out : p ∉ insert r (H.erase (a p)) :=
      fun z => (mem_sdiff.mp hp).2 (mem_erase.mp ((mem_insert.mp z).resolve_left ne)).2
    have out' : a p ∉ insert r (H.erase (a p)) := by
      intro z
      rcases mem_insert.mp z with eq|hit
      · exact (mem_sdiff.mp hr).2 (eq ▸ hap)
      exact (mem_erase.mp hit).1 rfl
    have eq := q.string_omitted_le_one hj.1 hex hs
      (mem_sdiff.mpr ⟨(mem_sdiff.mp hpA).1,out⟩) (mem_sdiff.mpr ⟨(mem_sdiff.mp haA).1,out'⟩)
    exact (mem_sdiff.mp hp).2 (eq.symm ▸ hap)
  refine ⟨v,a,b,vt,ha,hb,fun p hp => weight hp (ha p hp) (props p hp).2.2.1,
    fun p hp => weight hp (hb p hp) (props p hp).2.2.2,?_,?_⟩
  · intro p hp r hr eq
    exact unique hp hr (by rw [eq];exact (props r hr).2.2.1)
  intro p hp r hr eq
  have same := unique hp hr (by rw [eq];exact (props r hr).2.2.2)
  exact (props r hr).1 (same ▸ eq)


namespace RimPairs
variable (b : q.RimPairs Q J H)

def omittedAt (V : Piece n) := (q.poolOmitted H J).filter fun p => b.site p = V

theorem price_at (hx : x ∈ subtourLP n) (hq : q.Full) (hn : (b.omittedAt V).Nonempty)
    {S : Labels q.final.card} (sub : S ⊆ q.linksAt H V) (hh : H ⊆ q.heavyPool J) :
    (∑ e ∈ S, q.cycleRate Q J e) + 2*ρ*(((b.omittedAt V).card:ℝ)+1) ≤
      2*ρ*(q.valence H V:ℝ) + 2*(∑ p ∈ b.omittedAt V, Q.average x p) := by
  have range := fun e (he : e ∈ q.linksAt H V) =>
    cycleRate_range Q hx hq (hh (mem_filter.mp he).1)
  refine le_trans (add_le_add
    (sum_le_sum_of_subset_of_nonneg sub (fun e he _ => (range e he).1)) le_rfl) ?_
  refine pair_sum b.one b.two _ _ rho_nn (fun e he => (range e he).2) hn ?_ ?_
    (fun p hp r hr => b.inj (mem_filter.mp hp).1 (mem_filter.mp hr).1)
    (fun p hp r hr => b.apart _ (mem_filter.mp hp).1 _ (mem_filter.mp hr).1)
    (fun p hp => b.first_le _ (mem_filter.mp hp).1)
    (fun p hp => b.second_le _ (mem_filter.mp hp).1)
    (fun p hp => (average_heavy Q hx hq (mem_sdiff.mp (mem_filter.mp hp).1).1).1)
  · intro p hp
    obtain ⟨hmem,rfl⟩ := mem_filter.mp hp
    exact b.first _ hmem
  intro p hp
  obtain ⟨hmem,rfl⟩ := mem_filter.mp hp
  exact b.second _ hmem

theorem omitted_total {M : Type*} [AddCommMonoid M] (f : Label q.final.card → M) :
    (∑ V ∈ J, ∑ p ∈ b.omittedAt V, f p) = ∑ p ∈ q.poolOmitted H J, f p :=
  sum_fiberwise_of_maps_to (g:=b.site)
    (fun p hp => (mem_sdiff.mp (b.terminal p hp)).1) f

end RimPairs

end Reservations.Bands.Region.Schedule
#print axioms Reservations.Bands.Region.Schedule.rimPairs_of_exchange
