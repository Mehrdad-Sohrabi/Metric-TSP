import CloudJointAnchor
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! # Identifying the winning contact and every allowed label -/
noncomputable section
namespace Reservations.Paper.Cable.Pins
open MetricTSP TSPGap Finset RecursiveTSP RecursiveTSP.Price
open Bands.Schedules Grid Assembly.Discount.Cutoff
open Assembly.Discount.Cutoff.Quotient.Listing
open Flex Market
set_option maxHeartbeats 950000
set_option maxRecDepth 8700

variable {n : ℕ} {c x : Vec (n+1)} {d : Bands c x} {hx : x ∈ subtourLP (n+1)}
  {L : d.Schedules hx} {i : Fin L.m} {w : Contact}
  {U : Piece (n+1)} (raw : Raw L i U w) (endAt : U ∈ (L.step i).ends)

include raw endAt in
theorem winner_spec (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) :
    Counts L i U w.1.1.2.1 X.A (heavy w) := by
  let score := (L.site i).link U
  let hits := L.finalContactsAt i U
  have live : hits.Nonempty := ⟨X.A,X.final⟩
  have hbest : winner score bits bits_injective hits ∅ = X.A := by
    obtain ⟨hm,he⟩ := winning score bits bits_injective live ∅
    exact (anchor_exists far full endAt).unique ⟨hm,X.heavy.trans (he _ X.final)⟩
      ⟨X.final,X.heavy⟩
  have cmp (K : Piece (n+1)) p A q (h : Counts L i U w.1.1.2.1 K p)
      (g : Counts L i U w.1.1.2.1 A q) :
      beats (p,q) = true ↔ toLex (score K,bits K) < toLex (score A,bits A) := by
    have e : score K = (p.2.1 : ℝ) := h.weight.symm
    have e' : score A = (q.2.1 : ℝ) := g.weight.symm
    simp only [beats,higher,h.key,g.key,Bool.or_eq_true,Bool.and_eq_true,
      Bool.not_eq_true',←Bool.not_eq_true,decide_eq_true_eq,not_le,
      Prod.Lex.lt_iff,ofLex_toLex,e,e',Rat.cast_lt,Rat.cast_inj]
  rw [← hbest]
  exact best_spec (scored raw endAt) live bits_injective cmp ∅ ([],0,[])

include raw endAt in
theorem marked_spec : Marks (L.finalLabels i U) (marked w) := by
  intro u v
  have table := scored raw endAt
  have yes (a b : Fin (n+1)) (mem : (a.val,b.val) ∈ marked w) : s(a,b) ∈ L.finalLabels i U := by
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp mem
    obtain ⟨K,hK,hq⟩ := table.valid _ hr
    obtain ⟨z,hz,eq⟩ := List.mem_map.mp h
    obtain ⟨e,he,_,u',v',rfl,p⟩ := hq.labels.valid _ hz
    have e' : (u'.val,v'.val) = (a.val,b.val) := p.symm.trans eq
    have equal := Prod.mk.inj e'
    rw [←Fin.ext equal.1,←Fin.ext equal.2]
    exact mem_biUnion.mpr ⟨K,hK,he⟩
  constructor
  · rintro (h|h)
    · exact yes u v h
    rw [Sym2.eq_swap]
    exact yes v u h
  intro h
  obtain ⟨K,hK,he⟩ := mem_biUnion.mp h
  obtain ⟨r,hr,ok⟩ := table.complete _ hK
  obtain ⟨z,hz,_,a,b,eq,p⟩ := ok.labels.complete _ he
  have hit : (a.val,b.val) ∈ marked w :=
    List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨z,hz,p⟩⟩
  rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact Or.inl hit
  exact Or.inr hit

theorem minimum {m : ℕ} {K : Piece m} (live : K.Nonempty) :
    (unmask (bits K)).getD 0 0 = (K.min' live).val := by
  let i := K.min' live
  have hi : i ∈ K := min'_mem _ _
  have hit := (unmask_spec K i).mpr hi
  have sorted : (unmask (bits K)).Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have bound (j : ℕ) (hj : j ∈ unmask (bits K)) : i.val ≤ j := by
    have lt : j < m := by
      simpa [bits] using List.mem_range.mp (List.mem_filter.mp hj).1
    exact K.min'_le _ ((unmask_spec K ⟨j,lt⟩).mp hj)
  change (unmask (bits K)).getD 0 0 = i.val
  generalize unmask (bits K) = l at sorted bound hit ⊢
  cases l with
  | nil => contradiction
  | cons a l =>
    have le := bound a (List.mem_cons_self ..)
    change a = _
    rcases List.mem_cons.mp hit with e|e
    · exact e.symm
    exact (((List.pairwise_cons.mp sorted).1 _ e).le).antisymm le

include raw endAt in
theorem firstCity_spec (far : farClass L i) (full : (L.localPlan (L.site i)).Full)
    (X : L.Anchor i U (anchorMass L i)) (live : X.A.Nonempty) :
    firstCity w = (X.A.min' live).val := by
  rw [firstCity,cities,(winner_spec raw endAt far full X).key,minimum live]

end Reservations.Paper.Cable.Pins
#print axioms Reservations.Paper.Cable.Pins.winner_spec
#print axioms Reservations.Paper.Cable.Pins.marked_spec
#print axioms Reservations.Paper.Cable.Pins.firstCity_spec
