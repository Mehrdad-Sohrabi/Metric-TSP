import Reservations.SecondaryOnly

/-!
# The single-component case of the expensive-spoke estimate

When the corrected low count is below two and the mate is high,
any one secondary purchase excludes both low principal contacts.
There is at most one secondary component if the increase is at most
one. Either it touches both members, or the other member can use
only the principal component even at the top of the band.
-/
noncomputable section
namespace Reservations.Bands.Schedules
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price
set_option maxHeartbeats 1400000
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
    {P : Schedules d hx} {T : Labels n} {i : Fin P.m} {A B : Piece n}
    {e : Label n} {t : ℝ} {D : Finset (Piece n)}

def Ends (P : Schedules d hx) (i : Fin P.m) (A B : Piece n) :=
  (A = P.U i ∧ B = P.V i) ∨ (A = P.V i ∧ B = P.U i)

def topPrice (P : Schedules d hx) (i : Fin P.m) := d.s ((P.site i).level+1)

theorem Ends.mem (h : P.Ends i A B) :
    A ∈ (P.step i).ends ∧ B ∈ (P.step i).ends := by
  have u : P.U i ∈ (P.step i).ends := mem_insert_self _ _
  have v : P.V i ∈ (P.step i).ends := mem_insert_of_mem (mem_singleton_self _)
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨u,v⟩
  · exact ⟨v,u⟩

theorem Ends.cap (h : P.Ends i A B) (k : P.Block i D)
    (ha : ∃ R ∈ D, (P.site i).graph.Adj A R)
    (hb : ∃ R ∈ D, (P.site i).graph.Adj B R) :
    (∑ f ∈ betweenEdges A (D.biUnion id), x f) ≤ P.cap i A ∧
    (∑ f ∈ betweenEdges B (D.biUnion id), x f) ≤ P.cap i B := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact k.cap ha hb
  · exact (k.cap hb ha).symm

theorem Ends.main (h : P.Ends i A B) :
    (∑ f ∈ betweenEdges A (P.C i), x f) ≤ P.cap i A ∧
    (∑ f ∈ betweenEdges B (P.C i), x f) ≤ P.cap i B := by
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact P.cap_principal i
  · exact (P.cap_principal i).symm

theorem all_bills (P : Schedules d hx) (t : ℝ) (i : Fin P.m) (A) :
    P.bills t i A ⊆ P.bills (P.topPrice i) i A := by
  intro e he
  obtain ⟨hm,h'⟩ := mem_inter.mp he
  obtain ⟨hb,hs⟩ := mem_filter.mp hm
  have lt := (d.band_eq.mp (P.stage_spec hs).1.1).2
  exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hb).1,lt⟩,hs⟩,h'⟩

theorem excluded_bound (_ha : A ∈ (P.step i).ends)
    {E : Labels n} (sub : E ⊆ P.bills (P.topPrice i) i A)
    (high : ∀ e ∈ E, t ≤ c e) :
    P.sent t i A + (∑ e ∈ E, x e) ≤ P.sent (P.topPrice i) i A := by
  have ds : Disjoint (P.bills t i A) E :=
    disjoint_left.mpr fun e he h => (P.bill_cost he).not_ge (high e h)
  unfold sent
  rw [← sum_union ds]
  exact mass_sub hx (union_subset (P.all_bills t i A) sub)

namespace Realized
variable (Q : Realized P T)

theorem secondary_only (hT : Greedy P.priorityKey T) (hm : t ≤ c (Q.plan.a i))
    (hl : Q.corrected t i < 2) (he : 0 < (P.extras T t i).card)
    (ha : A ∈ (P.step i).ends) (hf : e ∈ P.bills t i A) : e ∉ betweenEdges A (P.C i) := by
  have cnt := Q.counted hT t i
  rw [ite_eq_right hm.not_gt,zero_add] at cnt
  have e1 : 1 ≤ (P.bought T t i).card := by omega
  have r1 : 1 ≤ ((P.bought T t i).card:ℝ) := by exact_mod_cast e1
  have big : t ≤ c (Q.plan.b i) := by
    by_contra! h
    rw [ite_eq_left h] at cnt
    have hh : 2 ≤ ((P.bought T t i).card:ℝ) :=
      by exact_mod_cast (show 2 ≤ (P.bought T t i).card by omega)
    unfold corrected at hl
    split at hl <;> linarith only [hl,hh]
  have small : t ≤ c (Q.plan.alt i) := by
    by_contra! h
    rw [corrected,ite_eq_left (And.intro h (le_min hm big))] at hl
    linarith only [hl,r1]
  intro h
  rw [Region.Step.ends,mem_insert,mem_singleton] at ha
  rcases ha with rfl|rfl
  · exact ((Q.repair i).2.2 _ h).not_gt ((P.bill_cost hf).trans_le small)
  · exact ((Q.second i).2.2 _ h).not_gt ((P.bill_cost hf).trans_le big)

theorem scarce_component (hT : Greedy P.priorityKey T) (pair : P.Ends i A B)
    (hm : t ≤ c (Q.plan.a i)) (hl : Q.corrected t i < 2)
    (hq : (P.step i).increase (P.site i) ≤ 1) :
    P.sent t i A ≤ P.cap i A ∨ P.sent (P.topPrice i) i B ≤ P.cap i B := by
  obtain ⟨ha,hb⟩ := pair.mem
  by_cases p : P.bills t i A ⊆ betweenEdges A (P.C i)
  · exact .inl ((mass_sub hx p).trans pair.main.1)
  obtain ⟨e,he,he'⟩ := not_subset.mp p
  obtain ⟨D,k,hD⟩ := P.locate ha he
  have kd : D ≠ (P.step i).C := by rintro rfl; exact he' hD
  have da := k.touch (P.bill_stage he) ha hD
  have sec : 0 < (P.extras T t i).card := Nat.pos_of_ne_zero (fun h =>
    p (primary_only hT h ha))
  have primary_or_D {X} (hX : X ∈ (P.step i).ends) {y f} (hf : f ∈ P.bills y i X) :
      f ∈ betweenEdges X (P.C i) ∨
      (f ∈ betweenEdges X (D.biUnion id) ∧ ∃ R ∈ D, (P.site i).graph.Adj X R) := by
    obtain ⟨F,l,g⟩ := P.locate hX hf
    by_cases eq : F = (P.step i).C
    · subst F; exact .inl g
    have h := l.touch (P.bill_stage hf) hX g
    have ee := k.single_secondary l hq kd eq ha hX da h
    subst F
    exact .inr ⟨g,h⟩
  by_cases db : ∃ R ∈ D, (P.site i).graph.Adj B R
  · have sub : P.bills t i A ⊆ betweenEdges A (D.biUnion id) := fun f hf =>
      ((primary_or_D ha hf).resolve_left (Q.secondary_only hT hm hl sec ha hf)).1
    exact .inl ((mass_sub hx sub).trans (pair.cap k da db).1)
  · have sub : P.bills (P.topPrice i) i B ⊆ betweenEdges B (P.C i) :=
      fun f hf => (primary_or_D hb hf).resolve_right fun h => db h.2
    exact .inr ((mass_sub hx sub).trans pair.main.2)

end Realized
end Reservations.Bands.Schedules
