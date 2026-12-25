import Reservations.AdmissibleInners

/-!
# A polynomial enumeration bound for wall sides

In a laminar family, every nonempty set can be specified by two members and
one nonmember.  Fix the first member arbitrarily.  The proper subsets
containing it form a chain, so a second member outside the largest such
subset rules out all smaller candidates.  One point in the smallest strict
superset rules out all larger candidates.  An absent strict superset uses the
root as the excluded vertex.  This works up to wall cut four.
-/
namespace Reservations.Paper.SmallCut
open Finset TSPGap Admissible
set_option maxHeartbeats 800000
variable {n : ℕ} {x : Sym2 (Fin n) → ℝ} {D I : Finset (Fin n)} {r : Fin n}

/-- The first two vertices must be inside and the third outside. -/
abbrev Pins (n : ℕ) := Fin n × Fin n × Fin n

def allows (p : Pins n) (J : Finset (Fin n)) : Prop :=
  p.1 ∈ J ∧ p.2.1 ∈ J ∧ p.2.2 ∉ J

theorem side_pins (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 4)
    (hI : Side x D r I) :
    ∃ p : Pins n, allows p I ∧ p.2.2 ∉ D ∧
      ∀ J, Side x D r J → allows p J → J = I := by
  classical
  obtain ⟨a,ha⟩ := hI.ne
  have below : ∃ b ∈ I, ∀ J, Side x D r J → J ⊂ I → a ∈ J → b ∉ J := by
    let U := univ.filter (fun K : Finset (Fin n) => Side x D r K ∧ K ⊂ I ∧ a ∈ K)
    by_cases hu : U.Nonempty
    · obtain ⟨K,hK,top⟩ := U.exists_max_image Finset.card hu
      obtain ⟨hs,hki,hak⟩ := (mem_filter.mp hK).2
      obtain ⟨b,hb,hbk⟩ := Finset.not_subset.mp hki.2
      refine ⟨b,hb,?_⟩
      intro J hj hji haj hbj
      have huj : J ∈ U := mem_filter.mpr ⟨mem_univ _,hj,hji,haj⟩
      rcases laminar hx hr hD hs hj with sub|sub|dis
      · exact (not_lt.mpr (top J huj)) (card_lt_card ⟨sub,fun h => hbk (h hbj)⟩)
      · exact hbk (sub hbj)
      · exact disjoint_left.mp dis hak haj
    · exact ⟨a,ha,fun J hj hji haj _ =>
        hu ⟨J,mem_filter.mpr ⟨mem_univ _,hj,hji,haj⟩⟩⟩
  obtain ⟨b,hb,low⟩ := below
  have above : ∃ c, c ∉ I ∧ c ∉ D ∧ ∀ J, Side x D r J → I ⊂ J → c ∈ J := by
    let U := univ.filter (fun K : Finset (Fin n) => Side x D r K ∧ I ⊂ K)
    by_cases hu : U.Nonempty
    · obtain ⟨K,hK,bot⟩ := U.exists_min_image Finset.card hu
      obtain ⟨hs,hik⟩ := (mem_filter.mp hK).2
      obtain ⟨c,hc,hci⟩ := Finset.not_subset.mp hik.2
      refine ⟨c,hci,disjoint_left.mp hs.off hc,?_⟩
      intro J hj hij
      have huj : J ∈ U := mem_filter.mpr ⟨mem_univ _,hj,hij⟩
      rcases laminar hx hr hD hs hj with sub|sub|dis
      · exact sub hc
      · by_contra out
        exact (not_lt.mpr (bot J huj)) (card_lt_card ⟨sub,fun h => out (h hc)⟩)
      · exact (disjoint_left.mp dis (hik.1 ha) (hij.1 ha)).elim
    · exact ⟨r,hI.root,hr,fun J hj hij =>
        (hu ⟨J,mem_filter.mpr ⟨mem_univ _,hj,hij⟩⟩).elim⟩
  obtain ⟨c,hc,hcd,high⟩ := above
  refine ⟨(a,b,c),⟨ha,hb,hc⟩,hcd,?_⟩
  rintro J hj ⟨haj,hbj,hcj⟩
  rcases laminar hx hr hD hI hj with sub|sub|dis
  · by_contra ne
    exact hcj (high J hj ⟨sub,fun h => ne (Subset.antisymm h sub)⟩)
  · by_contra ne
    exact low J hj ⟨sub,fun h => ne (Subset.antisymm sub h)⟩ haj hbj
  · exact (disjoint_left.mp dis ha haj).elim

/-- Feasible cut in the complement of the wall with the requested terminals. -/
def feasible (D : Finset (Fin n)) (r : Fin n) (p : Pins n) (J : Finset (Fin n)) : Prop :=
  Disjoint J D ∧ r ∉ J ∧ allows p J

def crossing (x : Sym2 (Fin n) → ℝ) (D J : Finset (Fin n)) :=
  pairSum x J (D ∪ J)ᶜ

theorem unique_small (hx : x ∈ subtourLP n) (hr : r ∉ D) (hD : cutSum x D ≤ 4)
    (hI : Side x D r I) :
    ∃ p : Pins n, feasible D r p I ∧
      ∀ J, feasible D r p J → J ≠ I → 1 ≤ crossing x D J := by
  obtain ⟨p,hp,_,unique⟩ := side_pins hx hr hD hI
  refine ⟨p,⟨hI.off,hI.root,hp⟩,?_⟩
  rintro J ⟨off,root,allow⟩ ne
  by_contra! small
  exact ne (unique J ⟨⟨p.1,allow.1⟩,off,root,small⟩ allow)

end Reservations.Paper.SmallCut
#print axioms Reservations.Paper.SmallCut.side_pins
#print axioms Reservations.Paper.SmallCut.unique_small

