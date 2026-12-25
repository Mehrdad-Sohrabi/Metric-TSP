import Reservations.Seven

/-!
# The two additional positions for unique crossings

The owner of a child's sole original exit, if any, is a strict ancestor
and is unique. Coloring from ancestors to descendants therefore suffices.
No changes are made in these two positions except reserving a unique
original crossing.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1000000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D S R : Finset (Shore n)} {U : Shore n → Shore n}

theorem two_colors (h : Hierarchy D id U)
    (one : ∀ P ∈ D, count G (outer P (U P)) = 1) :
    ∃ color : Shore n → Bool, ∀ P ∈ D, ∀ Q ∈ D,
      Touch G Q (U Q) (outer P (U P)) → color P ≠ color Q := by
  have smaller (P) (hp : P ∈ D) (Q) (hq : Q ∈ D)
      (touch : Touch G Q (U Q) (outer P (U P))) : P.card < Q.card := by
    obtain ⟨f,_,hin,hout⟩ := touch
    apply card_lt_card
    exact by_contra fun hn => nonancestor h hp hq hn (mem_inter.mp hin).2 hout
  induction D using Finset.strongInductionOn with
  | _ D ih =>
    rcases D.eq_empty_or_nonempty with rfl|hne
    · exact ⟨fun _ => false,by simp⟩
    obtain ⟨P,hp,hm⟩ := exists_min_image D Finset.card hne
    obtain ⟨a,ha⟩ := ih (D.erase P) (erase_ssubset hp)
      (hierarchy_restrict h (erase_subset P D)) (fun Q hq => one Q (mem_of_mem_erase hq))
      (fun Q hq A aa => smaller Q (mem_of_mem_erase hq) A (mem_of_mem_erase aa))
    have choose : ∃ b : Bool, ∀ Q ∈ D, Touch G Q (U Q) (outer P (U P)) → b ≠ a Q := by
      by_cases ex : ∃ Q ∈ D, Touch G Q (U Q) (outer P (U P))
      · obtain ⟨Q,hq,ht⟩ := ex
        refine ⟨!(a Q),fun A aa hh => ?_⟩
        by_cases eq : Q = A
        · subst A; simp
        · exact (unique_touch h hq aa eq (one P hp) ht hh).elim
      · exact ⟨false,fun Q hq ht => (ex ⟨Q,hq,ht⟩).elim⟩
    obtain ⟨b,hb⟩ := choose
    refine ⟨fun Q => if Q = P then b else a Q,fun Q hq A aa ht => ?_⟩
    have ane : A ≠ P := fun he => by
      subst A
      exact (not_lt_of_ge (hm Q hq)) (smaller Q hq P hp ht)
    by_cases eq : Q = P
    · subst Q; simpa [ane] using hb A aa ht
    · simpa [eq,ane] using ha Q (mem_erase.mpr ⟨eq,hq⟩) A (mem_erase.mpr ⟨ane,aa⟩) ht

def unitMove (e : Label n) : Move n := ⟨{e},0,e,true⟩

theorem unitSound {P U : Shore n} {s ρ : ℝ} {k : ℕ} (t : Panel G W P U c s ρ k)
    (hu : t.L.card = 1) {e : Label n} (he : e ∈ t.L) :
    (unitMove e).Sound G P U := by
  have eq : t.move (.hold e) = unitMove e := by
    obtain ⟨f,hf⟩ := card_eq_one.mp hu
    rw [hf,mem_singleton] at he
    subst f
    simp [unitMove,Panel.move,(t.unit hu).1,hf]
  rw [← eq]
  exact t.valid he

theorem two_tour (h : Hierarchy D id U)
    (one : ∀ P ∈ D, count G (outer P (U P)) = 1)
    {a : Shore n → Label n} (sound : ∀ P ∈ D, (unitMove (a P)).Sound G P (U P))
    {pay : Shore n → ℝ} (price : ∀ P ∈ D, pay P ≤ c (a P) * Panel.weight x P (U P))
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - (∑ P ∈ D, pay P)/2) := by
  obtain ⟨color,hcol⟩ := two_colors h one
  let T := fun b => D.filter fun P => color P = b
  let m := fun P => unitMove (a P)
  have tour (b : Bool) : TourAt c (cost c G + lpCost c x / 2 - ∑ P ∈ T b, pay P) := by
    have sub : T b ⊆ D := filter_subset _ _
    have valid : ∀ P ∈ T b, (m P).Sound G P (U P) := fun P hp => sound P (sub hp)
    have odd (P) (hp : P ∈ T b) (_ : (m P).hold) :
        Odd (count (result G (T b) m) (outer P (U P))) := by
      let E := outer P (U P)
      have ho := result_count (m := m) (hierarchy_restrict h sub) valid E
      have z (Q) (hq : Q ∈ T b) : count (m Q).del E = 0 := by
        refine count_zero fun f hf hf' => ?_
        have touch : Touch G Q (U Q) E :=
          ⟨f,Multiset.mem_of_le (valid Q hq).sub hf,(valid Q hq).rem _ hf,hf'⟩
        exact hcol P (sub hp) Q (sub hq) touch
          ((mem_filter.mp hp).2.trans (mem_filter.mp hq).2.symm)
      have eq : count G E = 1 := one P (sub hp)
      have empty : ∀ Q, count (m Q).add E = 0 := fun _ => rfl
      rw [sum_eq_zero z,eq,sum_eq_zero (fun Q _ => empty Q),add_zero,add_zero] at ho
      rw [show count (result G (T b) m) (outer P (U P)) = 1 from ho]
      exact odd_one
    have shield : Shielded (T b) id m := by simp [Shielded,m,unitMove]
    have ht := assembled_tour (hierarchy_restrict h sub) valid shield odd hn hc hx hg hl
    refine ht.mono (sub_le_sub_left (sum_le_sum fun P hp => ?_) _)
    simpa [m,unitMove,Move.gain,Move.held,Panel.weight] using price P (sub hp)
  have eq : (∑ P ∈ T true, pay P) + (∑ P ∈ T false, pay P) = ∑ P ∈ D, pay P := by
    simpa [T] using sum_filter_add_sum_filter_not D (fun P => color P = true) pay
  rcases le_total (∑ P ∈ T true, pay P) (∑ P ∈ T false, pay P) with hle|hle
  · exact (tour false).mono (by linarith only [eq,hle])
  · exact (tour true).mono (by linarith only [eq,hle])

end Reservations.Exterior.Exchange
