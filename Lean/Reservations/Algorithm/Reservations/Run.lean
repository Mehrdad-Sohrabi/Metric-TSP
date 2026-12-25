import Reservations.OfferCost

/-!
# An ancestor-first run of the seven-position construction

The state stores all decisions in the seven actual graphs. At each
merge the child is chosen adaptively. The extra multiset includes all
earlier substitutions, with multiplicity.
-/
noncomputable section
namespace Reservations.Exterior.Exchange
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1500000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D S R : Finset (Shore n)} {C : Shore n → Finset (Shore n)}

structure Sites (G : Edges n) (W : Finset (Label n)) (D : Finset (Shore n))
    (C : Shore n → Finset (Shore n)) : Prop where
  child : ∀ P ∈ D, ∀ U ∈ C P, U ⊆ P
  tree : ∀ P ∈ D, ∀ U ∈ C P, InducesTreeOn P W
  sole : ∀ P ∈ D, ∀ U ∈ C P, count G (outer P U) = 1
  apart : ∀ P ∈ D, ∀ Q ∈ D, P ≠ Q → ∀ U ∈ C P, ∀ V ∈ C Q,
    Disjoint P Q ∨ (Q ⊂ P ∧ (Q ⊆ U ∨ Disjoint Q U)) ∨
      (P ⊂ Q ∧ (P ⊆ V ∨ Disjoint P V))

theorem Sites.hier (s : Sites G W D C) (sub : S ⊆ D)
    {u : Shore n → Shore n} (h : ∀ P ∈ S, u P ∈ C P) :
    Hierarchy S id u :=
  ⟨fun P hp => s.child P (sub hp) _ (h P hp),
    fun P hp Q hq ne => s.apart P (sub hp) Q (sub hq) ne _ (h P hp) _ (h Q hq)⟩

theorem Hierarchy.side {U : Shore n → Shore n} (h : Hierarchy S id U)
    {P Q : Shore n} (hp : P ∈ S) (hq : Q ∈ S) (lt : Q ⊂ P) (ne : Q.Nonempty) :
    Q ⊆ U P ∨ Disjoint Q (U P) := by
  have hpq := card_lt_card lt
  rcases h.apart P hp Q hq (fun he => by rw [he] at hpq; omega) with
    hd | ⟨_,ok⟩ | ⟨hl,_⟩
  · obtain ⟨v,hv⟩ := ne
    exact (disjoint_left.mp hd (lt.1 hv) hv).elim
  · exact ok
  · have hl' : P.card < Q.card := card_lt_card hl
    omega

structure Run (G : Edges n) (W : Finset (Label n)) (S : Finset (Shore n))
    (C : Shore n → Finset (Shore n)) where
  u : Shore n → Shore n
  m : Shore n → Position → Move n
  freshCopy : Shore n → Position → Edges n
  chosen : ∀ P ∈ S, u P ∈ C P
  history : ∀ P ∈ S, Traffic G P (u P) (m P) (freshCopy P)
  guard : ∀ P ∈ S, ∀ p, ∀ Q ⊆ P, (Q ⊆ u P ∨ Disjoint Q (u P)) →
    InducesTreeOn Q W → ∀ f ∈ (m P p).add, f ∉ internalEdges Q
  odd : ∀ P ∈ S, ∀ p, (m P p).hold → available G S m (outer P (u P)) p

namespace Run
variable (run : Run G W S C)

def extras := ∑ p, fresh S run.freshCopy p

def earnings (c x : Vec n) := ∑ P ∈ S, ∑ p, (run.m P p).gain c x P (run.u P)

def enough (N : ℕ) (V : Position → Prop) : Prop :=
  (N = 0 → ∃ p q, p ≠ q ∧ V p ∧ V q) ∧ (N ≤ 1 → ∃ p, V p)

theorem available_enough (sites : Sites G W D C) (sub : S ⊆ D) {P : Shore n}
    (hp : P ∈ D) {U : Shore n} (hu : U ∈ C P) :
    enough (count run.extras (outer P U)) (available G S run.m (outer P U)) := by
  rw [extras,count_sum]
  exact two_and_one (sites.hier sub run.chosen) run.history (sites.sole P hp U hu)

theorem at_position (sites : Sites G W D C) (sub : S ⊆ D)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag)
    (p : Position) :
    TourAt c (cost c G + lpCost c x / 2 - ∑ P ∈ S, (run.m P p).gain c x P (run.u P)) := by
  have h := sites.hier sub run.chosen
  refine assembled_tour (m := fun P => run.m P p) h (fun P hp => (run.history P hp).valid p)
    ?_ (fun P hp => run.odd P hp p) hn hc hx hg hl
  intro Q hq P hp lt
  have ht := sites.tree Q (sub hq) _ (run.chosen Q hq)
  have hne : Q.Nonempty := card_pos.mp (by
    have := (inducesTreeOn_iff_card ht.1 Q).mp ht
    omega)
  exact run.guard P hp p Q lt.1 (h.side hp hq lt hne) ht

theorem tour (sites : Sites G W D C) (sub : S ⊆ D)
    (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (hg : (RecursiveTSP.Pricing.support G).Connected) (hl : ∀ f ∈ G, ¬ f.IsDiag) :
    TourAt c (cost c G + lpCost c x / 2 - run.earnings c x / 7) := by
  let f (p : Position) := ∑ P ∈ S, (run.m P p).gain c x P (run.u P)
  obtain ⟨p,_,hmax⟩ := exists_max_image univ f ⟨.a,mem_univ _⟩
  have hi := sum_le_sum hmax
  rw [sum_const,nsmul_eq_mul,card_univ,pos_card] at hi
  have eq : run.earnings c x = ∑ p, f p := sum_comm
  rw [eq]
  apply (run.at_position sites sub hn hc hx hg hl p).mono
  refine sub_le_sub_left ?_ _
  change (∑ p, f p)/7 ≤ f p
  norm_num at hi
  linarith

theorem extend (sites : Sites G W D C) (sub : S ⊆ D)
    {P U : Shore n} (hp : P ∈ D) (newP : P ∉ S) (hu : U ∈ C P)
    (order : ∀ Q ∈ S, ¬Q ⊂ P)
    {z : ℝ} {new : Edges n}
    (offer : Offer G W P U c x (available G S run.m (outer P U)) z new) :
    ∃ next : Run G W (insert P S) C, next.extras = run.extras + new ∧
      run.earnings c x + z ≤ next.earnings c x := by
  obtain ⟨M,F,ht,ho,hg,hz,hf⟩ := offer
  let u' := fun Q => if Q = P then U else run.u Q
  let m' := fun Q => if Q = P then M else run.m Q
  let f' := fun Q => if Q = P then F else run.freshCopy Q
  have ne (Q) (hQ : Q ∈ S) : Q ≠ P := fun h => newP (h ▸ hQ)
  have sel (Q) (hq : Q ∈ insert P S) : u' Q ∈ C Q := by
    rcases mem_insert.mp hq with rfl|hq
    · simpa [u'] using hu
    · simpa [u',ne Q hq] using run.chosen Q hq
  have history (Q) (hq : Q ∈ insert P S) : Traffic G Q (u' Q) (m' Q) (f' Q) := by
    rcases mem_insert.mp hq with rfl|hq
    · simpa [u',m',f'] using ht
    · simpa [u',m',f',ne Q hq] using run.history Q hq
  have guard (Q) (hq : Q ∈ insert P S) (p : Position) :
      ∀ A ⊆ Q, (A ⊆ u' Q ∨ Disjoint A (u' Q)) →
        InducesTreeOn A W → ∀ f ∈ (m' Q p).add, f ∉ internalEdges A := by
    rcases mem_insert.mp hq with rfl|hq
    · simpa [u',m'] using hg p
    · simpa [u',m',ne Q hq] using run.guard Q hq p
  have h := sites.hier (insert_subset hp sub) sel
  have same (p : Position) :
      result G S (fun Q => m' Q p) = result G S (fun Q => run.m Q p) := by
    unfold result edited
    erw [sum_congr (f := fun Q => (m' Q p).del) (s₂ := S) (g := fun Q => (run.m Q p).del) rfl
      (fun Q hq => by simp [m',ne Q hq]),
      sum_congr (f := fun Q => (m' Q p).add) (s₂ := S) (g := fun Q => (run.m Q p).add) rfl
      (fun Q hq => by simp [m',ne Q hq])]
  have odd (Q) (hq : Q ∈ insert P S) (p : Position) (hh : (m' Q p).hold) :
      available G (insert P S) m' (outer Q (u' Q)) p := by
    have previous (A) (ha : A ∈ insert P S) (hlt : Q ⊂ A) : A ∈ S := by
      rcases mem_insert.mp ha with rfl|ha
      · rcases mem_insert.mp hq with rfl|hq
        · exact (hlt.2 Subset.rfl).elim
        · exact (order Q hq hlt).elim
      · exact ha
    unfold available
    erw [ancestor_count (m := fun Q => m' Q p) h
      (fun A ha => (history A ha).valid p) hq (subset_insert P S) previous,same]
    rcases mem_insert.mp hq with rfl|hq
    · simp only [u',m',ite_true] at hh ⊢
      exact ho p hh
    · simp only [u',m',ne Q hq] at hh ⊢
      exact run.odd Q hq p hh
  refine ⟨⟨u',m',f',sel,history,guard,odd⟩,?_,?_⟩
  · have hstep (p) : fresh (insert P S) f' p = F p + fresh S run.freshCopy p := by
      unfold fresh
      rw [sum_insert newP,show f' P = F by simp [f']]
      exact congrArg (F p + ·) (sum_congr rfl (fun Q hq => by simp [f',ne Q hq]))
    change ∑ p, fresh (insert P S) f' p = _
    simp_rw [hstep]
    rw [sum_add_distrib,hf,add_comm]
    rfl
  · have heq :
        (∑ Q ∈ insert P S, ∑ p, (m' Q p).gain c x Q (u' Q)) =
          (∑ p, (M p).gain c x P U) + run.earnings c x := by
      rw [sum_insert newP,show m' P = M by simp [m'],show u' P = U by simp [u']]
      exact congrArg (_ + ·) (sum_congr rfl (fun Q hq => by simp [m',u',ne Q hq]))
    exact le_trans (by rw [add_comm]; exact add_le_add_left hz _) heq.symm.le

end Run
end Reservations.Exterior.Exchange
