import Reservations.Run
import CloudExteriorPaint

/-! The replay lemma records not only the new graph and its gain,
but exactly which moves have been installed at each site. -/
noncomputable section
namespace Reservations.Exterior.Exchange.Run
open Finset TSPGap RecursiveTSP.Pricing
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ} {G : Edges n} {W : Finset (Label n)} {c x : Vec n}
    {D S : Finset (Shore n)} {C : Shore n → Finset (Shore n)}
    (run : Run G W S C)

theorem explicit_extend (sites : Sites G W D C) (sub : S ⊆ D)
    {P U : Shore n} (hp : P ∈ D) (newP : P ∉ S) (hu : U ∈ C P)
    (order : ∀ Q ∈ S, ¬Q ⊂ P)
    {z : ℝ} {new : Edges n}
    {M : Position → Move n} {F : Position → Edges n}
    (ht : Traffic G P U M F) (ho : ∀ p, (M p).hold → available G S run.m (outer P U) p)
    (hg : ∀ p, ∀ Q ⊆ P, (Q ⊆ U ∨ Disjoint Q U) → InducesTreeOn Q W →
      ∀ f ∈ (M p).add, f ∉ internalEdges Q)
    (hz : z ≤ ∑ p, (M p).gain c x P U) (hf : (∑ p, F p) = new) :
    ∃ next : Run G W (insert P S) C, next.extras = run.extras + new ∧
      next.u P = U ∧ next.m P = M ∧
      (∀ Q ∈ S, next.u Q = run.u Q ∧ next.m Q = run.m Q) ∧
      run.earnings c x + z ≤ next.earnings c x := by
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
  refine ⟨⟨u',m',f',sel,history,guard,odd⟩,?_,
    by simp [u'],by simp [m'],fun Q hq => by simp [u',m',ne Q hq],?_⟩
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

end Reservations.Exterior.Exchange.Run
#print axioms Reservations.Exterior.Exchange.Run.explicit_extend
