import Reservations.ZeroTodayNeighbor

/-!
# §13. The type-zero neighbor table

An E owner has complementary arms. Outside E, every focused owner
has a double higher arm. In both configurations every internal neighbor
has rate at most 7/32.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k i M u c f : J} {p a b d e q : Bool}

theorem focus_shape (reg : D.Regular) (hh : D.Distinct) (z : zeroOwner D j)
    (h : focus (band D j)) : complementary D j ∨ doubleHigher D j := by
  by_cases comp : complementary D j
  · exact .inl comp
  right
  have marked : ∃ M, D.ht M = level D j := by
    have j' := z.2
    unfold unmarked at j'
    push Not at j'
    exact j'
  obtain ⟨M,m⟩ := marked
  by_cases high : 11/32 < tripleRate D j
  · exact above_m reg hh (j:=j) (M:=M) (by rw [m];exact D.height_top reg (hh.nz _)) comp high
  have mid : ¬3/8 < tripleRate D j := by linarith only [high]
  by_contra nd
  unfold focus band at h
  simp only [comp,high,mid,nd,↓reduceIte] at h
  split_ifs at h <;> simp_all

theorem low_test (reg : D.Regular) (hh : D.Distinct) (j k : J)
    (z : zeroOwner D j) (y : zeroOwner D k)
    (edge : adj D j k) (h : focus (band D j)) : tripleRate D k ≤ 7/32 := by
  obtain ⟨⟨i,b⟩,edge⟩ := edge
  have upper {u M : J} {p : Bool} (jt : D.Top (D.ht M) (D.mark j))
      (kt : D.Top (D.ht M) (D.mark k))
      (l : D.Top (D.ht u) (remRow D j M p))
      (lt : D.Below (D.ht u + 1) (remRow D j M (!p)))
      (cover : ∀ d, ∃ q c a, remRow D j M q = D.value u d + D.value c a)
      (le : D.ht u ≤ D.ht i) : tripleRate D k ≤ 7/32 := by
    rcases le.eq_or_lt with eq|lo
    · have ui := D.inj eq
      subst u
      obtain ⟨q,c,a,f⟩ := cover b
      exact (no_equal_upper y kt edge f).elim
    apply singleton_above reg hh z jt kt edge
    intro a
    by_cases ap : a = p
    · rw [ap]
      exact fun _ g => l.1 _ (lo.trans_le g)
    rw [bool_neP ap]
    exact fun _ g => lt _ (lo.trans_le g)
  have tops {M : J} (lev : level D j = D.ht M) :
      D.Top (D.ht M) (D.mark j) ∧ D.Top (D.ht M) (D.mark k) := by
    rw [←lev]
    exact ⟨D.height_top reg (hh.nz j),by rw [←edge.1]; exact D.height_top reg (hh.nz k)⟩
  rcases focus_shape reg hh z h with ⟨M,u,c,p,d,a,lev,lo,r,t⟩|⟨M,p,lev,le,u,all⟩
  · obtain ⟨jt,kt⟩ := tops lev
    rcases lt_or_ge (D.ht i) (D.ht u) with below|above
    · exact (lower_E (p:=p) reg hh kt edge lo r t below).2
    apply upper (u:=u) (p:=p) jt kt (D.repr_top _ _ lo r) (D.repr_top _ _ lo t).1 _ above
    intro f
    by_cases eq : f = d
    · exact ⟨p,c,a,eq.symm ▸ r⟩
    exact ⟨!p,c,!a,(bool_neP eq).symm ▸ t⟩
  obtain ⟨jt,kt⟩ := tops lev
  obtain ⟨c,a,lo,r⟩ := all true
  have tr : D.Top (D.ht u) (remRow D j M p) := D.repr_top _ _ lo r
  have height := D.unique_top (rem_ge reg hh j M p) tr
  have less : D.height (remRow D j M (!p)) < D.ht u := le.trans_eq height
  rcases lt_or_ge (D.ht i) (D.ht u) with below|above
  · exact below_double reg hh kt edge less all below
  refine upper jt kt tr ?_ ?_ above
  · exact fun _ g => (rem_ge reg hh j M (!p)).1 _ (less.trans_le ((Nat.le_succ _).trans g))
  intro f
  obtain ⟨t,d,_,l⟩ := all f
  exact ⟨p,t,d,l⟩

theorem neighbor_test (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) : Neighbor Z :=
  neighbors_of_crossed reg hh (cross_of_plane hh (plane_test reg hh Z))
    (low_test reg hh) (star_test reg hh Z)

theorem local_of_price_rows (reg : D.Regular) (hh : D.Distinct)
    (discount : Discount Z) (high : (chart Z (fun _ => 0)).Positive) :
    LocalTests Z :=
  ⟨plane_test reg hh Z,low_test reg hh,star_test reg hh Z,discount,high⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.neighbor_test
#print axioms Reservations.Selection.System.Transfer.ZeroData.local_of_price_rows
