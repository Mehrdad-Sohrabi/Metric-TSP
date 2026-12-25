import Reservations.PaperZeroFinish

/-!
# Exceptional edges of cost above five halves

Once the singleton mark equals the crossed sum of the two slots,
deleting its partner from the two residuals leaves two marks. Neither
residual can be represented. The common top of one residual recovers
the singleton index, proving the bound of two such incidences.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 1900000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {Z : D.Family} {j k M i : J} {b : Bool}

def crossed (D : System I J A) (k M i : J) : Prop :=
  ∃ u c : J,∃ p f t : Bool,D.ht c < D.ht u ∧
    D.mark k + D.value M p = D.value u f + D.value c t ∧
    D.mark k + D.value M (!p) = D.value u (!f) + D.value c (!t) ∧
    D.mark i = D.value u (!f) + D.value c t

def CrossTest (Z : D.Family) := ∀ j k i b,zeroOwner D j → zeroOwner D k →
  band D k = .E → siteEdge D k j (i,b) → 5/2 < cost Z k j (i,b) →
  ∃ M,level D j = D.ht M ∧ crossed D k M i

def leftMark (D : System I J A) (j M i : J) (b p : Bool) :=
  ∃ t,D.ht t < D.ht i ∧ D.mark j + D.value M p = D.value i (!b) + D.mark t

theorem crossed_left (e : siteEdge D k j (i,b)) (h : crossed D k M i) (p : Bool) :
    leftMark D j M i b p := by
  obtain ⟨u,c,d,f,t,lt,l,r,m⟩ := h
  have ui := D.lower_top (D.repr_top _ _ lt m) (D.mark_lower i)
  have w : D.mark j + D.value M p = D.value i b + (D.mark k + D.value M p) := by
    rw [←add_assoc,add_comm (D.value i b),cancel_right e.2]
  have a : D.mark i + D.mark u = D.value u f + D.value c t := by
    rw [m,add_right_comm,D.mark_partner,Bool.not_not]
  have g : D.mark i + D.mark c = D.value u (!f) + D.value c (!t) := by
    rw [m,add_assoc,D.mark_partner]
  by_cases pd : p = d
  · exact ⟨u,ui,by rw [w,pd,l,←a,←add_assoc,D.mark_partner]⟩
  exact ⟨c,lt.trans ui,by rw [w,bool_neP pd,r,←g,←add_assoc,D.mark_partner]⟩

theorem left_top {p : Bool} (h : leftMark D j M i b p) :
    D.Top (D.ht i) (D.mark j + D.value M p) := by
  obtain ⟨t,lt,e⟩ := h
  rw [e]
  exact top_add_below (D.top _ _) (fun a ha => D.mark_lower t a (by omega))

theorem left_not_repr (reg : D.Regular) (hh : D.Distinct)
    (z : zeroOwner D k) (e : siteEdge D k j (i,b)) (a : level D j = D.ht M)
    (h : crossed D k M i) (p : Bool) : ¬D.Represented (D.mark j + D.value M p) := by
  rintro ⟨v,w,d,f,lt,eq⟩
  have g := crossed_left e h p
  have vi := D.inj (D.unique_top (D.repr_top _ _ lt eq) (left_top g))
  subst v
  by_cases db : d = b
  · have im : D.ht i < D.ht M := (shared_below reg hh e.2 e.1).trans_eq (e.1.symm.trans a)
    apply z.1
    refine ⟨M,w,p,f,lt.trans im,?_⟩
    rw [db] at eq
    rw [e.2,←cancel_left eq]
    abel_nf
    simp [two_smul,double_zero]
  obtain ⟨t,_,g⟩ := g
  rw [bool_neP db] at eq
  exact hh.sep t w f (add_left_cancel (g.symm.trans eq))

theorem triple_pair {x : Mask A} {s : J → Bool} (top : D.Top (D.ht M) (D.mark j))
    (tr : D.TripleEvent x s j) : ∃ p,D.Represented (D.mark j + D.value M p) := by
  have ordered {u t : J} {p f b : Bool} (ne : u ≠ t)
      (h : D.mark j = D.value M p + (D.value u f + D.value t b)) :
      ∃ p,D.Represented (D.mark j + D.value M p) := by
    refine ⟨p,?_⟩
    rcases lt_or_gt_of_ne (show D.ht u ≠ D.ht t from fun a => ne (D.inj a)) with a|a
    · exact ⟨_,_,_,_,a,(cancel_left h).trans (add_comm _ _)⟩
    exact ⟨_,_,_,_,a,cancel_left h⟩
  obtain ⟨_,u,v,w,f,g,h,uv,uw,vw,eq,_⟩ := tr
  rcases triple_top_owner uv uw vw eq top with rfl|rfl|rfl
  · exact ordered vw eq
  · exact ordered (p:=g) (f:=f) (b:=h) uw (by rw [eq]; abel)
  exact ordered (p:=h) (f:=f) (b:=g) uv (by rw [eq]; abel)

theorem zero_far (reg : D.Regular) (hh : D.Distinct) (cross : CrossTest Z)
    (z : zeroOwner D j) (e : farEdge Z j k) : tripleRate D j = 0 := by
  obtain ⟨y,ek,⟨i,b⟩,a,high⟩ := e
  obtain ⟨M,t,g⟩ := cross j k i b z y ek a high
  have top : D.Top (D.ht M) (D.mark j) := by rw [← t];exact D.height_top reg (hh.nz j)
  have off (x : Mask A) (s : J → Bool) : ¬ D.TripleEvent x s j := by
    intro h
    obtain ⟨p,r⟩ := triple_pair top h
    exact left_not_repr reg hh y a t g p r
  simp [tripleRate,chargeMean,outsideTriple,ind,off,D.mean_const]

theorem two_far (cross : CrossTest Z) (z : zeroOwner D j) (hh : D.Distinct) :
    (univ.filter (farEdge Z j)).card ≤ 2 := by
  let K := univ.filter (farEdge Z j)
  have cert (k : J) (hk : k ∈ K) : ∃ M i b,level D j = D.ht M ∧
      D.Top (D.ht i) (D.mark j + D.value M true) ∧ D.mark k = D.mark j + D.value i b := by
    obtain ⟨_,y,ek,⟨i,b⟩,a,high⟩ := mem_filter.mp hk
    obtain ⟨M,t,g⟩ := cross j k i b z y ek a high
    exact ⟨M,i,b,t,left_top (crossed_left a g true),a.2⟩
  choose! M i b t top eq using cert
  have inj : Set.InjOn b K := by
    intro k hk l hl be
    have h := top l hl
    rw [D.inj ((t l hl).symm.trans (t k hk))] at h
    have ik := D.inj (D.unique_top (top k hk) h)
    apply hh.inj
    rw [eq k hk,eq l hl,ik,be]
  have card : K.card ≤ (univ : Finset Bool).card :=
    card_le_card_of_injOn b (fun _ _ => mem_univ _) inj
  simpa [K] using card

theorem neighbors_of_crossed (reg : D.Regular) (hh : D.Distinct) (cross : CrossTest Z)
    (low : ∀ j k,zeroOwner D j → zeroOwner D k → adj D j k → focus (band D j) →
      tripleRate D k ≤ 7/32)
    (star : ∀ j k r,zeroOwner D j → zeroOwner D k → siteEdge D j k r →
      band D j = .star → cost Z j k r ≤ 11/4) : Neighbor Z :=
  ⟨low,fun _ _ z e => zero_far reg hh cross z e,fun _ z => two_far cross z hh,star⟩

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.neighbors_of_crossed
