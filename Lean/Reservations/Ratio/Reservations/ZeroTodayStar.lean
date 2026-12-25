import Reservations.ZeroTodayFlip

/-!
# §13, the internal edge at H*

A direct proof of the 11/4 row, without enumerating extensions of the
singleton plane. Its mark can coincide with at most one of the four
represented translates r+h_c, r+h_f, t+h_c, t+h_f. The other lower
index gives the extra nonzero bit in the paired-orientation bound.
-/
noncomputable section
namespace Reservations.Selection.System.Transfer.ZeroData
open Finset Parity LocalBits Classical
set_option maxHeartbeats 3000000
set_option linter.unusedSectionVars false
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} [Fintype J]
    {j k i M u c f : J} {p b d e g : Bool}

theorem star_mark {r : A}
    (l : r = D.value u d + D.value c b)
    (l' : r = D.value u (!d) + D.value f e) :
    D.mark u = D.value c b + D.value f e := by
  rw [← cancel_left l,← cancel_left l',add_add_add_comm,double_zero,zero_add,D.partner]

theorem star_distinct (hh : D.Distinct)
    (low : D.ht c < D.ht u) (h : D.mark u = D.value c b + D.value f e) : c ≠ f := by
  intro eq
  subst f
  by_cases be : e = b
  · rw [be,double_zero] at h
    exact hh.nz u h
  rw [bool_neP be,D.partner] at h
  exact low.ne (congrArg D.ht (hh.inj h).symm)

theorem repr_off (hh : D.Distinct) {r : A} (a : D.Represented r)
    (different : D.mark i ≠ r) (g : Bool) : outside_two r (D.value i g) (D.mark i) := by
  apply plane_off
  intro x y h
  obtain ⟨u,c,d,b,lt,e⟩ := a
  exact different ((plane_mark hh lt (e.symm.trans h)).trans e.symm)

/-- The two translates at one of the two lower indices miss the whole plane. -/
theorem star_off (hh : D.Distinct) (i : J) (g : Bool)
    {r t : A} (low : D.ht c < D.ht u) (low' : D.ht f < D.ht u)
    (l : r = D.value u d + D.value c b)
    (l' : r = D.value u (!d) + D.value f e)
    (v : t = D.value c (!b) + D.value f (!e)) :
    ∃ a, (a = c ∨ a = f) ∧ outside_two (r + D.mark a) (D.value i g) (D.mark i) ∧
      outside_two (t + D.mark a) (D.value i g) (D.mark i) := by
  have cf := star_distinct hh low (star_mark l l')
  have cr : D.Represented (r + D.mark c) := (off_row_pair low l).2.2.1
  have fr : D.Represented (r + D.mark f) := (off_row_pair low' l').2.2.1
  have diff : D.ht c ≠ D.ht f := fun e => cf (D.inj e)
  have ct : D.Represented (t + D.mark c) := by
    rw [v,add_right_comm,D.mark_partner]
    exact D.repr_pair diff _ _
  have ft : D.Represented (t + D.mark f) := by
    rw [v,add_assoc,D.mark_partner]
    exact D.repr_pair diff _ _
  have mixed {a z : J} (la : D.ht a < D.ht u) (lz : D.ht z < D.ht u)
      (eq : r + D.mark a = t + D.mark z) : False := by
    have tr := top_add_below (D.repr_top d b low l)
      (show D.Below (D.ht u) (D.mark a) from fun _ h => D.mark_lower _ _ (la.le.trans h))
    have tb : D.Below (D.ht u) t := by
      rw [v]
      exact D.below_add (value_below_of_lt _ low) (value_below_of_lt _ low')
    have tl := D.below_add tb
      (show D.Below (D.ht u) (D.mark z) from fun _ h => D.mark_lower _ _ (lz.le.trans h))
    rw [eq] at tr
    exact (lt_irrefl _) (D.lower_top tr tl)
  have same {v : A} (h : v + D.mark c = v + D.mark f) : False :=
    cf (hh.inj (add_left_cancel h))
  by_cases hc : D.mark i = r + D.mark c
  · exact ⟨f,.inr rfl,repr_off hh fr (fun h => same (hc.symm.trans h)) _,
      repr_off hh ft (fun h => mixed low low' (hc.symm.trans h)) _⟩
  by_cases ht : D.mark i = t + D.mark c
  · exact ⟨f,.inr rfl,repr_off hh fr (fun h => mixed low' low (h.symm.trans ht)) _,
      repr_off hh ft (fun h => same (ht.symm.trans h)) _⟩
  exact ⟨c,.inl rfl,repr_off hh cr hc _,repr_off hh ct ht _⟩



theorem star_force (hh : D.Distinct)
    (top : D.Top (D.ht M) (D.mark j))
    (low : D.ht c < D.ht u) (low' : D.ht f < D.ht u)
    (l : D.mark j + D.value M p = D.value u d + D.value c b)
    (l' : D.mark j + D.value M p = D.value u (!d) + D.value f e)
    (v : D.mark j + D.value M (!p) = D.value c (!b) + D.value f (!e))
    {x : Mask A} {s : J → Bool}
    (a : uncovered D j k i g x s) (a' : uncovered D j k i g x (flip M s))
    (m : x (D.mark M) = 0) :
    x (D.mark c) ≠ 0 ∧ x (D.mark f) ≠ 0 := by
  have um := D.lower_top (D.repr_top d b low l) (D.translate M top p)
  have ne {a b : J} (h : D.ht a < D.ht b) : b ≠ a := fun h' => h.ne (congrArg D.ht h'.symm)
  have mu := ne um
  have mc := ne (low.trans um)
  have mf := ne (low'.trans um)
  have cf := star_distinct hh low (star_mark l l')
  have uc0 := not_pair a a' m mu mc (ne low) l
  have uf0 := not_pair a a' m mu mf (ne low') l'
  have cf0 := not_pair a a' m mc mf cf v
  have eq : D.mark j + D.value M (!p) = D.mark u + (D.mark c + D.mark f) := by
    rw [star_mark l l',add_add_add_comm,D.mark_partner,D.mark_partner,v]
  have tr : x (D.mark u) + (x (D.mark c) + x (D.mark f)) ≠ 0 := by
    intro zero
    exact a.2 (.inl
      ⟨a.1.1,M,!p,top,by rw [eq,map_add,map_add,zero],m⟩)
  constructor
  · intro y
    have h := (binary (x (D.mark u))).resolve_left (fun h => uc0 ⟨h,y⟩)
    have h' := (binary (x (D.mark f))).resolve_left (fun h => cf0 ⟨y,h⟩)
    exact tr (by rw [h,h',y,zero_add,double_zero])
  intro y
  have h := (binary (x (D.mark u))).resolve_left (fun h => uf0 ⟨h,y⟩)
  have h' := (binary (x (D.mark c))).resolve_left (fun h => cf0 ⟨h,y⟩)
  exact tr (by rw [h,h',y,add_zero,double_zero])

theorem star_bound (reg : D.Regular) (hh : D.Distinct)
    (edge : siteEdge D j k (i,g)) (h : band D j = .star) : upperCost D j k i g ≤ 11/4 := by
  have shape : starShape D j := by
    unfold band at h
    split_ifs at h
    assumption
  obtain ⟨M,u,c,f,p,d,b,e,lev,low,low',l,l',v⟩ := shape
  have top : D.Top (D.ht M) (D.mark j) := by
    rw [← lev]
    exact D.height_top reg (hh.nz j)
  have um := D.lower_top (D.repr_top d b low l) (D.translate M top p)
  have lt : D.ht i < D.ht M := (shared_below reg hh edge.2 edge.1).trans_eq lev
  obtain ⟨a,eq,hr,ht⟩ := star_off hh i g low low' l l' v
  have la : D.ht a < D.ht M := by
    rcases eq with rfl|rfl
    · exact low.trans um
    exact low'.trans um
  refine cost_flipped reg hh top lt
    (fun _ ht => D.mark_lower a _ (la.le.trans ht)) hr ht ?_
  intro x s a₀ a₁ m
  have force := star_force hh top low low' l l' v a₀ a₁ m
  rcases eq with rfl|rfl
  · exact force.1
  exact force.2

theorem star_test (reg : D.Regular) (hh : D.Distinct) (Z : D.Family) (j k : J) (r : J × Bool)
    (z : zeroOwner D j) (_ : zeroOwner D k) (edge : siteEdge D j k r)
    (h : band D j = .star) : cost Z j k r ≤ 11/4 := by
  obtain ⟨i,g⟩ := r
  exact (cost_upper Z k i g z).trans (star_bound reg hh edge h)

end Reservations.Selection.System.Transfer.ZeroData
#print axioms Reservations.Selection.System.Transfer.ZeroData.star_test
