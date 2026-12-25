import RecursiveTSP.Ratio
import TSPGap.TreeDistBridge

/-!
# The classical bounded subtour polytope

Unordered pairs include the diagonal in the ambient vector space.
Every relevant edge already has weight at most one by the two-vertex
cut constraint. Setting the diagonal to zero therefore yields a point
of a compact polytope, with exactly the same objective at any costs.
-/

noncomputable section
namespace RecursiveTSP
open TSPGap Finset
variable {n : ℕ} {x c : Sym2 (Fin n) → ℝ}

/-- The Held–Karp polytope, with explicit box bounds and zero diagonal. -/
def boundedSubtour (n : ℕ) : Set (Sym2 (Fin n) → ℝ) :=
  {x | (∀ e, x e ∈ Set.Icc (0:ℝ) 1) ∧ (∀ v : Fin n, x s(v,v) = 0) ∧
    (∀ v : Fin n, cutSum x {v} = 2) ∧
    ∀ S : Finset (Fin n), S.Nonempty → S ≠ univ → 2 ≤ cutSum x S}

theorem boundedSubtour_subset (n : ℕ) : boundedSubtour n ⊆ subtourLP n :=
  fun _ hx => ⟨fun e => (hx.1 e).1,hx.2.2⟩

theorem offdiag_le_one (hn : 3 ≤ n) (hx : x ∈ subtourLP n)
    (e : Sym2 (Fin n)) (he : ¬e.IsDiag) : x e ≤ 1 := by
  induction e using Sym2.ind with
  | _ u v =>
    have hne := mt Sym2.mk_isDiag_iff.mpr he
    have hc : ({u,v} : Finset (Fin n)).card = 2 := card_pair hne
    have hproper : ({u,v} : Finset (Fin n)) ≠ univ := by
      intro hu
      rw [hu,card_univ,Fintype.card_fin] at hc
      omega
    have h := hx.2.2 {u,v} (insert_nonempty _ _) hproper
    have hi : s(u,v) ∈ internalEdges ({u,v} : Finset (Fin n)) :=
      mem_internalEdges_pair.mpr ⟨hne,by simp,by simp⟩
    have hle := single_le_sum (f := x) (fun e _ => hx.1 e) hi
    rw [sum_internalEdges_eq hx,hc] at hle
    push_cast at hle
    linarith

theorem normalize_subtour (hn : 3 ≤ n) (hx : x ∈ subtourLP n) :
    ∃ z ∈ boundedSubtour n, ∀ c, lpCost c z = lpCost c x := by
  let z : Sym2 (Fin n) → ℝ := fun e => if e.IsDiag then 0 else x e
  have he (e : Sym2 (Fin n)) (h : e ∈ edgeFinset n) : z e = x e :=
    ite_eq_right (mem_filter.mp h).2
  have hcut (S : Finset (Fin n)) : cutSum z S = cutSum x S :=
    sum_congr rfl (fun e h => he e (cutEdges_subset_edgeFinset S h))
  refine ⟨z,⟨?_,fun v => by simp [z],fun v => (hcut _).trans (hx.2.1 v),
    fun S hs hp => (hx.2.2 S hs hp).trans_eq (hcut S).symm⟩,?_⟩
  · intro e
    unfold z
    split
    · exact ⟨le_rfl,zero_le_one⟩
    · rename_i h
      exact ⟨hx.1 _,offdiag_le_one hn hx _ h⟩
  intro c
  exact sum_congr rfl (fun e h => congrArg (c e * ·) (he e h))

theorem boundedSubtour_nonempty (hn : 3 ≤ n) : (boundedSubtour n).Nonempty := by
  obtain ⟨_,x,hx,_⟩ := lp_nonempty hn (fun _ => 0)
  obtain ⟨z,hz,_⟩ := normalize_subtour hn hx
  exact ⟨z,hz⟩

theorem boundedSubtour_compact (n : ℕ) : IsCompact (boundedSubtour n) := by
  have hbox : IsCompact {x : Sym2 (Fin n) → ℝ | ∀ e, x e ∈ Set.Icc (0:ℝ) 1} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hcut (S : Finset (Fin n)) : Continuous fun x => cutSum x S :=
    continuous_finsetSum _ fun e _ => continuous_apply _
  refine hbox.of_isClosed_subset ?_ (fun _ h => h.1)
  simp only [boundedSubtour,Set.ofPred_and,Set.ofPred_forall]
  exact (isClosed_iInter fun e => isClosed_Icc.preimage (continuous_apply e)).inter
    ((isClosed_iInter fun v => isClosed_eq (continuous_apply s(v,v)) continuous_const).inter
      ((isClosed_iInter fun v => isClosed_eq (hcut {v}) continuous_const).inter
        (isClosed_iInter fun S => isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le continuous_const (hcut S))))

theorem lpValues_eq_image (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) :
    lpValues c = lpCost c '' boundedSubtour n := by
  ext v
  constructor
  · rintro ⟨x,hx,rfl⟩
    obtain ⟨z,hz,he⟩ := normalize_subtour hn hx
    exact ⟨z,hz,he c⟩
  rintro ⟨x,hx,rfl⟩
  exact ⟨x,boundedSubtour_subset n hx,rfl⟩

theorem lpOpt_eq_bounded (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) :
    lpOpt c = sInf (lpCost c '' boundedSubtour n) :=
  congrArg sInf (lpValues_eq_image hn c)

/-- The infimum in the ratio is an actual minimum, even for arbitrary
real costs. -/
theorem lpOpt_attained (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) :
    ∃ x ∈ boundedSubtour n, lpCost c x = lpOpt c := by
  have hc : Continuous (lpCost c) := continuous_finsetSum _ fun e _ =>
    continuous_const.mul (continuous_apply _)
  obtain ⟨x,hx,hmin⟩ := (boundedSubtour_compact n).exists_isMinOn
      (boundedSubtour_nonempty hn) hc.continuousOn
  rw [lpOpt_eq_bounded hn]
  refine ⟨x,hx,?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨x,hx,rfl⟩,?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmin hy

/-- Every Hamiltonian cycle on n vertices is represented by a list of n
undirected labels, so only finitely many objectives arise. -/
theorem tourValues_finite (c : Sym2 (Fin n) → ℝ) : (tourValues c).Finite := by
  let obj := fun e : Fin n → Sym2 (Fin n) => ((List.ofFn e).map c).sum
  refine (Set.finite_range obj).subset ?_
  rintro _ ⟨v,w,hw,rfl⟩
  have ht : w.edges.length = n := by simp [hw.length_eq]
  have hex (l : List (Sym2 (Fin n))) (h : l.length = n) :
      ∃ e : Fin n → Sym2 (Fin n), List.ofFn e = l := by
    exact Eq.mp (congrArg (fun m => ∃ e : Fin m → Sym2 (Fin n), List.ofFn e = l) h)
      ⟨l.get,List.ofFn_get l⟩
  obtain ⟨e,he⟩ := hex w.edges ht
  exact ⟨e,by rw [tourCost]; unfold obj; rw [he]⟩

theorem tourOpt_attained (hn : 3 ≤ n) (c : Sym2 (Fin n) → ℝ) :
    ∃ (v : Fin n) (w : (⊤ : SimpleGraph (Fin n)).Walk v v),
      w.IsHamiltonianCycle ∧ tourCost c w = tourOpt c := by
  have hc : IsMetric (fun _ : Sym2 (Fin n) => (0:ℝ)) := ⟨fun _ => le_rfl,fun _ _ _ => by norm_num⟩
  obtain ⟨_,x,hx,_⟩ := lp_nonempty hn c
  obtain ⟨v,w,hw,_⟩ := finite_bound hn hc hx
  have hne : (tourValues c).Nonempty := ⟨_,v,w,hw,rfl⟩
  obtain ⟨z,hz⟩ := (tourValues_finite c).isCompact.exists_isLeast hne
  change tourOpt c ∈ tourValues c
  rw [tourOpt,hz.csInf_eq]
  exact hz.1

end RecursiveTSP
