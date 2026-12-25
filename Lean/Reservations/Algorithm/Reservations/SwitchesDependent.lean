import Reservations.SwitchesInterleaved
import Reservations.ChooseDependent

/-!
# Spoke switches set up after the earlier choices

In §11 the pieces are processed by nondecreasing scheduled price, and the two candidate
spokes of a piece are found in the *current* spoke forest, after the exchanges at the
earlier pieces have been made (Draft lines 4276–4327). With alternatives fixed in
advance, the property that lets a candidate replace the tree spoke can fail for some
choice vector (see `scratchF/switch_order.py`): an earlier exchange may move a subtree
from one branch of a later piece to another.

`SwitchesD` lets the two candidates `near F i`, `far F i` of switch `i` depend on the
choices `F j` of the switches decided before it in the merged order (`causal`), and asks
only for the exchange cycle (`cycle`): with the earlier choices made, the later switches
still at their tree spokes, all attachments and ordinary links present, and the chosen
candidate added, the two ends of the replaced spoke stay joined. The parity choice is
`choose_dep`; the tour (`scheduled_tour`) has the statement of `SwitchesI.scheduled_tour`
with the price conditions required for every choice vector.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2400000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Interleaved P k}

/-- A link whose two ends are joined in a graph not crossing a cut does not cross it. -/
theorem not_cut_of_reach {M : Edges n} {A : Finset (Fin n)} {u v : Fin n}
    (miss : ∀ e ∈ M, e ∉ cutEdges A) (h : (support M).Reachable u v) :
    s(u,v) ∉ cutEdges A := by
  have j : Joined M {u,v} := by
    intro a ha b hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
    · exact .refl _
    · exact h
    · exact h.symm
    · exact .refl _
  have side := j.same_side miss (mem_insert_self u {v}) (mem_insert_of_mem (mem_singleton_self v))
  intro cross
  rcases mem_cutEdges_pair.mp cross with ⟨hu,hv⟩|⟨hv,hu⟩
  · exact hv (side.mp hu)
  · exact hu (side.mpr hv)

/-- Switches whose candidates are chosen after the earlier switches. -/
structure SwitchesD (E : Interleaved P k) where
  base : Edges n
  old : Fin k → Label n
  near : (Fin k → Label n) → Fin k → Label n
  far : (Fin k → Label n) → Fin k → Label n
  piece : Fin k → Finset (Fin n)
  start : E.core = base + copies univ old
  local_join : ∀ i,
    Joined (base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
    Joined (base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i)
  order : Fin (m + k) ≃ Fin m ⊕ Fin k
  causal : ∀ (F F' : Fin k → Label n) (i : Fin k),
    (∀ j, order.symm (.inr i) < order.symm (.inr j) → F j = F' j) →
      near F i = near F' i ∧ far F i = far F' i
  first : ∀ F i, near F i ∈ cutEdges (E.U i)
  second : ∀ F i, far F i ∉ cutEdges (E.U i)
  nondiag : ∀ F i, ¬(far F i).IsDiag
  merged : ∀ F t t', t < t' →
    Sum.elim P.a (near F) (order t) ∉ cutEdges (Sum.elim P.U E.U (order t')) ∧
      Sum.elim P.b (far F) (order t) ∉ cutEdges (Sum.elim P.U E.U (order t'))
  cycle : ∀ (F : Fin k → Label n), (∀ j, F j = near F j ∨ F j = far F j) → ∀ i u v,
    old i = s(u,v) →
    (support (base + copies univ E.edge + copies univ P.a + copies univ P.b +
      copies (Iio i) F + copies (Ioi i) old + copies {i} F)).Reachable u v
  parts_legal : ∀ (F : Fin k → Label n), (∀ j, F j = near F j ∨ F j = far F j) →
    ∀ j : Fin m,
    let M := base + copies univ F +
      copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
      copies (Iio j) P.a + copies (Iio j) P.b
    Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)

namespace SwitchesD
variable (S : SwitchesD E) {F : Fin k → Label n}

def legal (F : Fin k → Label n) := ∀ i, F i = S.near F i ∨ F i = S.far F i
def altered (F : Fin k → Label n) := S.base + copies univ F + copies univ E.edge

theorem old_avoids (h : S.legal F) {A : Finset (Fin n)}
    (miss : ∀ e ∈ S.altered F + copies univ P.a + copies univ P.b, e ∉ cutEdges A)
    (i : Fin k) : S.old i ∉ cutEdges A := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    have mb : ∀ e ∈ S.base, e ∉ cutEdges A := fun e he => miss _ (Multiset.mem_add.mpr
      (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inl he))))))))
    have mf (j) : F j ∉ cutEdges A := miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
      (.inl (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))))))))
    have me (j) : E.edge j ∉ cutEdges A := miss _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr (mem_copies.mpr
        ⟨j,mem_univ _,rfl⟩)))))))
    have ma (j) : P.a j ∉ cutEdges A := miss _ (Multiset.mem_add.mpr (.inl
      (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))))
    have mb' (j) : P.b j ∉ cutEdges A := miss _ (Multiset.mem_add.mpr (.inr
      (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))
    have mg : ∀ e ∈ S.base + copies univ E.edge + copies univ P.a + copies univ P.b +
        copies (Iio i) F + copies (Ioi i) S.old + copies {i} F, e ∉ cutEdges A := by
      intro e he
      rcases Multiset.mem_add.mp he with h0|h7
      · rcases Multiset.mem_add.mp h0 with h1|h6
        · rcases Multiset.mem_add.mp h1 with h2|h5
          · rcases Multiset.mem_add.mp h2 with h3|h4
            · rcases Multiset.mem_add.mp h3 with h3'|h3''
              · rcases Multiset.mem_add.mp h3' with hb|he'
                · exact mb e hb
                obtain ⟨j,_,rfl⟩ := mem_copies.mp he'
                exact me j
              obtain ⟨j,_,rfl⟩ := mem_copies.mp h3''
              exact ma j
            obtain ⟨j,_,rfl⟩ := mem_copies.mp h4
            exact mb' j
          obtain ⟨j,_,rfl⟩ := mem_copies.mp h5
          exact mf j
        obtain ⟨j,hj,rfl⟩ := mem_copies.mp h6
        exact ih j (mem_Ioi.mp hj)
      obtain ⟨j,_,rfl⟩ := mem_copies.mp h7
      exact mf j
    induction hold : S.old i using Sym2.ind with
    | _ u v =>
      exact not_cut_of_reach mg (S.cycle F h i u v hold)

/-- The altered graph with all ordinary links preserves every cut test of the full graph. -/
theorem preserves (h : S.legal F) :
    Preserves (P.G + copies univ P.a + copies univ P.b)
      (S.altered F + copies univ P.a + copies univ P.b) := by
  intro A hn e he
  rw [E.base,S.start] at he
  rcases Multiset.mem_add.mp he with h1|hb'
  · rcases Multiset.mem_add.mp h1 with h2|ha
    · rcases Multiset.mem_add.mp h2 with h3|he'
      · rcases Multiset.mem_add.mp h3 with hb|ho
        · exact hn _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
            (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))))))
        obtain ⟨i,_,rfl⟩ := mem_copies.mp ho
        exact S.old_avoids h hn i
      exact hn _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
        (Multiset.mem_add.mpr (.inr he'))))))
    exact hn _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr ha))))
  exact hn _ (Multiset.mem_add.mpr (.inr hb'))

theorem no_loop (h : S.legal F) : ∀ e ∈ S.altered F, ¬e.IsDiag := by
  intro e he
  simp only [altered,Multiset.mem_add] at he
  rcases he with (hb|hf)|ha
  · exact E.loopless _ (by rw [S.start]; exact Multiset.mem_add.mpr (.inl hb))
  · obtain ⟨i,_,rfl⟩ := mem_copies.mp hf
    rcases h i with hi|hi
    · rw [hi]
      exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (S.first F i))).2
    rw [hi]
    exact S.nondiag F i
  obtain ⟨i,_,rfl⟩ := mem_copies.mp ha
  exact E.reserved i

/-- The plan with the chosen spokes. -/
def shifted (h : S.legal F) : Plan n m :=
  { P with
    G := S.altered F
    loopless := S.no_loop h
    connected := (S.preserves h).connected P.connected
    parts := fun j => by
      have r : Preserves (S.base + copies univ F +
          copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
          copies (Iio j) P.a + copies (Iio j) P.b) (before (S.altered F) P.a P.b j) := by
        apply preserves_of_sub
        intro e he
        change e ∈ S.base + copies univ F + copies univ E.edge + copies (Iio j) P.a +
          copies (Iio j) P.b
        rcases Multiset.mem_add.mp he with h1|hb'
        · rcases Multiset.mem_add.mp h1 with h2|ha
          · rcases Multiset.mem_add.mp h2 with h3|he'
            · exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
                (Multiset.mem_add.mpr (.inl h3)))))
            obtain ⟨i,_,rfl⟩ := mem_copies.mp he'
            exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl
              (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_univ _,rfl⟩))))))
          exact Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inr ha)))
        exact Multiset.mem_add.mpr (.inr hb')
      obtain ⟨u,w,cc⟩ := S.parts_legal F h j
      exact ⟨r.joined u,r.joined w,r.joined cc⟩ }

/-- The interleaved attachments of the shifted plan. -/
def tests (h : S.legal F) : Interleaved (S.shifted h) k where
  core := S.base + copies univ F
  edge := E.edge
  U := E.U
  A := E.A
  B := E.B
  S := E.S
  pos := E.pos
  mono := E.mono
  base := rfl
  joined := fun i => by
    have r : Preserves (S.base + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b)
        (S.base + copies univ F + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) :=
      preserves_of_sub fun e he => by
        simp only [Multiset.mem_add] at he ⊢
        tauto
    exact ⟨r.joined (S.local_join i).1,r.joined (S.local_join i).2⟩
  parts := fun j => S.parts_legal F h j
  link := E.link
  allow := E.allow

/-- **The parity choice**, with candidates depending on the earlier switches. -/
theorem choose (K₀ : Fin (m + k) → Label n) :
    ∃ F K R, ∃ h : S.legal F, P.swapped K R ∧ (S.tests h).OddTests K := by
  -- one choice vector over the merged order
  let sw (G : Fin (m + k) → Label n) : Fin k → Label n := fun i => G (S.order.symm (.inr i))
  let a (G : Fin (m + k) → Label n) (t : Fin (m + k)) : Label n :=
    Sum.elim P.a (S.near (sw G)) (S.order t)
  let b (G : Fin (m + k) → Label n) (t : Fin (m + k)) : Label n :=
    Sum.elim P.b (S.far (sw G)) (S.order t)
  let U (t : Fin (m + k)) := Sum.elim P.U E.U (S.order t)
  have causal : ∀ (G G' : Fin (m + k) → Label n) (t : Fin (m + k)),
      (∀ t', t < t' → G t' = G' t') → a G t = a G' t ∧ b G t = b G' t := by
    intro G G' t hG
    simp only [a,b]
    cases ht : S.order t with
    | inl j => exact ⟨rfl,rfl⟩
    | inr i =>
      have hi : S.order.symm (.inr i) = t := by rw [← ht,Equiv.symm_apply_apply]
      have c := S.causal (sw G) (sw G') i (fun j hj => hG _ (hi ▸ hj))
      exact ⟨by simpa using c.1,by simpa using c.2⟩
  have ha : ∀ G t, a G t ∈ cutEdges (U t) := by
    intro G t
    simp only [a,U]
    cases S.order t with
    | inl j => exact P.across j
    | inr i => exact S.first _ i
  have hb : ∀ G t, b G t ∉ cutEdges (U t) := by
    intro G t
    simp only [b,U]
    cases S.order t with
    | inl j => exact P.away j
    | inr i => exact S.second _ i
  have ho : ∀ G t t', t < t' → a G t ∉ cutEdges (U t') ∧ b G t ∉ cutEdges (U t') :=
    fun G t t' h => S.merged (sw G) t t' h
  obtain ⟨G,hG,hodd⟩ := choose_dep S.base a b U K₀ causal ha hb ho
  let K : Fin m → Label n := fun j => G (S.order.symm (.inl j))
  let R : Fin m → Label n := fun j => if G (S.order.symm (.inl j)) = P.a j then P.b j else P.a j
  let F := sw G
  have hF : S.legal F := by
    intro i
    have := hG (S.order.symm (.inr i))
    simpa [a,b,F,sw] using this
  have hs : P.swapped K R := by
    intro j
    have := hG (S.order.symm (.inl j))
    simp only [a,b,Equiv.apply_symm_apply,Sum.elim_inl] at this
    rcases this with h|h
    · exact .inl ⟨h,by simp [R,h]⟩
    · by_cases e : P.a j = P.b j
      · exact .inl ⟨h.trans e.symm,by simp [R,h,e]⟩
      · refine .inr ⟨h,?_⟩
        simp only [R,h]
        exact ite_eq_right_iff.mpr (fun h' => absurd h' (Ne.symm e))
  -- the copies over the merged order split into the ordinary part and the switch part
  have split : copies univ G = copies univ K + copies univ F := by
    unfold copies
    have e1 : (univ : Finset (Fin (m + k))).val.map G =
        ((univ : Finset (Fin m ⊕ Fin k)).val.map (fun w => G (S.order.symm w))) := by
      rw [← Multiset.map_univ_val_equiv S.order.symm,Multiset.map_map]
      rfl
    rw [e1]
    have e2 : (univ : Finset (Fin m ⊕ Fin k)).val =
        (univ : Finset (Fin m)).val.map Sum.inl + (univ : Finset (Fin k)).val.map Sum.inr := by
      rw [← Finset.univ_disjSum_univ]
      rfl
    rw [e2,Multiset.map_add,Multiset.map_map,Multiset.map_map]
    rfl
  refine ⟨F,K,R,hF,hs,?_,?_⟩
  · intro j
    change Odd (crossings (P.U j) (S.base + copies univ F + copies univ K))
    have := hodd (S.order.symm (.inl j))
    simp only [U,Equiv.apply_symm_apply,Sum.elim_inl,split] at this
    rw [add_right_comm]
    rwa [← add_assoc] at this
  · intro i
    change Odd (crossings (E.U i) (S.base + copies univ F + copies univ K))
    have := hodd (S.order.symm (.inr i))
    simp only [U,Equiv.apply_symm_apply,Sum.elim_inr,split] at this
    rw [add_right_comm]
    rwa [← add_assoc] at this

def ceiling (d : Vec n) (F : Fin k → Label n) (i : Fin k) :=
  max (d (S.near F i)) (d (S.far F i))

def change (d x : Vec n) (F : Fin k → Label n) (i : Fin k) :=
  E.benefit x d i + d (S.old i) - S.ceiling d F i

theorem price (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    ∃ F, S.legal F ∧ TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, S.change d x F i) := by
  obtain ⟨F,K,R,h,hs,ho⟩ := S.choose (fun t => Sum.elim P.a S.old (S.order t))
  obtain ⟨v,w,hw,ht⟩ := (S.tests h).tour hn hc hx d hd (K:=K) (R:=R) hs ho
  have upper : (∑ i, d (F i)) ≤ ∑ i, S.ceiling d F i := by
    apply sum_le_sum
    intro i _
    rcases h i with a|a
    · rw [a]; exact le_max_left _ _
    rw [a]; exact le_max_right _ _
  refine ⟨F,h,v,w,hw,ht.trans ?_⟩
  change cost d (S.altered F + copies univ P.a + copies univ P.b) + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        (∑ i, E.benefit x d i) ≤ _
  rw [full,E.base,S.start]
  simp only [altered,change,cost_add,cost_copies,sum_sub_distrib,sum_add_distrib]
  linarith only [upper]

variable {d : Vec n} {i : Fin k} {h u s : ℝ}

def excessRise (i : Fin k) (x : Vec n) :=
  cutSum x (E.B i) - cutSum x (S.piece i)

/-- The switch payment (S3), with the candidate prices bounded for every choice. -/
structure Scheduled (i : Fin k) (x d : Vec n) (u h s : ℝ) : Prop where
  test : E.U i = E.A i
  split : S.piece i = E.A i ∪ E.B i
  separate : Disjoint (E.A i) (E.B i)
  allowed : E.S i = betweenEdges (E.A i) (E.B i)
  bad : E.forbidden x i ≤ 0.790
  excess : cutSum x (E.A i) ≤ 2.283
  width : h ≤ 0.07204
  lower : 0 ≤ s
  upper : s ≤ h
  price : 0 < u
  low : u ≤ d (E.edge i)
  repair : d (E.edge i) ≤ u*(1+h)
  old_price : u ≤ d (S.old i)
  near_price : ∀ F, d (S.near F i) ≤ u*(1+s)
  far_price : ∀ F, d (S.far F i) ≤ u*(1+s)

theorem rise (g : S.Scheduled i x d u h s) :
    S.excessRise i x = cutSum x (E.A i) - 2*E.forbidden x i := by
  have sub : betweenEdges (E.A i) (E.B i) ⊆ cutEdges (E.A i) := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp g.separate.symm hb⟩)
  rw [excessRise,g.split,forbidden,g.test,g.allowed,sum_sdiff_eq_sub sub,
    sum_betweenEdges x g.separate]
  have eq := cutSum_add_cutSum_of_disjoint x g.separate
  unfold cutSum at eq ⊢
  linarith only [eq]

theorem reward (hx : x ∈ subtourLP n) (g : S.Scheduled i x d u h s) (F : Fin k → Label n) :
    u*(h/2*S.excessRise i x + (2-0.734)*(h-s)/0.734) ≤ S.change d x F i := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x i := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : S.ceiling d F i ≤ u*(1+s) := max_le (g.near_price F) (g.far_price F)
  have budget : h/2*S.excessRise i x + (2-0.734)*(h-s)/0.734 ≤
      1 - (1+h)*E.forbidden x i - s := by
    rw [S.rise g]
    have h0 := g.lower.trans g.upper
    have he := mul_le_mul_of_nonneg_left g.excess h0
    have eq : 1 - (1+h)*E.forbidden x i - s -
        (h/2*(cutSum x (E.A i)-2*E.forbidden x i)+(2-0.734)*(h-s)/0.734) =
        1-E.forbidden x i - (h*cutSum x (E.A i))/2 - (633/367)*h + (266/367)*s := by ring
    apply sub_nonneg.mp
    rw [eq]
    linarith only [g.bad,g.width,g.lower,he]
  unfold change benefit
  linarith only [mul_le_mul_of_nonneg_left budget hu.le,hr,g.low,g.old_price,cap]

/-- **The scheduled tour** with candidates chosen after the earlier switches; the same
bound as `SwitchesI.scheduled_tour`. -/
theorem scheduled_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.Scheduled i x d (u i) (h i) (s i)) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, u i*(h i/2*S.excessRise i x + (2-0.734)*(h i-s i)/0.734)) := by
  obtain ⟨F,-,v,w,hw,ht⟩ := S.price hn hc hx d hd
  exact ⟨v,w,hw,ht.trans (sub_le_sub_left (sum_le_sum fun i _ => S.reward hx (g i) F) _)⟩

end SwitchesD
end Reservations.Incidence.Plan.Interleaved

namespace Reservations.Incidence.Plan.Interleaved.SwitchesI
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

/-- Switches with fixed candidates are switches set up after the earlier choices: the
exchange cycle closes through the piece and the branch. -/
def toD (S : SwitchesI E) : SwitchesD E where
  base := S.base
  old := S.old
  near := fun _ => S.near
  far := fun _ => S.far
  piece := S.piece
  start := S.start
  local_join := S.local_join
  order := S.order
  causal := fun _ _ _ _ => ⟨rfl,rfl⟩
  first := fun _ => S.first
  second := fun _ => S.second
  nondiag := fun _ => S.nondiag
  merged := fun _ => S.merged
  cycle := fun F hF i u v hold => by
    obtain ⟨pj,bj⟩ := S.together F hF i
    let M := S.base + copies univ E.edge + copies univ P.a + copies univ P.b +
      copies (Iio i) F + copies (Ioi i) S.old
    have r : Preserves M (M + copies {i} F) :=
      preserves_of_sub fun e he => Multiset.mem_add.mpr (.inl he)
    have pj' := r.joined pj
    have bj' := r.joined bj
    obtain ⟨p,hp,q,hq,hpq⟩ := S.original i
    have hf : Links (S.piece i) (S.branch i) (F i) :=
      (hF i).elim (fun eq => eq.symm ▸ S.red i) (fun eq => eq.symm ▸ S.blue i)
    obtain ⟨p',hp',q',hq',hf'⟩ := hf
    have edge : (support (M + copies {i} F)).Reachable p' q' := by
      by_cases e : p' = q'
      · rw [e]
      · refine SimpleGraph.Adj.reachable ?_
        refine ⟨?_,e⟩
        change s(p',q') ∈ M + copies {i} F
        rw [← hf']
        exact Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨i,mem_singleton_self i,rfl⟩))
    have pq : (support (M + copies {i} F)).Reachable p q :=
      ((pj' p hp p' hp').trans edge).trans (bj' q' hq' q hq)
    rw [hold] at hpq
    rcases Sym2.eq_iff.mp hpq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact pq
    · exact pq.symm
  parts_legal := S.parts_legal

end Reservations.Incidence.Plan.Interleaved.SwitchesI
