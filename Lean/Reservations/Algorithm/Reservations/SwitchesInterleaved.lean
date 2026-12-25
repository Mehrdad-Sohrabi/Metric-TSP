import Reservations.SwitchesMerged
import Reservations.InterleavedAttachments

/-!
# Spoke switches over interleaved attachments

`SwitchesMerged` lives on `Attachments`, whose endpoint sets must be joined in the
core and the earlier attachments alone. At a scheduled piece the endpoint sets are a
contact child `v` and the rest `K ∖ v` of the piece. A final child that contains
removals of lower levels is joined only through the two links of those removals, so
the switches have to be restored after them. `SwitchesI` is `SwitchesMerged` on
`Plan.Interleaved` (worker C): the attachment of switch `i` is restored after the
ordinary removals `j` with `j < pos i`.

* `local_join`: the endpoint sets of switch `i` are joined in the base (the core
  without the replaceable spokes `old`), the earlier switches and both links of the
  ordinary removals before `pos i`.
* `parts_legal`: for every legal choice of the switched spokes, the three parts of
  ordinary removal `j` are joined in the altered core, the switches restored before
  it and both links of the earlier removals. This is the interleaved form of the
  statement that the exchanges preserve the final connected classes.
* `together`: as in `SwitchesMerged`, but the piece and the branch of each switch may be
  joined through the links of the ordinary removals as well. So the shifted plan is
  built directly (`shifted`), not by `Plan.rewire`: its cut tests are preserved at the
  level of the full graph (`preserves`), which is all its connectivity needs.

The other fields are those of `SwitchesMerged`. The parity choice (`choose`), the price
of the spoke tree (`price`), the switch payment (`Scheduled`, `reward`) and the
scheduled tour (`scheduled_tour`) carry over with the same statements, through
`Interleaved.tour`. Every `SwitchesMerged` gives a `SwitchesI` on the interleaved form
of its attachments with every switch placed first (`SwitchesMerged.toI`).
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Interleaved P k}

/-- Every edge of `M` is an edge of `N`. -/
theorem preserves_of_sub {M N : Edges n} (h : ∀ e ∈ M, e ∈ N) : Preserves M N :=
  fun _ hn e he => hn e (h e he)

/-- Switches decided in one merged order with the ordinary removals, restored after the
ordinary removals before their position. -/
structure SwitchesI (E : Interleaved P k) where
  base : Edges n
  old : Fin k → Label n
  near : Fin k → Label n
  far : Fin k → Label n
  piece : Fin k → Finset (Fin n)
  branch : Fin k → Finset (Fin n)
  start : E.core = base + copies univ old
  local_join : ∀ i,
    Joined (base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
    Joined (base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
      copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i)
  first : ∀ i, near i ∈ cutEdges (E.U i)
  second : ∀ i, far i ∉ cutEdges (E.U i)
  nondiag : ∀ i, ¬(far i).IsDiag
  order : Fin (m + k) ≃ Fin m ⊕ Fin k
  merged : ∀ t t', t < t' →
    Sum.elim P.a near (order t) ∉ cutEdges (Sum.elim P.U E.U (order t')) ∧
      Sum.elim P.b far (order t) ∉ cutEdges (Sum.elim P.U E.U (order t'))
  original : ∀ i, Links (piece i) (branch i) (old i)
  red : ∀ i, Links (piece i) (branch i) (near i)
  blue : ∀ i, Links (piece i) (branch i) (far i)
  together : ∀ (F : Fin k → Label n), (∀ j, F j = near j ∨ F j = far j) → ∀ i,
    let M := base + copies univ E.edge + copies univ P.a + copies univ P.b +
      copies (Iio i) F + copies (Ioi i) old
    Joined M (piece i) ∧ Joined M (branch i)
  parts_legal : ∀ (F : Fin k → Label n), (∀ j, F j = near j ∨ F j = far j) → ∀ j : Fin m,
    let M := base + copies univ F +
      copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
      copies (Iio j) P.a + copies (Iio j) P.b
    Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)

namespace SwitchesI
variable (S : SwitchesI E) {F : Fin k → Label n}

def legal (F : Fin k → Label n) := ∀ i, F i = S.near i ∨ F i = S.far i
def altered (F : Fin k → Label n) := S.base + copies univ F + copies univ E.edge

theorem old_avoids (h : S.legal F) {A : Finset (Fin n)}
    (miss : ∀ e ∈ S.altered F + copies univ P.a + copies univ P.b, e ∉ cutEdges A)
    (i : Fin k) : S.old i ∉ cutEdges A := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro cross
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
        copies (Iio i) F + copies (Ioi i) S.old, e ∉ cutEdges A := by
      intro e he
      rcases Multiset.mem_add.mp he with h1|h6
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
    have hf : Links (S.piece i) (S.branch i) (F i) :=
      (h i).elim (fun eq => eq.symm ▸ S.red i) (fun eq => eq.symm ▸ S.blue i)
    obtain ⟨p,b⟩ := S.together F h i
    exact mf i (Plan.Attachments.same_cut p b mg (S.original i) hf cross)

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
      exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (S.first i))).2
    rw [hi]
    exact S.nondiag i
  obtain ⟨i,_,rfl⟩ := mem_copies.mp ha
  exact E.reserved i

/-- The plan with the chosen spokes. Its parts are joined by `parts_legal`; it is connected
because the altered graph with all ordinary links preserves the cut tests of the full
graph. -/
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

/-- The interleaved attachments of the shifted plan: the core keeps the chosen spokes. -/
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

theorem choose :
    ∃ F K R, ∃ h : S.legal F, P.swapped K R ∧ (S.tests h).OddTests K := by
  have h₁ : ∀ t, Sum.elim P.a S.near (S.order t) ∈ cutEdges (Sum.elim P.U E.U (S.order t)) := by
    intro t
    cases S.order t with
    | inl i => exact P.across i
    | inr i => exact S.first i
  have h₂ : ∀ t, Sum.elim P.b S.far (S.order t) ∉ cutEdges (Sum.elim P.U E.U (S.order t)) := by
    intro t
    cases S.order t with
    | inl i => exact P.away i
    | inr i => exact S.second i
  obtain ⟨K,R,F,hs,hf,hp,he⟩ := choose_merged S.base P.a P.b P.U S.near S.far E.U S.order
    h₁ h₂ S.merged
  refine ⟨F,K,R,hf,hs,?_,?_⟩
  · intro i
    change Odd (crossings (P.U i) (S.base + copies univ F + copies univ K))
    rw [add_right_comm]
    exact hp i
  · intro i
    change Odd (crossings (E.U i) (S.base + copies univ F + copies univ K))
    rw [add_right_comm]
    exact he i

def ceiling (d : Vec n) (i : Fin k) := max (d (S.near i)) (d (S.far i))

def change (d x : Vec n) (i : Fin k) :=
  E.benefit x d i + d (S.old i) - S.ceiling d i

theorem price (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        ∑ i, S.change d x i) := by
  obtain ⟨F,K,R,h,hs,ho⟩ := S.choose
  obtain ⟨v,w,hw,ht⟩ := (S.tests h).tour hn hc hx d hd (K:=K) (R:=R) hs ho
  have upper : (∑ i, d (F i)) ≤ ∑ i, S.ceiling d i := by
    apply sum_le_sum
    intro i _
    rcases h i with a|a
    · rw [a]; exact le_max_left _ _
    rw [a]; exact le_max_right _ _
  refine ⟨v,w,hw,ht.trans ?_⟩
  change cost d (S.altered F + copies univ P.a + copies univ P.b) + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
        (∑ i, E.benefit x d i) ≤ _
  rw [full,E.base,S.start]
  simp only [altered,change,cost_add,cost_copies,sum_sub_distrib,sum_add_distrib]
  linarith only [upper]

variable {d : Vec n} {i : Fin k} {h u s : ℝ}

def excessRise (i : Fin k) (x : Vec n) :=
  cutSum x (E.B i) - cutSum x (S.piece i)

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
  near_price : d (S.near i) ≤ u*(1+s)
  far_price : d (S.far i) ≤ u*(1+s)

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

theorem reward (hx : x ∈ subtourLP n) (g : S.Scheduled i x d u h s) :
    u*(h/2*S.excessRise i x + (2-0.734)*(h-s)/0.734) ≤ S.change d x i := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x i := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : S.ceiling d i ≤ u*(1+s) := max_le g.near_price g.far_price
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

theorem scheduled_tour (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.Scheduled i x d (u i) (h i) (s i)) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, u i*(h i/2*S.excessRise i x + (2-0.734)*(h i-s i)/0.734)) := by
  obtain ⟨v,w,hw,ht⟩ := S.price hn hc hx d hd
  exact ⟨v,w,hw,ht.trans (sub_le_sub_left (sum_le_sum fun i _ => S.reward hx (g i)) _)⟩

end SwitchesI
end Reservations.Incidence.Plan.Interleaved

namespace Reservations.Incidence.Plan.Attachments.SwitchesMerged
open Finset TSPGap RecursiveTSP.Pricing
variable {n m k : ℕ} {P : Plan n m} {E : Attachments P k}

/-- Every `SwitchesMerged` is a `SwitchesI` on the interleaved form of its attachments,
with every switch restored before all ordinary removals. -/
def toI (S : SwitchesMerged E) : Interleaved.SwitchesI E.toInterleaved where
  base := S.base
  old := S.old
  near := S.near
  far := S.far
  piece := S.piece
  branch := S.branch
  start := S.start
  local_join := fun i => by
    have h : (univ.filter fun j : Fin m => j.val < (fun _ : Fin k => 0) i) = ∅ := by
      ext j
      simp
    change Joined (S.base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < (fun _ : Fin k => 0) i) P.a +
      copies (univ.filter fun j : Fin m => j.val < (fun _ : Fin k => 0) i) P.b) (E.A i) ∧
      Joined (S.base + copies (Iio i) E.edge +
      copies (univ.filter fun j : Fin m => j.val < (fun _ : Fin k => 0) i) P.a +
      copies (univ.filter fun j : Fin m => j.val < (fun _ : Fin k => 0) i) P.b) (E.B i)
    rw [h]
    simpa [copies] using S.local_join i
  first := S.first
  second := S.second
  nondiag := S.nondiag
  order := S.order
  merged := S.merged
  original := S.original
  red := S.red
  blue := S.blue
  together := fun F hF i => by
    obtain ⟨p,b⟩ := S.together F hF i
    have r : Preserves (S.base + copies univ E.edge + copies (Iio i) F + copies (Ioi i) S.old)
        (S.base + copies univ E.edge + copies univ P.a + copies univ P.b +
          copies (Iio i) F + copies (Ioi i) S.old) :=
      Interleaved.preserves_of_sub fun e he => by
        simp only [Multiset.mem_add] at he ⊢
        tauto
    exact ⟨r.joined p,r.joined b⟩
  parts_legal := fun F hF j => by
    have h : (univ.filter fun i : Fin k => (fun _ : Fin k => 0) i ≤ j.val) = univ := by
      ext i
      simp
    change
      let M := S.base + copies univ F +
        copies (univ.filter fun i : Fin k => (fun _ : Fin k => 0) i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)
    rw [h]
    have g : Preserves (before P.G P.a P.b j) (S.altered F + copies (Iio j) P.a +
        copies (Iio j) P.b) := ((S.preserves hF).add _).add _
    exact ⟨g.joined (P.parts j).1,g.joined (P.parts j).2.1,g.joined (P.parts j).2.2⟩

end Reservations.Incidence.Plan.Attachments.SwitchesMerged
