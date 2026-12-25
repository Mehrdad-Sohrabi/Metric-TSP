import Reservations.SwitchFunds
import Reservations.SwitchMerge

/-!
# Spoke switches with the ordinary parities in one merged order

`SwitchesMerged` is `Attachments.Switches` with the two order conditions
`earlier` and `ordinary` replaced by one merged order of the ordinary removals and
the switches (`order`, `merged`): the two links of each decision avoid the test
shores of all later decisions. This is what the schedule provides when the switches
of each level are placed after the removals of lower levels and before those of the
same and higher levels (see `SwitchMerge.lean`). The parity choice is re-proved with
`choose_merged`; the price of the spoke tree (`price`), the switch payment (S3)
(`Scheduled`, `reward`) and the scheduled tour (`scheduled_tour`) carry over with
the same statements as for `Switches`.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Attachments
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 1800000
variable {n m k : ℕ} {c x : Vec n} {P : Plan n m} {E : Attachments P k}

structure SwitchesMerged (E : Attachments P k) where
  base : Edges n
  old : Fin k → Label n
  near : Fin k → Label n
  far : Fin k → Label n
  piece : Fin k → Finset (Fin n)
  branch : Fin k → Finset (Fin n)
  start : E.core = base + copies univ old
  local_join : ∀ i, Joined (base + copies (Iio i) E.edge) (E.A i) ∧
    Joined (base + copies (Iio i) E.edge) (E.B i)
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
    let M := base + copies univ E.edge + copies (Iio i) F + copies (Ioi i) old
    Joined M (piece i) ∧ Joined M (branch i)

namespace SwitchesMerged
variable (S : SwitchesMerged E) {F : Fin k → Label n}

def legal (F : Fin k → Label n) := ∀ i, F i = S.near i ∨ F i = S.far i
def altered (F : Fin k → Label n) := S.base + copies univ F + copies univ E.edge

theorem old_avoids (h : S.legal F) {A : Finset (Fin n)}
    (miss : ∀ e ∈ S.altered F, e ∉ cutEdges A) (i : Fin k) : S.old i ∉ cutEdges A := by
  induction i using WellFoundedGT.induction with
  | ind i ih =>
    intro cross
    have mf (j) : F j ∉ cutEdges A :=
      miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr
        (.inr (mem_copies.mpr ⟨j,mem_univ _,rfl⟩)))))
    have mg : ∀ e ∈ S.base + copies univ E.edge + copies (Iio i) F + copies (Ioi i) S.old,
        e ∉ cutEdges A := by
      intro e he
      simp only [Multiset.mem_add,mem_copies] at he
      rcases he with ((hb|⟨j,hj,rfl⟩)|⟨j,_,rfl⟩)|⟨j,hj,rfl⟩
      · exact miss _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
      · exact miss _ (Multiset.mem_add.mpr (.inr (mem_copies.mpr ⟨j,hj,rfl⟩)))
      · exact mf j
      exact ih j (mem_Ioi.mp hj)
    have hf : Links (S.piece i) (S.branch i) (F i) :=
      (h i).elim (fun eq => eq.symm ▸ S.red i) (fun eq => eq.symm ▸ S.blue i)
    obtain ⟨p,b⟩ := S.together F h i
    exact mf i (same_cut p b mg (S.original i) hf cross)

theorem preserves (h : S.legal F) : Preserves P.G (S.altered F) := by
  intro A hn e he
  rw [E.base,S.start] at he
  simp only [Multiset.mem_add] at he
  rcases he with (hb|hf)|ha
  · exact hn _ (Multiset.mem_add.mpr (.inl (Multiset.mem_add.mpr (.inl hb))))
  · obtain ⟨i,_,rfl⟩ := mem_copies.mp hf
    exact S.old_avoids h hn i
  exact hn _ (Multiset.mem_add.mpr (.inr ha))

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

def shifted (h : S.legal F) := P.rewire (S.altered F) (S.preserves h) (S.no_loop h)

def tests (h : S.legal F) : Attachments (S.shifted h) k :=
  { E with
    core := S.base + copies univ F
    base := rfl
    joined := fun i => by
      have r : Preserves (S.base + copies (Iio i) E.edge)
          (S.base + copies univ F + copies (Iio i) E.edge) :=
        Preserves.add (fun _ hn e he => hn e (Multiset.mem_add.mpr (.inl he))) _
      exact ⟨r.joined (S.local_join i).1,r.joined (S.local_join i).2⟩ }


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

end SwitchesMerged
end Reservations.Incidence.Plan.Attachments
