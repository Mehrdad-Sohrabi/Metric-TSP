import Reservations.SpokeOrder

/-!
# Tour and scheduled bound with two independent orders

This adapts the connectivity, pricing and restoration arguments of
`SwitchesSequential` to the mixed-order parity theorem. The index i now
specifies a decision, and the reservation attached at restoration index
`S.atTest i` is used for that decision. Ordinary counts can change at
earlier switches.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2400000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

structure MixedSwitches (E : Interleaved P k) extends MixedOrder E where
  reconnect : ∀ F, seqLegal E step F → ∀ i u v, seqOld E step F i = s(u,v) →
    ∃ a b, F i = s(a,b) ∧
      (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable u a ∧
      (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable v b
  nondiag : ∀ F i, ¬(seqFar E step F i).IsDiag

namespace MixedSwitches
variable (S : MixedSwitches E)

/-- **The exchanges preserve every cut test**: the final core with all attachments and
ordinary links preserves the tests of the initial one. -/
theorem final_preserves {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    ∀ t, Preserves (E.core + fixedLinks E) (seqCur E S.step F t + fixedLinks E)
  | 0 => fun _ hn e he => hn e he
  | t+1 => by
    refine (final_preserves hF t).trans ?_
    by_cases ht : t < k
    · let i : Fin k := ⟨t,ht⟩
      have hi : i.val = t := rfl
      have ho := S.mem F hF i
      rw [hi] at ho
      have eq : seqCur E S.step F (t+1) + fixedLinks E =
          F i ::ₘ ((seqCur E S.step F t + fixedLinks E).erase (seqOld E S.step F i)) := by
        rw [← hi,seqCur_succ,Multiset.erase_add_left_pos _ (by rw [hi]; exact ho),
          Multiset.cons_add,hi]
      rw [eq]
      apply exchange_preserves (Multiset.mem_add.mpr (.inl ho))
      intro u v huv
      rw [Multiset.erase_add_left_pos _ ho]
      have := S.reconnect F hF i u v huv
      rwa [hi] at this
    · rw [seqCur_stop S.step F (by omega)]
      exact fun _ hn e he => hn e he

/-- **The cost of the exchanges.** -/
theorem final_cost (d : Vec n) {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    ∀ t, t ≤ k → cost d (seqCur E S.step F t) +
      ∑ i ∈ univ.filter (fun i : Fin k => i.val < t), d (seqOld E S.step F i) =
      cost d E.core + ∑ i ∈ univ.filter (fun i : Fin k => i.val < t), d (F i)
  | 0, _ => by simp [seqCur]
  | t+1, ht => by
    have ih := final_cost d hF t (by omega)
    let i : Fin k := ⟨t,by omega⟩
    have hi : i.val = t := rfl
    have ho := S.mem F hF i
    have split : univ.filter (fun j : Fin k => j.val < t+1) =
        insert i (univ.filter (fun j : Fin k => j.val < t)) := by
      ext j
      simp only [mem_filter,mem_univ,true_and,mem_insert,Fin.ext_iff,hi]
      omega
    have notin : i ∉ univ.filter (fun j : Fin k => j.val < t) := by
      simp [hi]
    have hc : cost d (seqCur E S.step F i.val) =
        d (seqOld E S.step F i) + cost d ((seqCur E S.step F i.val).erase (seqOld E S.step F i)) := by
      conv_lhs => rw [← Multiset.cons_erase ho]
      simp [cost]
    rw [split,sum_insert notin,sum_insert notin,← hi,seqCur_succ]
    rw [hi] at hc ⊢
    have hc' : cost d (F i ::ₘ (seqCur E S.step F t).erase (seqOld E S.step F i)) =
        d (F i) + cost d ((seqCur E S.step F t).erase (seqOld E S.step F i)) := by
      simp [cost]
    linarith only [ih,hc,hc']

variable {S}
/-- The cores after the exchanges have no loops. -/
theorem seq_loopless {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    ∀ t, ∀ e ∈ seqCur E S.step F t, ¬e.IsDiag
  | 0 => fun e he => E.loopless e he
  | t+1 => by
    by_cases ht : t < k
    · let i : Fin k := ⟨t,ht⟩
      have hi : i.val = t := rfl
      rw [← hi,seqCur_succ]
      intro e he
      rcases Multiset.mem_cons.mp he with rfl|he
      · rcases hF i with e'|e' <;> rw [e']
        · exact (mem_filter.mp (cutEdges_subset_edgeFinset'' _ (S.first F i))).2
        · exact S.nondiag F i
      · exact seq_loopless hF i.val e (Multiset.mem_of_mem_erase he)
    · rw [seqCur_stop S.step F (by omega)]
      exact seq_loopless hF t

variable (S)

/-- The plan after the exchanges, given that its ordinary parts stay joined. -/
def seqShifted {F : Fin k → Label n} (hF : seqLegal E S.step F)
    (parts : ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) : Plan n m :=
  { P with
    G := seqCur E S.step F k + copies univ E.edge
    loopless := fun e he => by
      rcases Multiset.mem_add.mp he with h|h
      · exact seq_loopless hF k e h
      obtain ⟨i,_,rfl⟩ := mem_copies.mp h
      exact E.reserved i
    connected := by
      have p := S.final_preserves hF k
      have e1 : P.G + copies univ P.a + copies univ P.b = E.core + fixedLinks E := by
        rw [E.base]
        simp only [fixedLinks,add_assoc]
      have e2 : seqCur E S.step F k + copies univ E.edge + copies univ P.a + copies univ P.b =
          seqCur E S.step F k + fixedLinks E := by
        simp only [fixedLinks,add_assoc]
      have c := P.connected
      change (support (seqCur E S.step F k + copies univ E.edge + copies univ P.a +
        copies univ P.b)).Connected
      rw [e2]
      rw [show P.G + copies univ P.a + copies univ P.b = E.core + fixedLinks E from e1] at c
      exact p.connected c
    parts := fun j => by
      have r : Preserves (seqCur E S.step F k +
          copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
          copies (Iio j) P.a + copies (Iio j) P.b)
          (before (seqCur E S.step F k + copies univ E.edge) P.a P.b j) := by
        apply preserves_of_sub
        intro e he
        change e ∈ seqCur E S.step F k + copies univ E.edge + copies (Iio j) P.a +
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
      obtain ⟨u,w,cc⟩ := parts j
      exact ⟨r.joined u,r.joined w,r.joined cc⟩ }

/-- **The reservation tour after the exchanges.** If the endpoint sets of the attachments
and the ordinary parts stay joined for every legal choice, the choices made one after
another give a tour whose cost is that of `Interleaved.tour` with each replaced spoke
traded for its candidate. -/
theorem seq_tour {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c) (hx : x ∈ subtourLP n)
    (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (hjoin : ∀ F, seqLegal E S.step F → ∀ i,
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i))
    (hparts : ∀ F, seqLegal E S.step F → ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) :
    ∃ F, seqLegal E S.step F ∧ TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, (E.benefit x d (S.atTest i) + d (seqOld E S.step F i) - d (F i))) := by
  obtain ⟨F,K,R,legal,hs,hodd,hsw⟩ := S.toMixedOrder.choose
  let Q := S.seqShifted legal (hparts F legal)
  let T : Interleaved Q k :=
    { core := seqCur E S.step F k
      edge := E.edge
      U := E.U
      A := E.A
      B := E.B
      S := E.S
      pos := E.pos
      mono := E.mono
      base := rfl
      joined := hjoin F legal
      parts := hparts F legal
      link := E.link
      allow := E.allow }
  have ho : T.OddTests K := ⟨hodd,hsw⟩
  obtain ⟨v,w,hw,ht⟩ := T.tour hn hc hx d hd (K := K) (R := R) hs ho
  refine ⟨F,legal,v,w,hw,ht.trans ?_⟩
  have hcost := S.final_cost d legal k le_rfl
  have hfilt : univ.filter (fun i : Fin k => i.val < k) = univ := by
    ext i
    simp
  rw [hfilt] at hcost
  have eQ : cost d Q.full = cost d (seqCur E S.step F k) + cost d (copies univ E.edge) +
      cost d (copies univ P.a) + cost d (copies univ P.b) := by
    change cost d (seqCur E S.step F k + copies univ E.edge + copies univ P.a +
      copies univ P.b) = _
    simp only [cost_add]
  have eP : cost d P.full = cost d E.core + cost d (copies univ E.edge) +
      cost d (copies univ P.a) + cost d (copies univ P.b) := by
    rw [full,E.base]
    simp only [cost_add]
  have eB : (∑ i, T.benefit x d i) = ∑ i, E.benefit x d (S.atTest i) :=
    (Equiv.sum_comp S.atTest (E.benefit x d)).symm
  have eS : (∑ i, both (Q.rate x i) (d (Q.alt i)) (d (Q.a i)) (d (Q.b i))) =
      ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)) := rfl
  have eC : (∑ i, (E.benefit x d (S.atTest i) + d (seqOld E S.step F i) - d (F i))) =
      (∑ i, E.benefit x d (S.atTest i)) + (∑ i, d (seqOld E S.step F i)) - ∑ i, d (F i) := by
    rw [sum_sub_distrib,sum_add_distrib]
  rw [eQ,eB,eS,eC,eP]
  linarith only [hcost]

variable {d : Vec n} {i : Fin k} {h u s : ℝ}

/-- The switch payment (S3) for exchanges made one after another: the price conditions
hold for every legal choice vector. -/
structure SeqScheduled (i : Fin k) (x d : Vec n) (u h s : ℝ) : Prop where
  test : E.U (S.atTest i) = E.A (S.atTest i)
  separate : Disjoint (E.A (S.atTest i)) (E.B (S.atTest i))
  allowed : E.S (S.atTest i) = betweenEdges (E.A (S.atTest i)) (E.B (S.atTest i))
  bad : E.forbidden x (S.atTest i) ≤ 0.790
  excess : cutSum x (E.A (S.atTest i)) ≤ 2.283
  width : h ≤ 0.07204
  lower : 0 ≤ s
  upper : s ≤ h
  price : 0 < u
  low : u ≤ d (E.edge (S.atTest i))
  repair : d (E.edge (S.atTest i)) ≤ u*(1+h)
  old_price : ∀ F, seqLegal E S.step F → u ≤ d (seqOld E S.step F i)
  near_price : ∀ F, d (seqNear E S.step F i) ≤ u*(1+s)
  far_price : ∀ F, d (seqFar E S.step F i) ≤ u*(1+s)

theorem seq_rise (g : S.SeqScheduled i x d u h s) :
    SwitchesSeq.seqRise (E := E) (S.atTest i) x = cutSum x (E.A (S.atTest i)) - 2*E.forbidden x (S.atTest i) := by
  have sub : betweenEdges (E.A (S.atTest i)) (E.B (S.atTest i)) ⊆ cutEdges (E.A (S.atTest i)) := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp g.separate.symm hb⟩)
  rw [SwitchesSeq.seqRise,forbidden,g.test,g.allowed,sum_sdiff_eq_sub sub,sum_betweenEdges x g.separate]
  have eq := cutSum_add_cutSum_of_disjoint x g.separate
  unfold cutSum at eq ⊢
  linarith only [eq]

theorem seq_reward (hx : x ∈ subtourLP n) (g : S.SeqScheduled i x d u h s)
    {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    u*(h/2*SwitchesSeq.seqRise (E := E) (S.atTest i) x + (2-0.734)*(h-s)/0.734) ≤
      E.benefit x d (S.atTest i) + d (seqOld E S.step F i) - d (F i) := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x (S.atTest i) := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : d (F i) ≤ u*(1+s) := by
    rcases hF i with e|e <;> rw [e]
    · exact g.near_price F
    · exact g.far_price F
  have budget : h/2*SwitchesSeq.seqRise (E := E) (S.atTest i) x + (2-0.734)*(h-s)/0.734 ≤
      1 - (1+h)*E.forbidden x (S.atTest i) - s := by
    rw [S.seq_rise g]
    have h0 := g.lower.trans g.upper
    have he := mul_le_mul_of_nonneg_left g.excess h0
    have eq : 1 - (1+h)*E.forbidden x (S.atTest i) - s -
        (h/2*(cutSum x (E.A (S.atTest i))-2*E.forbidden x (S.atTest i))+(2-0.734)*(h-s)/0.734) =
        1-E.forbidden x (S.atTest i) - (h*cutSum x (E.A (S.atTest i)))/2 - (633/367)*h + (266/367)*s := by ring
    apply sub_nonneg.mp
    rw [eq]
    linarith only [g.bad,g.width,g.lower,he]
  unfold benefit
  linarith only [mul_le_mul_of_nonneg_left budget hu.le,hr,g.low,g.old_price F hF,cap]

/-- **The scheduled tour of the sequential exchanges**, with the bound of
`SwitchesI.scheduled_tour`. -/
theorem seq_scheduled_tour {c x : Vec n} (hn : 3 ≤ n) (hc : IsMetric c)
    (hx : x ∈ subtourLP n) (d : Vec n) (hd : ∀ e, c e ≤ d e)
    (u h s : Fin k → ℝ) (g : ∀ i, S.SeqScheduled i x d (u i) (h i) (s i))
    (hjoin : ∀ F, seqLegal E S.step F → ∀ i,
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.A i) ∧
      Joined (seqCur E S.step F k + copies (Iio i) E.edge +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.a +
        copies (univ.filter fun j : Fin m => j.val < E.pos i) P.b) (E.B i))
    (hparts : ∀ F, seqLegal E S.step F → ∀ j : Fin m,
      let M := seqCur E S.step F k +
        copies (univ.filter fun i : Fin k => E.pos i ≤ j.val) E.edge +
        copies (Iio j) P.a + copies (Iio j) P.b
      Joined M (P.U j) ∧ Joined M (P.W j) ∧ Joined M (P.C j)) :
    TourAt c (cost d P.full + lpCost c x / 2 -
      (∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i))) -
      ∑ i, u i*(h i/2*SwitchesSeq.seqRise (E := E) (S.atTest i) x + (2-0.734)*(h i-s i)/0.734)) := by
  obtain ⟨F,hF,v,w,hw,ht⟩ := S.seq_tour hn hc hx d hd hjoin hparts
  exact ⟨v,w,hw,ht.trans (sub_le_sub_left (sum_le_sum fun i _ => S.seq_reward hx (g i) hF) _)⟩

end MixedSwitches
end Reservations.Incidence.Plan.Interleaved
