import Reservations.SwitchesDependent

/-!
# The exchanges of §11, made one after another

In §11 the scheduled pieces are processed in order. At piece `i` the current spoke
forest (after the exchanges at the earlier pieces) determines both the tree spoke that
is replaced and its two candidates: the branch that offers two contacts, and with it
the replaced spoke, may change with the earlier choices (`scratchF/switch_order.py`).
So `SwitchesD`, whose replaced spokes are fixed, cannot model the procedure faithfully.

Here the procedure is a function `step` of the current core: `step M i` is the triple
(replaced spoke, near candidate, far candidate) at piece `i` when the core is `M`. The
core after the first `t` exchanges is `seqCur E step F t`, for a choice vector `F`.

* `exchange_preserves`: one exchange, whose candidate reconnects the two ends of the
  replaced spoke in the current graph, preserves every cut test. This is the exchange
  cycle of the paper. `final_preserves` chains the exchanges.
* `reconnect_of_branch`: a candidate from the piece to the branch of the replaced spoke
  (the part of the current graph reached from its far end) reconnects it.
* `final_cost`: the final core costs the initial one, less the replaced spokes, plus the
  chosen candidates.
* `seq_choose`: with the ordinary links fixed first, choosing each candidate at its turn
  by the parity at its contact (Draft lines 4320–4323: the one at `v` exactly when the count
  there, without the replaced spoke, is even) makes every switch test odd, because later
  exchanges do not touch earlier contacts.
-/
noncomputable section
namespace Reservations.Incidence.Plan.Interleaved
open Finset TSPGap RecursiveTSP.Pricing
set_option maxHeartbeats 2400000
variable {n m k : ℕ} {P : Plan n m} {E : Interleaved P k}

/-- **One exchange.** If the candidate `e` reconnects the two ends of the replaced edge `o`
in `M` without `o`, then the exchanged graph preserves every cut test of `M`. -/
theorem exchange_preserves {M : Edges n} {o e : Label n} (ho : o ∈ M)
    (hr : ∀ u v, o = s(u,v) → ∃ a b, e = s(a,b) ∧
      (support (M.erase o)).Reachable u a ∧ (support (M.erase o)).Reachable v b) :
    Preserves M (e ::ₘ M.erase o) := by
  intro A hn f hf
  by_cases hfo : f = o
  · subst hfo
    induction hf' : f using Sym2.ind with
    | _ u v =>
      obtain ⟨a,b,he,hu,hv⟩ := hr u v hf'
      have r : Preserves (M.erase f) (e ::ₘ M.erase f) :=
        preserves_of_sub fun g hg => Multiset.mem_cons_of_mem hg
      have ab : (support (e ::ₘ M.erase f)).Reachable a b := by
        by_cases hab : a = b
        · rw [hab]
        · refine SimpleGraph.Adj.reachable ⟨?_,hab⟩
          change s(a,b) ∈ e ::ₘ M.erase f
          rw [← he]
          exact Multiset.mem_cons_self _ _
      exact not_cut_of_reach hn (((r.reach hu).trans ab).trans (r.reach hv).symm)
  · exact hn f (Multiset.mem_cons_of_mem ((Multiset.mem_erase_of_ne hfo).mpr hf))

/-- A candidate from the piece of the replaced spoke to its branch reconnects it. -/
theorem reconnect_of_branch {M : Edges n} {Kp : Finset (Fin n)} (hK : Joined M Kp)
    {u v a b : Fin n} (hu : u ∈ Kp) (ha : a ∈ Kp) (hb : (support M).Reachable v b) :
    (support M).Reachable u a ∧ (support M).Reachable v b :=
  ⟨hK u hu a ha,hb⟩

/-- **The exchange in branch form.** If the replaced spoke `s(p,q)` leaves the piece at
`p`, the piece is joined in the current graph, and the candidate `s(a,b)` leaves the piece
at `a` and ends at `b` in the branch of the replaced spoke (reached from `q` in the current
graph without it), then the candidate reconnects the replaced spoke. This is the form in
which the paper chooses its candidates. -/
theorem reconnect_of_piece {M : Edges n} {Kp : Finset (Fin n)} (hK : Joined M Kp)
    {o e : Label n} {p q a b : Fin n} (ho : o = s(p,q)) (hp : p ∈ Kp) (he : e = s(a,b))
    (ha : a ∈ Kp) (hb : (support M).Reachable q b) :
    ∀ u v, o = s(u,v) → ∃ a' b', e = s(a',b') ∧
      (support M).Reachable u a' ∧ (support M).Reachable v b' := by
  intro u v huv
  rw [ho] at huv
  rcases Sym2.eq_iff.mp huv with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,b,he,hK _ hp _ ha,hb⟩
  · exact ⟨b,a,he.trans (Sym2.eq_swap),hb,hK _ hp _ ha⟩

variable (E)

/-- The core after the first `t` exchanges, for the choice vector `F`. -/
def seqCur (step : Edges n → Fin k → Label n × Label n × Label n) (F : Fin k → Label n) :
    ℕ → Edges n
  | 0 => E.core
  | t+1 => if h : t < k then
      F ⟨t,h⟩ ::ₘ (seqCur step F t).erase (step (seqCur step F t) ⟨t,h⟩).1
    else seqCur step F t

def seqOld (step : Edges n → Fin k → Label n × Label n × Label n) (F : Fin k → Label n)
    (i : Fin k) := (step (seqCur E step F i.val) i).1
def seqNear (step : Edges n → Fin k → Label n × Label n × Label n) (F : Fin k → Label n)
    (i : Fin k) := (step (seqCur E step F i.val) i).2.1
def seqFar (step : Edges n → Fin k → Label n × Label n × Label n) (F : Fin k → Label n)
    (i : Fin k) := (step (seqCur E step F i.val) i).2.2

variable {E}

theorem seqCur_succ (step : Edges n → Fin k → Label n × Label n × Label n)
    (F : Fin k → Label n) (i : Fin k) :
    seqCur E step F (i.val+1) = F i ::ₘ (seqCur E step F i.val).erase (seqOld E step F i) := by
  simp only [seqCur,i.isLt,↓reduceDIte,seqOld]

theorem seqCur_stop (step : Edges n → Fin k → Label n × Label n × Label n)
    (F : Fin k → Label n) {t : ℕ} (ht : k ≤ t) :
    seqCur E step F (t+1) = seqCur E step F t := by
  simp only [seqCur,show ¬ t < k by omega,↓reduceDIte]

/-- The core after `t` exchanges depends only on the choices at the first `t` pieces. -/
theorem seqCur_congr (step : Edges n → Fin k → Label n × Label n × Label n)
    {F F' : Fin k → Label n} : ∀ t, (∀ j : Fin k, j.val < t → F j = F' j) →
      seqCur E step F t = seqCur E step F' t
  | 0, _ => rfl
  | t+1, h => by
    have ih := seqCur_congr step t (fun j hj => h j (by omega))
    by_cases ht : t < k
    · simp only [seqCur,ht,↓reduceDIte]
      rw [ih,h ⟨t,ht⟩ (by simp)]
    · simp only [seqCur,ht,↓reduceDIte]
      exact ih

variable (E)

/-- The attachments and ordinary links, which the exchanges never touch. -/
def fixedLinks : Edges n := copies univ E.edge + copies univ P.a + copies univ P.b

/-- Each choice is one of the two candidates at its turn. -/
def seqLegal (step : Edges n → Fin k → Label n × Label n × Label n) (F : Fin k → Label n) :
    Prop := ∀ i, F i = seqNear E step F i ∨ F i = seqFar E step F i

variable {E}

theorem crossings_add (S : Finset (Fin n)) (M N : Edges n) :
    crossings S (M + N) = crossings S M + crossings S N := by
  unfold crossings
  rw [Multiset.filter_add,Multiset.card_add]

theorem crossings_erase (S : Finset (Fin n)) {M : Edges n} {o : Label n} (ho : o ∈ M) :
    crossings S M = (if o ∈ cutEdges S then 1 else 0) + crossings S (M.erase o) := by
  conv_lhs => rw [← Multiset.cons_erase ho]
  exact crossings_cons' S _ o

/-- **The exchanges of §11**, made one after another. -/
structure SwitchesSeq (E : Interleaved P k) where
  step : Edges n → Fin k → Label n × Label n × Label n
  mem : ∀ F, seqLegal E step F → ∀ i, seqOld E step F i ∈ seqCur E step F i.val
  reconnect : ∀ F, seqLegal E step F → ∀ i u v, seqOld E step F i = s(u,v) →
    ∃ a b, F i = s(a,b) ∧
      (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable u a ∧
      (support ((seqCur E step F i.val).erase (seqOld E step F i) + fixedLinks E)).Reachable v b
  first : ∀ F i, seqNear E step F i ∈ cutEdges (E.U i)
  second : ∀ F i, seqFar E step F i ∉ cutEdges (E.U i)
  nondiag : ∀ F i, ¬(seqFar E step F i).IsDiag
  later : ∀ F (i j : Fin k), j < i → seqOld E step F i ∉ cutEdges (E.U j) ∧
    seqNear E step F i ∉ cutEdges (E.U j) ∧ seqFar E step F i ∉ cutEdges (E.U j)
  ordinary : ∀ F (i : Fin k) (j : Fin m), seqOld E step F i ∉ cutEdges (P.U j) ∧
    seqNear E step F i ∉ cutEdges (P.U j) ∧ seqFar E step F i ∉ cutEdges (P.U j)

namespace SwitchesSeq
variable (S : SwitchesSeq E)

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

variable (K : Fin m → Label n)

/-- The choice at piece `i` when the earlier choices are `G`: the near candidate exactly
when the count at its contact, without the replaced spoke, is even (Draft lines 4320–4323). -/
def pick (G : Fin k → Label n) (i : Fin k) : Label n :=
  if Even (crossings (E.U i) ((seqCur E S.step G i.val).erase (seqOld E S.step G i) +
      copies univ K)) then seqNear E S.step G i else seqFar E S.step G i

/-- The choices, made one after another. -/
def build : ℕ → (Fin k → Label n)
  | 0 => fun i => (S.step E.core i).1
  | t+1 => if h : t < k then Function.update (build t) ⟨t,h⟩ (S.pick K (build t) ⟨t,h⟩)
    else build t

theorem build_stable (t : ℕ) : ∀ d (j : Fin k), j.val < t → S.build K (t+d) j = S.build K t j
  | 0, _, _ => rfl
  | d+1, j, hj => by
    have ih := build_stable t d j hj
    rw [← add_assoc]
    by_cases h : t + d < k
    · simp only [build,h,↓reduceDIte]
      rw [Function.update_of_ne (show j ≠ ⟨t+d,h⟩ from fun e => by
        rw [e] at hj
        simp at hj),ih]
    · simp only [build,h,↓reduceDIte]
      exact ih

theorem build_at (i : Fin k) : S.build K (i.val+1) i = S.pick K (S.build K i.val) i := by
  simp only [build,i.isLt,↓reduceDIte]
  exact Function.update_self _ _ _

theorem build_final (i : Fin k) : S.build K k i = S.pick K (S.build K i.val) i := by
  have h := build_stable S K (i.val+1) (k - (i.val+1)) i (by omega)
  rw [show i.val + 1 + (k - (i.val+1)) = k by omega] at h
  rw [h,build_at]

theorem build_below (i j : Fin k) (hj : j.val < i.val) : S.build K k j = S.build K i.val j := by
  rw [build_final,← build_at]
  have h := build_stable S K (j.val+1) (i.val - (j.val+1)) j (by omega)
  rw [show j.val + 1 + (i.val - (j.val+1)) = i.val by omega] at h
  exact h.symm

theorem cur_build (i : Fin k) :
    seqCur E S.step (S.build K k) i.val = seqCur E S.step (S.build K i.val) i.val :=
  seqCur_congr S.step i.val fun j hj => S.build_below K i j hj

/-- **The parity choice, one exchange after another.** With the ordinary links `K` fixed
first, the choices made in order are legal and make every switch test odd in the final
core. -/
theorem seq_choose :
    seqLegal E S.step (S.build K k) ∧
      ∀ i, Odd (crossings (E.U i) (seqCur E S.step (S.build K k) k + copies univ K)) := by
  set F := S.build K k with hFdef
  have old_eq (i : Fin k) : seqOld E S.step F i = seqOld E S.step (S.build K i.val) i := by
    simp only [seqOld,hFdef,cur_build]
  have near_eq (i : Fin k) : seqNear E S.step F i = seqNear E S.step (S.build K i.val) i := by
    simp only [seqNear,hFdef,cur_build]
  have far_eq (i : Fin k) : seqFar E S.step F i = seqFar E S.step (S.build K i.val) i := by
    simp only [seqFar,hFdef,cur_build]
  have legal : seqLegal E S.step F := by
    intro i
    rw [hFdef,build_final,near_eq,far_eq,pick]
    split_ifs
    · exact .inl rfl
    · exact .inr rfl
  refine ⟨legal,fun i => ?_⟩
  -- the later exchanges do not touch the contact of `i`
  have keep : ∀ d, i.val + 1 + d ≤ k →
      crossings (E.U i) (seqCur E S.step F (i.val+1+d) + copies univ K) =
        crossings (E.U i) (seqCur E S.step F (i.val+1) + copies univ K) := by
    intro d
    induction d with
    | zero => intro _; rfl
    | succ d ih =>
      intro hd
      let j : Fin k := ⟨i.val+1+d,by omega⟩
      have hji : i < j := by
        change i.val < i.val+1+d
        omega
      have hj : j.val = i.val+1+d := rfl
      rw [← ih (by omega),show i.val + 1 + (d+1) = j.val + 1 by omega,seqCur_succ,
        Multiset.cons_add,crossings_cons',← Multiset.erase_add_left_pos _ (S.mem F legal j),
        crossings_erase (E.U i) (Multiset.mem_add.mpr (.inl (S.mem F legal j)))
          (M := seqCur E S.step F j.val + copies univ K),
        hj]
      obtain ⟨lo,ln,lf⟩ := S.later F j i hji
      have hfj : F j ∉ cutEdges (E.U i) := by
        rcases legal j with e|e <;> rw [e]
        · exact ln
        · exact lf
      simp only [hfj,lo,↓reduceIte,zero_add]
  have h := keep (k - (i.val+1)) (by omega)
  rw [show i.val + 1 + (k - (i.val+1)) = k by omega] at h
  rw [h,seqCur_succ,Multiset.cons_add,crossings_cons']
  have hF : F i = S.pick K (S.build K i.val) i := by rw [hFdef,build_final]
  have hcur : (seqCur E S.step F i.val).erase (seqOld E S.step F i) + copies univ K =
      (seqCur E S.step (S.build K i.val) i.val).erase (seqOld E S.step (S.build K i.val) i) +
        copies univ K := by
    rw [old_eq,hFdef,cur_build]
  rw [hcur,hF,pick]
  by_cases he : Even (crossings (E.U i) ((seqCur E S.step (S.build K i.val) i.val).erase
      (seqOld E S.step (S.build K i.val) i) + copies univ K))
  · simp only [he,↓reduceIte,S.first _ i]
    rcases he with ⟨r,hr⟩
    exact ⟨r,by omega⟩
  · simp only [he,↓reduceIte,S.second _ i,zero_add]
    exact Nat.not_even_iff_odd.mp he

variable {S}

/-- The exchanges do not change the ordinary counts. -/
theorem ord_crossings {F : Fin k → Label n} (hF : seqLegal E S.step F) (j : Fin m) :
    ∀ t, crossings (P.U j) (seqCur E S.step F t) = crossings (P.U j) E.core
  | 0 => rfl
  | t+1 => by
    by_cases ht : t < k
    · let i : Fin k := ⟨t,ht⟩
      have hi : i.val = t := rfl
      have ho := S.mem F hF i
      obtain ⟨lo,ln,lf⟩ := S.ordinary F i j
      have hfi : F i ∉ cutEdges (P.U j) := by
        rcases hF i with e|e <;> rw [e]
        · exact ln
        · exact lf
      rw [← hi,seqCur_succ,crossings_cons',← ord_crossings hF j i.val,
        crossings_erase (P.U j) ho]
      simp only [hfi,lo,↓reduceIte]
    · rw [seqCur_stop S.step F (by omega)]
      exact ord_crossings hF j t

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
      ∑ i, (E.benefit x d i + d (seqOld E S.step F i) - d (F i))) := by
  obtain ⟨K,R,hKR,hodd⟩ := choose_pairs E.core P.a P.b P.U P.across P.away P.earlier univ
  have hs : P.swapped K R := fun i => hKR i (mem_univ _)
  obtain ⟨legal,hsw⟩ := S.seq_choose K
  set F := S.build K k with hFdef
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
  have ho : T.OddTests K := by
    constructor
    · intro j
      change Odd (crossings (P.U j) (seqCur E S.step F k + copies univ K))
      rw [crossings_add,ord_crossings legal j k,← crossings_add]
      exact hodd j (mem_univ _)
    · intro i
      exact hsw i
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
  have eB : (∑ i, T.benefit x d i) = ∑ i, E.benefit x d i := rfl
  have eS : (∑ i, both (Q.rate x i) (d (Q.alt i)) (d (Q.a i)) (d (Q.b i))) =
      ∑ i, both (P.rate x i) (d (P.alt i)) (d (P.a i)) (d (P.b i)) := rfl
  have eC : (∑ i, (E.benefit x d i + d (seqOld E S.step F i) - d (F i))) =
      (∑ i, E.benefit x d i) + (∑ i, d (seqOld E S.step F i)) - ∑ i, d (F i) := by
    rw [sum_sub_distrib,sum_add_distrib]
  rw [eQ,eB,eS,eC,eP]
  linarith only [hcost]

variable {d : Vec n} {i : Fin k} {h u s : ℝ}

/-- The switch payment (S3) for exchanges made one after another: the price conditions
hold for every legal choice vector. -/
structure SeqScheduled (i : Fin k) (x d : Vec n) (u h s : ℝ) : Prop where
  test : E.U i = E.A i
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
  old_price : ∀ F, seqLegal E S.step F → u ≤ d (seqOld E S.step F i)
  near_price : ∀ F, d (seqNear E S.step F i) ≤ u*(1+s)
  far_price : ∀ F, d (seqFar E S.step F i) ≤ u*(1+s)

/-- The rise of the excess at piece `i`: `K ∖ v` against `K = v ∪ (K ∖ v)`. -/
def seqRise (i : Fin k) (x : Vec n) := cutSum x (E.B i) - cutSum x (E.A i ∪ E.B i)

theorem seq_rise (g : S.SeqScheduled i x d u h s) :
    seqRise (E := E) i x = cutSum x (E.A i) - 2*E.forbidden x i := by
  have sub : betweenEdges (E.A i) (E.B i) ⊆ cutEdges (E.A i) := by
    intro e he
    obtain ⟨a,ha,b,hb,rfl⟩ := (mem_filter.mp he).2
    exact mem_cutEdges_pair.mpr (.inl ⟨ha,disjoint_left.mp g.separate.symm hb⟩)
  rw [seqRise,forbidden,g.test,g.allowed,sum_sdiff_eq_sub sub,sum_betweenEdges x g.separate]
  have eq := cutSum_add_cutSum_of_disjoint x g.separate
  unfold cutSum at eq ⊢
  linarith only [eq]

theorem seq_reward (hx : x ∈ subtourLP n) (g : S.SeqScheduled i x d u h s)
    {F : Fin k → Label n} (hF : seqLegal E S.step F) :
    u*(h/2*seqRise (E := E) i x + (2-0.734)*(h-s)/0.734) ≤
      E.benefit x d i + d (seqOld E S.step F i) - d (F i) := by
  have hu := g.price
  have b : 0 ≤ E.forbidden x i := sum_nonneg fun e _ => hx.1 _
  have hr := mul_le_mul_of_nonneg_right g.repair b
  have cap : d (F i) ≤ u*(1+s) := by
    rcases hF i with e|e <;> rw [e]
    · exact g.near_price F
    · exact g.far_price F
  have budget : h/2*seqRise (E := E) i x + (2-0.734)*(h-s)/0.734 ≤
      1 - (1+h)*E.forbidden x i - s := by
    rw [S.seq_rise g]
    have h0 := g.lower.trans g.upper
    have he := mul_le_mul_of_nonneg_left g.excess h0
    have eq : 1 - (1+h)*E.forbidden x i - s -
        (h/2*(cutSum x (E.A i)-2*E.forbidden x i)+(2-0.734)*(h-s)/0.734) =
        1-E.forbidden x i - (h*cutSum x (E.A i))/2 - (633/367)*h + (266/367)*s := by ring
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
      ∑ i, u i*(h i/2*seqRise (E := E) i x + (2-0.734)*(h i-s i)/0.734)) := by
  obtain ⟨F,hF,v,w,hw,ht⟩ := S.seq_tour hn hc hx d hd hjoin hparts
  exact ⟨v,w,hw,ht.trans (sub_le_sub_left (sum_le_sum fun i _ => S.seq_reward hx (g i) hF) _)⟩

end SwitchesSeq
end Reservations.Incidence.Plan.Interleaved
