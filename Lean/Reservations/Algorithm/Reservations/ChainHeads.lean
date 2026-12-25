import Reservations.CloudFlexFirst
import Reservations.SitePools
import Reservations.RemovalMap
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The paper's designated heads: the largest-share chain

The paper descends from each side of a paid link along a chain of cells: a discarded cell passes
the direction's mass on to its child carrying the largest share, and the chain stops at the first
retained cell `A*` (head:chain). Here the chain runs through the band family `ofBands`
(`Family.chainNext`, `Family.chainSeq`, `Family.chain`), stopping at the first member satisfying
`keep`.

* `Family.chain_keep`, `Family.chain_le`, `Family.chain_between`: the chain ends at a kept member
  inside its start, and every member strictly between is discarded.
* `Family.chain_eq_of_keep`: the first kept cell met by the chain is its end; so a direction whose
  chain reaches a retained wall `D` has `A* = D`.
* `starNode_cand`: `A*` is a child of the owner inside the side, so the comparisons
  `paper_loss_le`/`paper_vol_ge` apply to it.
* `chainHeads`, `chainHeads_spec`: heads following the chain satisfy `HeadSpec`;
  `chainPaid_head_star`: in a direction carrying mass the designated head is `A*` itself.
* `chainPool`: the pool from these heads, for any admissible portion function.
  `chain_vol_eq`: its volume in each paid direction is the mass that survives the chain,
  `massIn (A*)`; `chain_carried`: every portion from `A*` into the opposite side is carried.
* `paper_loss_le_chain`: with the common portions, the pool of `paperHeads` loses at most what the
  chain pool loses, which is the paper's `C_r + L` for that direction (`chain_loss_eq`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} (L : Family n) (keep : Finset (Fin n) → Prop) (w : Finset (Fin n) → ℝ)

/-- One step of the largest-share chain: a kept member stays; a discarded member passes to a child
of largest weight. -/
def chainNext (p : L.Node) : L.Node :=
  if keep p.val then p
  else if hc : (L.children p).Nonempty then
    (L.firstMax w hc)
  else p

/-- The cells of the chain from `p`; constant from the first kept cell on. -/
def chainSeq (p : L.Node) (k : ℕ) : L.Node := (L.chainNext keep w)^[k] p

/-- The end of the chain from `p`: its first kept cell. -/
def chain (p : L.Node) : L.Node := L.chainSeq keep w p p.val.card

variable {L keep w}

theorem chainNext_keep {p : L.Node} (hk : keep p.val) : L.chainNext keep w p = p := by
  unfold chainNext
  rw [ite_eq_left hk]

theorem children_nonempty_of (hsingle : ∀ v, keep {v}) {p : L.Node} (hk : ¬ keep p.val) :
    (L.children p).Nonempty := by
  obtain ⟨v,hv⟩ := L.ne _ p.2
  have hs : p.val ≠ {v} := fun e => hk (by rw [e]; exact hsingle v)
  obtain ⟨q,hq,_⟩ := L.point_child hv hs
  exact ⟨q,hq⟩

theorem chainNext_spec (hsingle : ∀ v, keep {v}) {p : L.Node} (hk : ¬ keep p.val) :
    L.chainNext keep w p ∈ L.children p ∧
      ∀ q ∈ L.children p, w q.val ≤ w (L.chainNext keep w p).val := by
  have hc := children_nonempty_of (L := L) hsingle hk
  have e : L.chainNext keep w p =
      (L.firstMax w hc) := by
    unfold chainNext
    rw [ite_eq_right hk,dite_eq_left hc]
  rw [e]
  exact (L.firstMax_spec w hc)

theorem chainNext_le (hsingle : ∀ v, keep {v}) (p : L.Node) : L.chainNext keep w p ≤ p := by
  by_cases hk : keep p.val
  · rw [chainNext_keep hk]
  · exact ((L.mem_children.mp (chainNext_spec (w := w) hsingle hk).1).1).le

theorem chainSeq_zero (p : L.Node) : L.chainSeq keep w p 0 = p := rfl

theorem chainSeq_succ (p : L.Node) (k : ℕ) :
    L.chainSeq keep w p (k+1) = L.chainNext keep w (L.chainSeq keep w p k) :=
  Function.iterate_succ_apply' _ _ _

theorem chainSeq_le (hsingle : ∀ v, keep {v}) (p : L.Node) (k : ℕ) :
    L.chainSeq keep w p k ≤ p := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [chainSeq_succ]
    exact (chainNext_le hsingle _).trans ih

/-- Every member strictly between a cell of the chain and its start is discarded. -/
theorem chainSeq_between (hsingle : ∀ v, keep {v}) (p : L.Node) (k : ℕ) :
    ∀ r : L.Node, L.chainSeq keep w p k < r → r ≤ p → ¬ keep r.val := by
  induction k with
  | zero =>
    intro r h1 h2
    exact absurd (lt_of_lt_of_le h1 h2) (lt_irrefl _)
  | succ k ih =>
    intro r h1 h2
    rw [chainSeq_succ] at h1
    by_cases hk : keep (L.chainSeq keep w p k).val
    · rw [chainNext_keep hk] at h1
      exact ih r h1 h2
    · obtain ⟨hch,_⟩ := chainNext_spec (w := w) hsingle hk
      obtain ⟨hlt,hmax⟩ := L.mem_children.mp hch
      rcases L.laminar _ r.2 _ (L.chainSeq keep w p k).2 with h|h|h
      · rcases (L.le_iff.mpr h).eq_or_lt with e|lt
        · rw [e]
          exact hk
        · exact absurd lt (hmax r h1)
      · rcases (L.le_iff.mpr h).eq_or_lt with e|lt
        · rw [← e]
          exact hk
        · exact ih r lt h2
      · exfalso
        obtain ⟨v,hv⟩ := L.ne _ (L.chainNext keep w (L.chainSeq keep w p k)).2
        exact disjoint_left.mp h ((L.lt_iff.mp h1).1 hv) ((L.lt_iff.mp hlt).1 hv)

theorem chainSeq_keep_or (hsingle : ∀ v, keep {v}) (p : L.Node) (k : ℕ) :
    keep (L.chainSeq keep w p k).val ∨ (L.chainSeq keep w p k).val.card + k ≤ p.val.card := by
  induction k with
  | zero => exact .inr (by rw [chainSeq_zero]; omega)
  | succ k ih =>
    rw [chainSeq_succ]
    by_cases hk : keep (L.chainSeq keep w p k).val
    · left
      rw [chainNext_keep hk]
      exact hk
    · rcases ih with h|h
      · exact absurd h hk
      · right
        have hlt := (L.mem_children.mp (chainNext_spec (w := w) hsingle hk).1).1
        have := card_lt_card (L.lt_iff.mp hlt)
        omega

theorem chain_keep (hsingle : ∀ v, keep {v}) (p : L.Node) : keep (L.chain keep w p).val := by
  rcases chainSeq_keep_or (w := w) hsingle p p.val.card with h|h
  · exact h
  · exfalso
    have hpos : 0 < (L.chainSeq keep w p p.val.card).val.card :=
      card_pos.mpr (L.ne _ (L.chainSeq keep w p p.val.card).2)
    omega

theorem chain_le (hsingle : ∀ v, keep {v}) (p : L.Node) : L.chain keep w p ≤ p :=
  chainSeq_le hsingle p _

theorem chain_between (hsingle : ∀ v, keep {v}) (p : L.Node) :
    ∀ r : L.Node, L.chain keep w p < r → r ≤ p → ¬ keep r.val :=
  chainSeq_between hsingle p _

theorem chainSeq_stable {p : L.Node} {k : ℕ} (hk : keep (L.chainSeq keep w p k).val) (m : ℕ) :
    L.chainSeq keep w p (k + m) = L.chainSeq keep w p k := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [← add_assoc,chainSeq_succ,ih,chainNext_keep hk]

/-- The first kept cell met by the chain is its end. -/
theorem chain_eq_of_keep (hsingle : ∀ v, keep {v}) {p : L.Node} {k : ℕ}
    (hk : keep (L.chainSeq keep w p k).val) : L.chain keep w p = L.chainSeq keep w p k := by
  unfold chain
  rcases le_total k p.val.card with h|h
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    rw [hm]
    exact chainSeq_stable hk m
  · obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le h
    have hc : keep (L.chainSeq keep w p p.val.card).val := chain_keep hsingle p
    rw [hm,chainSeq_stable hc m]

/-- Positive weight is passed down the chain, when a discarded member of positive weight always
has a child of positive weight. -/
theorem chainSeq_pos (hsingle : ∀ v, keep {v})
    (hw : ∀ q : L.Node, ¬ keep q.val → 0 < w q.val → ∃ r ∈ L.children q, 0 < w r.val)
    {p : L.Node} (hp : 0 < w p.val) (k : ℕ) : 0 < w (L.chainSeq keep w p k).val := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [chainSeq_succ]
    by_cases hk : keep (L.chainSeq keep w p k).val
    · rw [chainNext_keep hk]
      exact ih
    · obtain ⟨r,hr,hpos⟩ := hw _ hk ih
      exact hpos.trans_le ((chainNext_spec (w := w) hsingle hk).2 r hr)

theorem chain_pos (hsingle : ∀ v, keep {v})
    (hw : ∀ q : L.Node, ¬ keep q.val → 0 < w q.val → ∃ r ∈ L.children q, 0 < w r.val)
    {p : L.Node} (hp : 0 < w p.val) : 0 < w (L.chain keep w p).val :=
  chainSeq_pos hsingle hw hp _

end Family

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

section Star
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

theorem sideOf_mem (A : Adjacency d) (b : Bool) : sideOf A b ∈ (ofBands d hn).sets := by
  cases b
  · exact (mem_ofBands d hn).mpr (.inl ⟨_,(A.parent.mem_children.mp A.left).1⟩)
  · exact (mem_ofBands d hn).mpr (.inl ⟨_,(A.parent.mem_children.mp A.right).1⟩)

/-- Side `b` of an adjacency, as a member of the band family. -/
def sideNode (A : Adjacency d) (b : Bool) : (ofBands d hn).Node := ⟨sideOf A b,sideOf_mem hn A b⟩

/-- Children removed by the canonical pair schedule. -/
def omittedChildren (d : Bands c x) : Finset (Piece n) :=
  if h : x ∈ subtourLP n then (Bands.Schedules.provided d h).removals else ∅

/-- Follow the greatest positive remaining share. When none remains,
choose a positive removed share if one exists, to witness the head
by a label of its own adjacency. -/
def guide (d : Bands c x) (m : Piece n → ℝ) (U : Piece n) : ℝ :=
  if 0 < m U then if U ∈ omittedChildren d then 1 else 1 + m U else 0

theorem guide_pos (m : Piece n → ℝ) (U : Piece n) :
    0 < guide d m U ↔ 0 < m U := by
  unfold guide
  split_ifs <;> constructor <;> intro <;> linarith

/-- The paper's designated cell `A*` of direction `b`: the end of the largest-share chain from the
side, the weight of a cell being the mass of the direction landing in it. -/
def starOf (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) : (ofBands d hn).Node :=
  (ofBands d hn).chain keep (guide d (massIn A f root b)) (sideNode hn A b)

include hsingle in
theorem starOf_keep (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    keep (starOf hn (keep := keep) A f root b).val :=
  Family.chain_keep hsingle _

include hsingle in
theorem starOf_sub (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (starOf hn (keep := keep) A f root b).val ⊆ sideOf A b :=
  Family.chain_le (w := guide d (massIn A f root b)) hsingle (sideNode hn A b)

/-- `A*` as a retained member. -/
def starNode (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (Ret d hn keep htop hsingle).Node :=
  ⟨(starOf hn (keep := keep) A f root b).val,
    (Family.mem_restrict _).mpr ⟨(starOf hn (keep := keep) A f root b).2,
      starOf_keep hn (hsingle := hsingle) A f root b⟩⟩

/-- **`A*` is a candidate head**: a child of the owner inside the side. So `paper_vol_ge` and
`paper_loss_le` apply to it. -/
theorem starNode_cand (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈ cands hn A b := by
  refine maximal_cand hn A b _ (starOf_sub hn (hsingle := hsingle) A f root b) fun F h1 h2 => ?_
  by_contra hne
  have hF := (Family.mem_restrict _).mp F.2
  let F' : (ofBands d hn).Node := ⟨F.val,hF.1⟩
  have hle : starOf hn (keep := keep) A f root b ≤ F' := h1
  have hlt : starOf hn (keep := keep) A f root b < F' := by
    refine lt_of_le_of_ne hle fun e => hne ?_
    exact Subtype.ext (congrArg Subtype.val e).symm
  exact Family.chain_between (w := guide d (massIn A f root b)) hsingle (sideNode hn A b) F' hlt
    h2 hF.2

theorem massIn_mono (A : Adjacency d) {f : Label n → ℝ} (fnn : ∀ e, 0 ≤ f e) (root : Fin n)
    (b : Bool) {E E' : Finset (Fin n)} (h : E ⊆ E') : massIn A f root b E ≤ massIn A f root b E' :=
  sum_le_sum fun e _ => by
    by_cases h1 : ∃ u ∈ E, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e
    · obtain ⟨u,hu,rest⟩ := h1
      rw [ite_eq_left ⟨u,hu,rest⟩,ite_eq_left ⟨u,h hu,rest⟩]
    · rw [ite_eq_right h1]
      split_ifs
      · exact fnn e
      · exact le_rfl

include hsingle in
/-- A discarded member carrying mass has a child carrying mass. -/
theorem massIn_split (A : Adjacency d) {f : Label n → ℝ} (fnn : ∀ e, 0 ≤ f e) (root : Fin n)
    (b : Bool) (q : (ofBands d hn).Node) (hk : ¬ keep q.val)
    (hpos : 0 < massIn A f root b q.val) :
    ∃ r ∈ (ofBands d hn).children q, 0 < massIn A f root b r.val := by
  have : ∃ e, (∃ u ∈ q.val, ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e) ∧ 0 < f e := by
    by_contra hcon
    push Not at hcon
    have : massIn A f root b q.val ≤ 0 := Finset.sum_nonpos fun e _ => by
      split_ifs with h
      · exact hcon e h
      · exact le_rfl
    linarith
  obtain ⟨e,⟨u,hu,v,hv,hur,hvr,he⟩,hfe⟩ := this
  have hs : q.val ≠ {u} := fun h => hk (by rw [h]; exact hsingle u)
  obtain ⟨r,hr,hur'⟩ := (ofBands d hn).point_child hu hs
  refine ⟨r,hr,?_⟩
  have hterm : (if (∃ u' ∈ r.val, ∃ v' ∈ sideOf A (!b), u' ≠ root ∧ v' ≠ root ∧ s(u',v') = e)
      then f e else 0) = f e := ite_eq_left ⟨u,hur',v,hv,hur,hvr,he⟩
  have hle : (if (∃ u' ∈ r.val, ∃ v' ∈ sideOf A (!b), u' ≠ root ∧ v' ≠ root ∧ s(u',v') = e)
      then f e else 0) ≤ massIn A f root b r.val := by
    unfold massIn
    exact Finset.single_le_sum (f := fun e => if (∃ u' ∈ r.val, ∃ v' ∈ sideOf A (!b),
      u' ≠ root ∧ v' ≠ root ∧ s(u',v') = e) then f e else 0)
      (fun e _ => by
        split_ifs
        · exact fnn e
        · exact le_rfl) (mem_univ e)
  linarith

include hsingle in
/-- Mass at the side is passed down to `A*`. -/
theorem starOf_pos (A : Adjacency d) {f : Label n → ℝ} (fnn : ∀ e, 0 ≤ f e) (root : Fin n)
    (b : Bool) (hpos : 0 < massIn A f root b (sideOf A b)) :
    0 < massIn A f root b (starOf hn (keep := keep) A f root b).val := by
  apply (guide_pos (d:=d) (massIn A f root b) _).mp
  apply Family.chain_pos (w:=guide d (massIn A f root b)) hsingle _ ((guide_pos _ _).mpr hpos)
  intro q hk hq
  obtain ⟨v,hv,p⟩ := massIn_split hn (hsingle:=hsingle) A fnn root b q hk ((guide_pos _ _).mp hq)
  exact ⟨v,hv,(guide_pos _ _).mpr p⟩

include hsingle in
/-- **The chain reaches a retained wall.** If the `k`-th cell of the chain from side `b` is
retained, it is `A*`. -/
theorem starOf_eq_of_keep (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) {k : ℕ}
    (hk : keep ((ofBands d hn).chainSeq keep (guide d (massIn A f root b)) (sideNode hn A b) k).val) :
    starOf hn (keep := keep) A f root b =
      (ofBands d hn).chainSeq keep (guide d (massIn A f root b)) (sideNode hn A b) k :=
  Family.chain_eq_of_keep hsingle hk

/-- The head city of direction `b`: a city of `A*` when the direction carries mass; the end of the
cheapest label otherwise (the paper's fixed label for empty directions). -/
def chainCity (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) : Fin n :=
  if 0 < massIn A f root b (sideOf A b) then
    ((Ret d hn keep htop hsingle).ne _
      (starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).2).choose
  else if b then (least_ends d A).choose.2 else (least_ends d A).choose.1

theorem chainCity_cases (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (0 < massIn A f root b (sideOf A b) ∧
      chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
        (starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val) ∨
    (¬ 0 < massIn A f root b (sideOf A b) ∧
      chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b =
        if b then (least_ends d A).choose.2 else (least_ends d A).choose.1) := by
  by_cases h : 0 < massIn A f root b (sideOf A b)
  · refine .inl ⟨h,?_⟩
    unfold chainCity
    rw [ite_eq_left h]
    exact ((Ret d hn keep htop hsingle).ne _
      (starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).2).choose_spec
  · refine .inr ⟨h,?_⟩
    unfold chainCity
    rw [ite_eq_right h]

theorem chainCity_mem (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈ sideOf A b := by
  rcases chainCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b with
    ⟨_,h⟩|⟨_,h⟩
  · exact starOf_sub hn (hsingle := hsingle) A f root b h
  · rw [h]
    cases b
    · exact (least_ends d A).choose_spec.1
    · exact (least_ends d A).choose_spec.2.1

/-- The chain heads of a paid adjacency, for portion function `f`. -/
def chainPaid (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) :
    Heads (Ret d hn keep htop hsingle) :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) A
    (chainCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false)
    (chainCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true)).choose

theorem chainPaid_spec (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) :
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side false = A.U ∧
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side true = A.V ∧
    chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false ∈
      ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head false).val ∧
    chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true ∈
      ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head true).val ∧
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).owner =
      ownerOf hn A :=
  (exists_heads_at d hn (keep := keep) (htop := htop) (hsingle := hsingle) A
    (chainCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root false)
    (chainCity_mem hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root true)).choose_spec

theorem chainPaid_side (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).side b =
      sideOf A b := by
  cases b
  · exact (chainPaid_spec hn A f root).1
  · exact (chainPaid_spec hn A f root).2.1

theorem chainPaid_city (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
      ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b).val := by
  cases b
  · exact (chainPaid_spec hn A f root).2.2.1
  · exact (chainPaid_spec hn A f root).2.2.2.1

/-- **The designated head is `A*`** in every direction carrying mass. -/
theorem chainPaid_head_star (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool)
    (pos : 0 < massIn A f root b (sideOf A b)) :
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b =
      starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b := by
  have hc := chainPaid_city hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b
  have hb : chainCity hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b ∈
      (starNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b).val := by
    rcases chainCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root b with
      ⟨_,h⟩|⟨h,_⟩
    · exact h
    · exact absurd pos h
  have c1 := (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).isChild b
  rw [(chainPaid_spec hn A f root).2.2.2.2] at c1
  have c2 := (mem_filter.mp (starNode_cand hn (keep := keep) (htop := htop) (hsingle := hsingle)
    A f root b)).1
  by_contra ne
  exact disjoint_left.mp ((Ret d hn keep htop hsingle).children_disjoint c1 c2 ne) hc hb

/-- In every direction the head is a candidate (a child of the owner inside the side). -/
theorem chainPaid_head_cand (A : Adjacency d) (f : Label n → ℝ) (root : Fin n) (b : Bool) :
    (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b ∈
      cands hn (keep := keep) (htop := htop) (hsingle := hsingle) A b := by
  refine mem_filter.mpr ⟨?_,?_⟩
  · have c1 := (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).isChild b
    rw [(chainPaid_spec hn A f root).2.2.2.2] at c1
    exact c1
  · have := (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).inside b
    rw [chainPaid_side] at this
    exact this

end Star

section Heads
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d)
variable (por : Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Label n → ℝ)

/-- The chain heads for all links of the full prescription, for any portion function. -/
def chainHeads (hT : IsKruskal (-c) T) (root : Fin n) :
    Fin (Fintype.card C.Edge + (zeroEdges c T).card) → Heads (Ret d hn keep htop hsingle) :=
  Fin.addCases
    (fun j => chainPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root)
    (fun k => freeHeads d hn hT k)

theorem chainHeads_paid (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge)) :
    chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
      (Fin.castAdd _ j) =
    chainPaid hn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root := by
  unfold chainHeads
  rw [Fin.addCases_left]

theorem chainHeads_free (hT : IsKruskal (-c) T) (root : Fin n) (k : Fin (zeroEdges c T).card) :
    chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
      (Fin.natAdd _ k) = freeHeads d hn hT k := by
  unfold chainHeads
  rw [Fin.addCases_right]

/-- The chain heads satisfy the threshold specification. -/
theorem chainHeads_spec (hT : IsKruskal (-c) T) (root : Fin n) :
    HeadSpec hn C (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
      root) where
  paid R e := by
    rw [chainHeads_paid,Equiv.symm_apply_apply]
    have h := chainPaid_spec hn (keep := keep) (htop := htop) (hsingle := hsingle) (C.adj R e)
      (clearAt (C.adj R e) root (por (Fin.castAdd _ (Fintype.equivFin C.Edge ⟨R,e⟩)))) root
    exact ⟨h.1,h.2.1,h.2.2.2.2⟩
  free k := by
    rw [chainHeads_free]
    exact ⟨(freeHeads_spec d hn hT k).1,(freeHeads_spec d hn hT k).2,freeHeads_owner d hn hT k⟩

variable {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- Completion labels for the chain heads, with any portion function whose positive labels are
nonnegative, allowed and low. -/
theorem chain_pick (hT : IsKruskal (-c) T) (root : Fin n) (pnn : ∀ i e, 0 ≤ por i e)
    (hlow : ∀ i e, 0 < por i e → e ∈ fullLabels d C (T := T) i ∧
      c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i)
    (dd : Dir (Fin (Fintype.card C.Edge + (zeroEdges c T).card))) :
    ∃ uv : Fin n × Fin n, s(uv.1,uv.2) ∈ fullLabels d C (T := T) dd.1 ∧
      uv.1 ∈ ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
        dd.1).head dd.2).val ∧
      uv.2 ∈ (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root
        dd.1).side (!dd.2) ∧
      Cover.p * twinCost c root s(uv.1.castSucc,uv.2.castSucc) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s dd.1 := by
  obtain ⟨i,b⟩ := dd
  induction i using Fin.addCases with
  | left j =>
    have hs := full_s_paid C L hc hK (T := T) j
    have eqL : fullLabels d C (T := T) (Fin.castAdd _ j) = (C.adj ((Fintype.equivFin C.Edge).symm j).1
        ((Fintype.equivFin C.Edge).symm j).2).labels := by
      unfold fullLabels
      rw [Fin.addCases_left]
    have hlow' := hlow (Fin.castAdd _ j)
    have pnn' := pnn (Fin.castAdd _ j)
    simp only
    rw [chainHeads_paid,eqL]
    rw [eqL] at hlow'
    generalize C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 = A
      at hs hlow' ⊢
    set g := por (Fin.castAdd _ j) with hg
    have fnn : ∀ e, 0 ≤ clearAt A root g e := fun e => by
      unfold clearAt
      split
      · exact le_rfl
      · exact pnn' e
    rcases chainCity_cases hn (keep := keep) (htop := htop) (hsingle := hsingle) A
      (clearAt A root g) root b with ⟨pos,_⟩|⟨npos,hcity⟩
    · have hstar := chainPaid_head_star hn (keep := keep) (htop := htop) (hsingle := hsingle) A
        (clearAt A root g) root b pos
      have spos := starOf_pos hn (keep := keep) (hsingle := hsingle) A fnn root b pos
      obtain ⟨e,hpred,hpos⟩ : ∃ e, (∃ u ∈ (starOf hn (keep := keep) A (clearAt A root g) root b).val,
          ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e) ∧ 0 < clearAt A root g e := by
        by_contra hcon
        push Not at hcon
        have : massIn A (clearAt A root g) root b
            (starOf hn (keep := keep) A (clearAt A root g) root b).val ≤ 0 :=
          Finset.sum_nonpos fun e _ => by
            split_ifs with h
            · exact hcon e h
            · exact le_rfl
        linarith
      obtain ⟨u,hu,v,hv,_,_,rfl⟩ := hpred
      have hgp : 0 < g s(u,v) := by
        unfold clearAt at hpos
        split at hpos
        · exact absurd hpos (lt_irrefl 0)
        · exact hpos
      have hus : u ∈ sideOf A b := starOf_sub hn (hsingle := hsingle) A _ root b hu
      have hne : u ≠ v := by
        intro h
        subst h
        cases b
        · exact disjoint_left.mp A.sep hus hv
        · exact disjoint_left.mp A.sep hv hus
      refine ⟨(u,v),(hlow' _ hgp).1,?_,?_,?_⟩
      · rw [hstar]
        exact hu
      · rw [chainPaid_side]
        exact hv
      · change Cover.p * twinCost c root s(u.castSucc,v.castSucc) ≤ _
        rw [twinCost_castSucc c root hne,J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlow' _ hgp).2.le (by norm_num [Cover.p])
    · have hne : (least_ends d A).choose.1 ≠ (least_ends d A).choose.2 := fun e =>
        disjoint_left.mp A.sep (least_ends d A).choose_spec.1 (e ▸ (least_ends d A).choose_spec.2.1)
      have cost : Cover.p * c A.least ≤ (Column.J:ℝ) * A.parent.price := by
        rw [J_eq,mul_assoc]
        exact mul_le_mul_of_nonneg_left A.range.2.le (by norm_num [Cover.p])
      have cost' := cost.trans (le_of_eq (congrArg (fun t => (Column.J:ℝ) * t) hs.symm))
      have city := chainPaid_city hn (keep := keep) (htop := htop) (hsingle := hsingle) A
        (clearAt A root g) root b
      rw [hcity] at city
      cases b
      · refine ⟨((least_ends d A).choose.1,(least_ends d A).choose.2),?_,city,?_,?_⟩
        · rw [← (least_ends d A).choose_spec.2.2]
          exact A.cheapest.1
        · rw [chainPaid_side]
          exact (least_ends d A).choose_spec.2.1
        · change Cover.p * twinCost c root s(((least_ends d A).choose.1).castSucc,
            ((least_ends d A).choose.2).castSucc) ≤ _
          rw [twinCost_castSucc c root hne,← (least_ends d A).choose_spec.2.2]
          exact cost'
      · refine ⟨((least_ends d A).choose.2,(least_ends d A).choose.1),?_,city,?_,?_⟩
        · rw [Sym2.eq_swap,← (least_ends d A).choose_spec.2.2]
          exact A.cheapest.1
        · rw [chainPaid_side]
          exact (least_ends d A).choose_spec.1
        · change Cover.p * twinCost c root s(((least_ends d A).choose.2).castSucc,
            ((least_ends d A).choose.1).castSucc) ≤ _
          rw [twinCost_castSucc c root (Ne.symm hne),Sym2.eq_swap,← (least_ends d A).choose_spec.2.2]
          exact cost'
  | right k =>
    have hs := full_s_free C L hc hK (T := T) k
    have eqL : fullLabels d C (T := T) (Fin.natAdd _ k) =
        {((zeroEdges c T).equivFin.symm k).val} := by
      unfold fullLabels
      rw [Fin.addCases_right]
    obtain ⟨s0,s1⟩ := freeHeads_spec d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k
    obtain ⟨hne,hz⟩ := zero_edge hT k
    have out : s(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2) = ((zeroEdges c T).equivFin.symm k).val :=
      Quot.out_eq _
    have inHead : ∀ bb : Bool, ∀ w, (freeHeads d hn (keep := keep) (htop := htop)
        (hsingle := hsingle) hT k).side bb = {w} →
        w ∈ ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).val := by
      intro bb w hw
      obtain ⟨y,hy⟩ := (Ret d hn keep htop hsingle).ne _
        ((freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).head bb).2
      have := (freeHeads d hn (keep := keep) (htop := htop) (hsingle := hsingle) hT k).inside bb hy
      rw [hw,mem_singleton] at this
      rw [this] at hy
      exact hy
    have cost0 : twinCost c root s((((zeroEdges c T).equivFin.symm k).val.out.1).castSucc,
        (((zeroEdges c T).equivFin.symm k).val.out.2).castSucc) = 0 := by
      rw [twinCost_castSucc c root hne]
      exact hz
    simp only
    rw [chainHeads_free,eqL]
    have zero : (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s
        (Fin.natAdd (Fintype.card C.Edge) k) = 0 := by
      rw [hs,mul_zero]
    cases b
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.1,
        ((zeroEdges c T).equivFin.symm k).val.out.2),?_,inHead false _ s0,?_,?_⟩
      · rw [out]
        exact mem_singleton_self _
      · simp only [Bool.not_false]
        rw [s1]
        exact mem_singleton_self _
      · rw [cost0,mul_zero]
        exact zero.symm.le
    · refine ⟨(((zeroEdges c T).equivFin.symm k).val.out.2,
        ((zeroEdges c T).equivFin.symm k).val.out.1),?_,inHead true _ s1,?_,?_⟩
      · rw [Sym2.eq_swap,out]
        exact mem_singleton_self _
      · simp only [Bool.not_true]
        rw [s0]
        exact mem_singleton_self _
      · rw [Sym2.eq_swap,twinCost_castSucc c root hne,hz,mul_zero]
        exact zero.symm.le

/-- The pool of the chain heads for any admissible portion function, with root clearing. -/
def chainPool (hT : IsKruskal (-c) T) (root : Fin n) (pnn : ∀ i e, 0 ≤ por i e)
    (pone : ∀ i, ∑ e, por i e ≤ 1) (pused : ∀ e, ∑ i, por i e ≤ x e)
    (hlow : ∀ i e, 0 < por i e → e ∈ fullLabels d C (T := T) i ∧
      c e < (Column.mu:ℝ) * ((C.fullPrescription T).links L hc hK).s i) :
    PrimaryFlow (offer root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      por hT root) (fullLabels d C (T := T))) x c ((C.fullPrescription T).links L hc hK).s :=
  poolOf (fullLabels d C (T := T))
    (rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      root por)
    (rootFree_nn pnn)
    (fun i => (sum_le_sum fun e _ => rootFree_le pnn i e).trans (pone i))
    (fun e => (sum_le_sum fun i _ => rootFree_le pnn i e).trans (pused e))
    (fun i e h => (hlow i e (rootFree_pos h).1).1)
    hx.1 (chain_pick hn C por L hc hK hT root pnn hlow)

theorem chainPool_cheap (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow) :
    ∀ l, 0 < (chainPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK
      hT root pnn pone pused hlow).weight l →
      Cover.p * twinCost c root s(l.2.1,l.2.2) ≤
        (Column.J:ℝ) * ((C.fullPrescription T).links L hc hK).s l.1.1 :=
  pool_cheap_of _ _ rfl fun i u v _ hpos => by
    rw [J_eq,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hlow i _ (rootFree_pos hpos).1).2.le
      (by norm_num [Cover.p])

/-- In each paid direction the chain pool carries exactly the mass landing in its designated
head. -/
theorem chain_vol_head (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    volume ((chainPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK hT root
      pnn pone pused hlow).a (Fin.castAdd _ j,b)) =
    massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root b
      ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle)
        (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          root (por (Fin.castAdd _ j))) root).head b).val := by
  have eqH := chainHeads_paid hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root j
  have hv := pool_volume_eq (root := root)
    (heads := chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
    (rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      root por) (Fin.castAdd _ j,b)
  change volume (poolFlow root (chainHeads hn (keep := keep) (htop := htop)
    (hsingle := hsingle) C por hT root) (rootFree (chainHeads hn (keep := keep) (htop := htop)
      (hsingle := hsingle) C por hT root) root por) (Fin.castAdd _ j,b)) = _
  rw [hv]
  set A := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 with hA
  set f := clearAt A root (por (Fin.castAdd _ j)) with hf
  have hrf : ∀ e, rootFree (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por
      hT root) root por (Fin.castAdd _ j) e = f e := by
    intro e
    unfold rootFree
    rw [eqH,(chainPaid_spec hn A f root).1,(chainPaid_spec hn A f root).2.1]
    rfl
  unfold massIn
  refine sum_congr rfl fun e _ => ?_
  have hiff : Carried root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por
      hT root) (Fin.castAdd _ j,b) e ↔
      ∃ u ∈ ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).head b).val,
        ∃ v ∈ sideOf A (!b), u ≠ root ∧ v ≠ root ∧ s(u,v) = e := by
    constructor
    · rintro ⟨u,v,⟨hu,hv,hur,hvr⟩,he⟩
      change u ∈ ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
        root (Fin.castAdd _ j)).head b).val at hu
      change v ∈ (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
        root (Fin.castAdd _ j)).side (!b) at hv
      rw [eqH] at hu hv
      rw [chainPaid_side] at hv
      exact ⟨u,hu,v,hv,hur,hvr,he⟩
    · rintro ⟨u,hu,v,hv,hur,hvr,he⟩
      refine ⟨u,v,⟨?_,?_,hur,hvr⟩,he⟩
      · change u ∈ ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
          root (Fin.castAdd _ j)).head b).val
        rw [eqH]
        exact hu
      · change v ∈ (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
          root (Fin.castAdd _ j)).side (!b)
        rw [eqH,chainPaid_side]
        exact hv
  by_cases h : Carried root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por
      hT root) (Fin.castAdd _ j,b) e
  · rw [ite_eq_left h,ite_eq_left (hiff.mp h),hrf e]
  · rw [ite_eq_right h,ite_eq_right (fun h' => h (hiff.mpr h'))]

/-- **The chain pool holds every surviving portion.** In each paid direction its volume is the
mass surviving the paper's chain, the mass landing in `A*`. -/
theorem chain_vol_eq (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) :
    volume ((chainPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK hT root
      pnn pone pused hlow).a (Fin.castAdd _ j,b)) =
    massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root b
      (starOf hn (keep := keep)
        (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          root (por (Fin.castAdd _ j))) root b).val := by
  rw [chain_vol_head hn C por L hc hK hT root pnn pone pused hlow j b]
  set A := C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2 with hA
  set f := clearAt A root (por (Fin.castAdd _ j)) with hf
  have fnn : ∀ e, 0 ≤ f e := fun e => by
    rw [hf]
    unfold clearAt
    split
    · exact le_rfl
    · exact pnn _ e
  by_cases pos : 0 < massIn A f root b (sideOf A b)
  · rw [chainPaid_head_star hn A f root b pos]
    rfl
  · have hside : massIn A f root b (sideOf A b) ≤ 0 := not_lt.mp pos
    have h1 : massIn A f root b ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle)
        A f root).head b).val = 0 := by
      have hsub : ((chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle)
          A f root).head b).val ⊆ sideOf A b := by
        have := (chainPaid hn (keep := keep) (htop := htop) (hsingle := hsingle) A f root).inside b
        rw [chainPaid_side] at this
        exact this
      exact le_antisymm ((massIn_mono A fnn root b hsub).trans hside) (massIn_nonneg A fnn root b _)
    have h2 : massIn A f root b (starOf hn (keep := keep) A f root b).val = 0 :=
      le_antisymm ((massIn_mono A fnn root b (starOf_sub hn (hsingle := hsingle) A f root b)).trans
        hside) (massIn_nonneg A fnn root b _)
    rw [h1,h2]

/-- Every portion from `A*` into the opposite side, avoiding the root, is carried by the chain pool
in a direction carrying mass. -/
theorem chain_carried (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge))
    (b : Bool)
    (pos : 0 < massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (por (Fin.castAdd _ j))) root b
      (sideOf (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2) b))
    {u v : Fin n}
    (hu : u ∈ (starOf hn (keep := keep)
        (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          root (por (Fin.castAdd _ j))) root b).val)
    (hv : v ∈ sideOf (C.adj ((Fintype.equivFin C.Edge).symm j).1
      ((Fintype.equivFin C.Edge).symm j).2) (!b))
    (hur : u ≠ root) (hvr : v ≠ root) :
    Carried root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root)
      (Fin.castAdd _ j,b) s(u,v) := by
  have eqH := chainHeads_paid hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT root j
  refine ⟨u,v,⟨?_,?_,hur,hvr⟩,rfl⟩
  · change u ∈ ((chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
      root (Fin.castAdd _ j)).head b).val
    rw [eqH,chainPaid_head_star hn _ _ root b pos]
    exact hu
  · change v ∈ (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C por hT
      root (Fin.castAdd _ j)).side (!b)
    rw [eqH,chainPaid_side]
    exact hv

/-- The loss of the chain pool in a paid direction is the loss of the paper's chain there: the
common mass minus the mass surviving to `A*` (zero on links cleared at the root). -/
theorem chain_loss_eq (hT : IsKruskal (-c) T) (root : Fin n) (pnn pone pused hlow)
    (j : Fin (Fintype.card C.Edge)) (b : Bool) (m : ℝ) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - volume ((chainPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C por L hc hK
          hT root pnn pone pused hlow).a (Fin.castAdd _ j,b))) =
      ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - massIn (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
          (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
            root (por (Fin.castAdd _ j))) root b
          (starOf hn (keep := keep)
            (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
            (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
              root (por (Fin.castAdd _ j))) root b).val) := by
  rw [chain_vol_eq hn C por L hc hK hT root pnn pone pused hlow j b]

end Heads

section Common
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}
variable (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx) (hc : IsMetric c)
  {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The chain pool with the common portions of the full prescription. -/
def chainPoolAt (hT : IsKruskal (-c) T) (root : Fin n) :
    PrimaryFlow (offer root (chainHeads hn (keep := keep) (htop := htop) (hsingle := hsingle) C
      (portionAt (T := T) C L hc hK) hT root) (fullLabels d C (T := T))) x c
      ((C.fullPrescription T).links L hc hK).s :=
  chainPool hn C (portionAt (T := T) C L hc hK) L hc hK hT root
    (fun _ e => ((C.fullPrescription T).links L hc hK).nn _ e)
    (fun i => (((C.fullPrescription T).links L hc hK).total (Fin.cast rfl i)).trans_le
      (min_le_left _ _))
    (fun e => (((C.fullPrescription T).links L hc hK).used e).trans (mass_le_self hx e))
    (portionAt_low C L hc hK)

/-- **`paper_loss_le` applies to `A*`.** In each paid direction the pool of `paperHeads` loses at
most what the chain pool loses, i.e. at most the paper's `C_r + L` contribution of that direction. -/
theorem paper_loss_le_chain (hT : IsKruskal (-c) T) (root : Fin n) (j : Fin (Fintype.card C.Edge))
    (b : Bool) (m : ℝ) :
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
          root).a (Fin.castAdd _ j,b))) ≤
      ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
        (m - volume ((chainPoolAt hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK
          hT root).a (Fin.castAdd _ j,b))) := by
  have h := paper_loss_le hn C L hc hK hT root j b
    (starNode hn (keep := keep) (htop := htop) (hsingle := hsingle)
      (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
      (clearAt (C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2)
        root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))) root b)
    (starNode_cand hn _ _ root b) m
  refine h.trans_eq ?_
  congr 2
  exact (chain_vol_eq hn C (portionAt (T := T) C L hc hK) L hc hK hT root _ _ _ _ j b).symm

end Common

section ChainFlows
open Purchase.Offer.Diagram Hierarchy Multi Wall Matrix
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- `Diagram.OnFlows` for the threshold diagram with the chain heads (the paper's `A*`) on the
initial retention, with the chain pool of the common portions. What remains is the signed input
and the scalar inequality. -/
theorem chainFlows {tab : Retention.Table} {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (est : (diagramWith hn root (fullLabels d C (T := T))
      (chainHeads_spec hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
        (portionAt (T := T) C L hc hK) hT root)
      hn2 hT hc).ProjAt c)
    (final : (Column.J:ℝ) * (chainPoolAt hn (keep := initKeep x root (Retention.eta z))
        (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
        root).loss ((C.fullPrescription T).links L hc hK).ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails (diagramWith hn root (fullLabels d C (T := T))
          (chainHeads_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
            (portionAt (T := T) C L hc hK) hT root)
          hn2 hT hc),
        tailUnitPos (diagramWith hn root (fullLabels d C (T := T))
          (chainHeads_spec hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C
            (portionAt (T := T) C L hc hK) hT root)
          hn2 hT hc)
          (chainPoolAt hn (keep := initKeep x root (Retention.eta z))
            (htop := initKeep_top x root _) (hsingle := initKeep_single x root _) C L hc hK hT
            root) U *
          PrimaryFlow.Program.volumeCap x root z U) ≤ (Column.J:ℝ) * tab.value z) :
    OnFlows ((C.fullPrescription T).links L hc hK) tab z := by
  refine OnFlows.of_prices hz (diagramWith hn root (fullLabels d C (T := T))
      (chainHeads_spec hn C (portionAt (T := T) C L hc hK) hT root) hn2 hT hc)
    (diagramWith_admissible hn root _ _ hn2 hT hc) (diagramWith_nested hn root _ _ hn2 hT hc)
    (C.full_count hn hc hT) (all_with hn root _ _ hn2 hT hc) (good_gen hn root L hc hK hT)
    (C.full_off L hc hT hK)
    (spanning_gen hn root _ L hc hK (chainHeads_spec hn C (portionAt (T := T) C L hc hK) hT root) hT)
    (chainPoolAt hn C L hc hK hT root) est (diagramWith_virtual hn root _ _ hn2 hT hc)
    (tailUnitPos _ _) (tailUnitPos_nonneg _ _)
    (tailUnitPos_price _ _ (chainPool_cheap hn C (portionAt (T := T) C L hc hK) L hc hK hT root
      _ _ _ _))
    (fun _ => 0) (fun _ => le_rfl) ?_ ?_
  · intro r one large
    exact absurd large (not_lt.mpr (initial_supply_with hn C hc hx hz root _ _ hn2 hT r one))
  · simp only [zero_mul,sum_const_zero,add_zero]
    exact final

end ChainFlows

end Reservations.Laminar
