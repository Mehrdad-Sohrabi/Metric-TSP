import Reservations.ChainHeads
import Reservations.NeedSite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# The loss majorant `C_r + L` of the threshold need

The need of the purchases at threshold `z` (retention parameter `η = z/154`) contains the signed
loss of the pool. The paper bounds it by `C_r + L` (head:clear, head:chain): `C_r` is the mass
cleared on links with a side containing the root, `L` the mass lost in the two steps of
discarding as each direction descends its chain of discarded cells. Here this majorant is made
explicit and integrable.

* `Family.chain_mono`: the cells along a chain do not depend on the threshold, only where it
  stops does; retaining more cells stops it earlier, at a larger cell.
* `starW`, `starWNode_cand`: the end of the chain from a side for any weight is a candidate
  head, so `paper_loss_le` applies to it.
* `firstDrop`: the paper's weight, the live mass landing in a child, with removed children
  dropped first (head:chain, step 1); the chain then keeps a largest share among the remaining
  children (step 2).
* `chainLoss`: for each paid direction the original price times the common mass minus the
  mass reaching the end of the chain; `chainLoss_split` separates the cleared part `C_r` (both
  directions of links touching the root lose everything) from the discarding part `L`.
* `paperPool_loss_le_chainLoss`: the paper pool's loss is at most `chainLoss`.
* `chainLoss_anti`, `lossMajorant_integrable`: at the initial retention `chainLoss` is antitone
  in `z`, hence integrable on `[0,1]`.
* `paperNeedBound_chain`: `PaperNeedBound … X` with
  `X = ∫₀¹ chainLoss + ∑_U sigmaPos(U)·restoreBound(e(U))`, for any choice of weights, in
  particular the paper's (`paperNeedBound_firstDrop`).
-/
noncomputable section
namespace Reservations.Laminar
open Finset TSPGap RecursiveTSP Purchase Purchase.Offer Bands Grid Cover Twins
open scoped Classical
set_option maxHeartbeats 4000000

namespace Family
variable {n : ℕ} {L : Family n} {keep keep' : Finset (Fin n) → Prop} {w : Finset (Fin n) → ℝ}

theorem chainNext_congr {p : L.Node} (h1 : ¬ keep p.val) (h2 : ¬ keep' p.val) :
    L.chainNext keep w p = L.chainNext keep' w p := by
  unfold chainNext
  rw [ite_eq_right h1,ite_eq_right h2]

/-- Two chains from the same member under nested retentions agree until the larger retention
stops, and then the larger one has stopped at a cell containing the other. -/
theorem chainSeq_mono (hsingle : ∀ v, keep {v}) (hk : ∀ P, keep P → keep' P) (p : L.Node)
    (k : ℕ) : L.chainSeq keep w p k = L.chainSeq keep' w p k ∨
      (keep' (L.chainSeq keep' w p k).val ∧ L.chainSeq keep w p k ≤ L.chainSeq keep' w p k) := by
  induction k with
  | zero => exact .inl rfl
  | succ k ih =>
    rw [chainSeq_succ,chainSeq_succ]
    rcases ih with e|⟨hk',hle⟩
    · rw [e]
      by_cases h' : keep' (L.chainSeq keep' w p k).val
      · rw [chainNext_keep h']
        refine .inr ⟨h',?_⟩
        by_cases h : keep (L.chainSeq keep' w p k).val
        · rw [chainNext_keep h]
        · exact chainNext_le hsingle _
      · have h : ¬ keep (L.chainSeq keep' w p k).val := fun h => h' (hk _ h)
        exact .inl (chainNext_congr h h')
    · rw [chainNext_keep hk']
      exact .inr ⟨hk',(chainNext_le hsingle _).trans hle⟩

/-- **Retaining more cells stops the chain at a larger cell.** -/
theorem chain_mono (hsingle : ∀ v, keep {v}) (hk : ∀ P, keep P → keep' P) (p : L.Node) :
    L.chain keep w p ≤ L.chain keep' w p := by
  unfold chain
  rcases chainSeq_mono (w := w) hsingle hk p p.val.card with e|⟨_,hle⟩
  · rw [e]
  · exact hle

end Family

variable {n : ℕ} {c x : Vec n} {d : Bands c x} {T : Finset (Label n)}

section Star
variable (hn : 0 < n) {keep : Finset (Fin n) → Prop} {htop : keep univ} {hsingle : ∀ v, keep {v}}

/-- The end of the chain from side `b` of an adjacency, for a weight `w` on cells. -/
def starW (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) : (ofBands d hn).Node :=
  (ofBands d hn).chain keep w (sideNode hn A b)

include hsingle in
theorem starW_keep (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) :
    keep (starW hn (keep := keep) A w b).val :=
  Family.chain_keep hsingle _

include hsingle in
theorem starW_sub (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) :
    (starW hn (keep := keep) A w b).val ⊆ sideOf A b :=
  Family.chain_le (w := w) hsingle (sideNode hn A b)

/-- The end of the chain as a retained member. -/
def starWNode (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) :
    (Ret d hn keep htop hsingle).Node :=
  ⟨(starW hn (keep := keep) A w b).val,
    (Family.mem_restrict _).mpr ⟨(starW hn (keep := keep) A w b).2,
      starW_keep hn (hsingle := hsingle) A w b⟩⟩

/-- The end of a chain, for any weight, is a candidate head. -/
theorem starWNode_cand (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) :
    starWNode hn (keep := keep) (htop := htop) (hsingle := hsingle) A w b ∈ cands hn A b := by
  refine maximal_cand hn A b _ (starW_sub hn (hsingle := hsingle) A w b) fun F h1 h2 => ?_
  by_contra hne
  have hF := (Family.mem_restrict _).mp F.2
  let F' : (ofBands d hn).Node := ⟨F.val,hF.1⟩
  have hle : starW hn (keep := keep) A w b ≤ F' := h1
  have hlt : starW hn (keep := keep) A w b < F' := by
    refine lt_of_le_of_ne hle fun e => hne ?_
    exact Subtype.ext (congrArg Subtype.val e).symm
  exact Family.chain_between (w := w) hsingle (sideNode hn A b) F' hlt h2 hF.2

include hsingle in
/-- Retaining more cells stops each chain at a larger cell. -/
theorem starW_mono {keep' : Finset (Fin n) → Prop} (hk : ∀ P, keep P → keep' P)
    (A : Adjacency d) (w : Finset (Fin n) → ℝ) (b : Bool) :
    (starW hn (keep := keep) A w b).val ⊆ (starW hn (keep := keep') A w b).val :=
  Family.chain_mono (w := w) hsingle hk (sideNode hn A b)

end Star

/-- The paper's weight of a child in a direction: the live mass landing in it, with removed
children dropped first (head:chain, step 1). A largest weight is then a largest share among the
remaining children (step 2). -/
def firstDrop {hx : x ∈ subtourLP n} (L : d.Schedules hx) (A : Adjacency d) (f : Label n → ℝ)
    (root : Fin n) (b : Bool) : Finset (Fin n) → ℝ :=
  fun E => if E ∈ L.removals then 0 else massIn A f root b E

section Loss
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

/-- The adjacency of paid link `j`. -/
abbrev adjOf (j : Fin (Fintype.card C.Edge)) : Adjacency d :=
  C.adj ((Fintype.equivFin C.Edge).symm j).1 ((Fintype.equivFin C.Edge).symm j).2

/-- The root-cleared common portions of paid link `j`. -/
def clearedPor (root : Fin n) (j : Fin (Fintype.card C.Edge)) : Label n → ℝ :=
  clearAt (adjOf C j) root (portionAt (T := T) C L hc hK (Fin.castAdd _ j))

theorem clearedPor_nn (root : Fin n) (j : Fin (Fintype.card C.Edge)) (e : Label n) :
    0 ≤ clearedPor (T := T) C L hc hK root j e := by
  unfold clearedPor clearAt
  split
  · exact le_rfl
  · exact ((C.fullPrescription T).links L hc hK).nn _ e

/-- **The loss majorant at a retention**: for each paid direction, its price times the common
mass minus the mass reaching the end of its chain (weights `W`). -/
def chainLoss (keep : Finset (Fin n) → Prop)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) : ℝ :=
  ∑ j : Fin (Fintype.card C.Edge), ∑ b : Bool,
    ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
      (((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
        massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b
          (starW hn (keep := keep) (adjOf C j) (W j b) b).val)

/-- **The paper pool loses at most `chainLoss`**, for any weights. -/
theorem paperPool_loss_le_chainLoss {keep : Finset (Fin n) → Prop} {htop : keep univ}
    {hsingle : ∀ v, keep {v}} (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    (paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT root).loss
        ((C.fullPrescription T).links L hc hK).ledger.m ≤
      chainLoss hn C L hc hK (T := T) keep W root := by
  unfold PrimaryFlow.loss chainLoss
  rw [Fintype.sum_prod_type,Fin.sum_univ_add]
  have hfree : ∀ k : Fin (zeroEdges c T).card, (∑ b : Bool,
      ((C.fullPrescription T).links L hc hK).s (Fin.natAdd (Fintype.card C.Edge) k) *
        (((C.fullPrescription T).links L hc hK).ledger.m (Fin.natAdd (Fintype.card C.Edge) k) -
          volume ((paperPool hn (keep := keep) (htop := htop) (hsingle := hsingle) C L hc hK hT
            root).a (Fin.natAdd (Fintype.card C.Edge) k,b)))) = 0 := by
    intro k
    rw [full_s_free C L hc hK (T := T) k]
    simp
  rw [sum_congr rfl fun k _ => hfree k,sum_const_zero,add_zero]
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  exact paper_loss_le hn C L hc hK hT root j b
    (starWNode hn (keep := keep) (htop := htop) (hsingle := hsingle) (adjOf C j) (W j b) b)
    (starWNode_cand hn (adjOf C j) (W j b) b) _

/-- **The split into `C_r` and `L`.** Links with a side containing the root are cleared: both
directions lose their whole common mass. The others lose the mass not reaching the end of their
chains. -/
theorem chainLoss_split (keep : Finset (Fin n) → Prop)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) (root : Fin n) :
    chainLoss hn C L hc hK (T := T) keep W root =
      (∑ j ∈ univ.filter (fun j : Fin (Fintype.card C.Edge) =>
          root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V),
        2 * ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
          ((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j)) +
      ∑ j ∈ univ.filter (fun j : Fin (Fintype.card C.Edge) =>
          ¬ (root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V)), ∑ b : Bool,
        ((C.fullPrescription T).links L hc hK).s (Fin.castAdd _ j) *
          (((C.fullPrescription T).links L hc hK).ledger.m (Fin.castAdd _ j) -
            massIn (adjOf C j) (portionAt (T := T) C L hc hK (Fin.castAdd _ j)) root b
              (starW hn (keep := keep) (adjOf C j) (W j b) b).val) := by
  unfold chainLoss
  rw [← sum_filter_add_sum_filter_not univ (fun j : Fin (Fintype.card C.Edge) =>
    root ∈ (adjOf C j).U ∨ root ∈ (adjOf C j).V)]
  congr 1
  · refine sum_congr rfl fun j hj => ?_
    have hr := (mem_filter.mp hj).2
    have h0 : ∀ b' E, massIn (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b' E = 0 := by
      intro b' E
      unfold massIn clearedPor clearAt
      simp [hr]
    simp only [Fintype.sum_bool,h0,sub_zero]
    ring
  · refine sum_congr rfl fun j hj => ?_
    have hr := (mem_filter.mp hj).2
    have hcl : clearedPor (T := T) C L hc hK root j = portionAt (T := T) C L hc hK (Fin.castAdd _ j) := by
      funext e
      unfold clearedPor clearAt
      rw [ite_eq_right hr]
    rw [hcl]

end Loss

section Threshold
variable (hn : 0 < n) (C : ChildTrees d) {hx : x ∈ subtourLP n} (L : d.Schedules hx)
  (hc : IsMetric c) {K₀ : Finset (Label n)} (hK : IsKruskal (-c) K₀)

theorem initKeep_mono (root : Fin n) {η η' : ℝ} (h : η ≤ η') (D : Finset (Fin n)) :
    initKeep x root η D → initKeep x root η' D := by
  rintro (h1|h1|⟨h1,h2⟩)
  · exact .inl h1
  · exact .inr (.inl h1)
  · exact .inr (.inr ⟨h1,by linarith⟩)

theorem eta_mono {z z' : ℝ} (h : z ≤ z') : Retention.eta z ≤ Retention.eta z' := by
  rw [Retention.threshold,Retention.threshold]
  exact div_le_div_of_nonneg_right h (by norm_num)

/-- Retaining more cells lowers the majorant. -/
theorem chainLoss_anti {keep keep' : Finset (Fin n) → Prop} (hsingle : ∀ v, keep {v})
    (hk : ∀ P, keep P → keep' P) (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    chainLoss hn C L hc hK (T := T) keep' W root ≤ chainLoss hn C L hc hK (T := T) keep W root := by
  unfold chainLoss
  refine sum_le_sum fun j _ => sum_le_sum fun b _ => ?_
  refine mul_le_mul_of_nonneg_left ?_ (((C.fullPrescription T).links L hc hK).pos _)
  have := massIn_mono (adjOf C j) (clearedPor_nn C L hc hK (T := T) root j) root b
    (starW_mono hn (hsingle := hsingle) hk (adjOf C j) (W j b) b)
  linarith

/-- **The majorant is antitone in the threshold** at the initial retention. -/
theorem lossMajorant_anti (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    Antitone fun z => chainLoss hn C L hc hK (T := T) (initKeep x root (Retention.eta z)) W root :=
  fun _ _ hzz' => chainLoss_anti hn C L hc hK (initKeep_single x root _)
    (initKeep_mono root (eta_mono hzz')) W root

theorem lossMajorant_integrable (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ)
    (root : Fin n) :
    IntervalIntegrable (fun z => chainLoss hn C L hc hK (T := T)
      (initKeep x root (Retention.eta z)) W root) MeasureTheory.volume 0 1 :=
  (lossMajorant_anti hn C L hc hK W root).intervalIntegrable

/-- **`PaperNeedBound` with the loss majorant.** For any weights `W` of the chains,
`X = ∫₀¹ chainLoss + ∑_U sigmaPos(U)·restoreBound(e(U))`. -/
theorem paperNeedBound_chain (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    PaperNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, chainLoss hn C L hc hK (T := T)
        (initKeep x root (Retention.eta z)) W root) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) :=
  paperNeedBound_explicit hn C L hc hK hn2 hT root _ (lossMajorant_integrable hn C L hc hK W root)
    fun _ _ => paperPool_loss_le_chainLoss hn C L hc hK hT root W

/-- The paper's weights for all paid directions: live mass, removed children dropped first. -/
def paperW (root : Fin n) : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ :=
  fun j b => firstDrop L (adjOf C j) (clearedPor (T := T) C L hc hK root j) root b

/-- **The paper's `C_r + L` as the majorant.** -/
theorem paperNeedBound_firstDrop (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n) :
    PaperNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, chainLoss hn C L hc hK (T := T)
        (initKeep x root (Retention.eta z)) (paperW C L hc hK (T := T) root) root) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (portionAt (T := T) C L hc hK) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) :=
  paperNeedBound_chain hn C L hc hK hn2 hT root _

/-- The site version without using the supplementary credit (`A + I ≥ 0`). -/
theorem siteNeedBound_chain (hn2 : 2 ≤ n) (hT : IsKruskal (-c) T) (root : Fin n)
    (W : Fin (Fintype.card C.Edge) → Bool → Finset (Fin n) → ℝ) :
    SiteNeedBound hn C L hc hK hn2 hT root ((∫ z in (0:ℝ)..1, chainLoss hn C L hc hK (T := T)
        (initKeep x root (Retention.eta z)) W root) +
      ∑ U ∈ univ.image (paperTail C (T := T)),
        sigmaPos C L hc hK root (sitePortion (T := T) C) U *
          restoreBound (cutSum (splitPoint x root) U - 2)) :=
  siteNeedBound_explicit hn C L hc hK hn2 hT root _ (lossMajorant_integrable hn C L hc hK W root)
    fun _ _ => (sub_le_self _ (siteCredit_nonneg hn C L hc hK hT root)).trans
      (paperPool_loss_le_chainLoss hn C L hc hK hT root W)

end Threshold

end Reservations.Laminar
