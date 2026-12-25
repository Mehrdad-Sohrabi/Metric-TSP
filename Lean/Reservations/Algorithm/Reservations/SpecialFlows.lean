import Reservations.AuxExtend

/-!
# `OnFlows` with special walls

On an offer extended by auxiliary columns (`AuxExtend`):

* `OnFlows.withAux` is `OnFlows.of_prices_adv` for the extended diagram. All
  data of the original diagram carry over; the new inputs are a `SplitData` for
  each auxiliary column, the bound `c ≤ upper` on its arm labels, an advance
  vector, and supplementary prices at the rows that the advance vector leaves
  deficient.
* `incidence_congr`: two tests at one node with the same inner and outer cities
  have the same incidence row.
* `rule_iii_advance`: the rule (iii) purchases at one wall of the extended diagram.
  The flexible directions at the wall are joined by auxiliary columns at its node
  with heads in the first opposite cell and tails in the second. Every listed wall
  row whose inner is admissible then stops being deficient, and the advance vector
  costs at most `base·e/2 + ∑ ex j · mass j`. With arm labels of cost at most
  `μ s_j`, `aux_cost_le` gives `base = 2Js⁺` and `ex j = J(s_j - s⁺)`.
-/
noncomputable section
namespace Reservations.Purchase.Offer
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ} {I P C Aux : Type} [PartialOrder P] {V : P → Type} {H : Cells (Cities n) V}

section Rows
variable {S : ∀ q, Finset (Test (V q))}

/-- Two tests at one node with the same inner and outer cities have the same incidence row. -/
theorem incidence_congr {C' : Type} (G : Offer n I P C') {q : P} {X X' : ↥(S q)}
    (hi : H.expand X.val.inside = H.expand X'.val.inside)
    (ho : H.expand X.val.outside = H.expand X'.val.outside) (j : C') :
    incidence S (G.arcs H) G.target (.inl ⟨q,X⟩) j =
      incidence S (G.arcs H) G.target (.inl ⟨q,X'⟩) j := by
  show Test.coeff (G.arcs H q j) X.val = Test.coeff (G.arcs H q j) X'.val
  unfold arcs Cells.arcs
  split_ifs
  · rw [H.local_coeff,H.local_coeff,hi,ho]
  · rfl

end Rows

omit [PartialOrder P] in
/-- An auxiliary column whose arm labels cost at most `μ` times the prices of its two
directions costs at most `J` times the sum of these prices. -/
theorem aux_cost_le {c : Edge n → ℝ} {F : Offer n I P C} {aux : Aux → AuxCol n I P} (a : Aux)
    (s₀ s₁ : ℝ) (h₀ : (aux a).split.upper false ≤ (Column.mu:ℝ) * s₀)
    (h₁ : (aux a).split.upper true ≤ (Column.mu:ℝ) * s₁) :
    Diagram.costs (F.withAux aux) c (.inr a) ≤ (Column.J:ℝ) * (s₀ + s₁) := by
  rw [costs_aux]
  have hJ : (Column.J:ℝ) = Cover.p * (Column.mu:ℝ) := Reservations.Laminar.J_eq
  have hp : (0:ℝ) ≤ Cover.p := by norm_num [Cover.p]
  rw [hJ]
  have := mul_le_mul_of_nonneg_left (add_le_add h₁ h₀) hp
  change Cover.p * _ ≤ _
  nlinarith

section RuleThree
variable {S : ∀ q, Finset (Test (V q))}

/-- Rule (iii) at one wall of an extended diagram. The listed rows sit at the wall's node `q`
with wall cell `Dw` and admissible inners. The flexible directions `j` (masses `mass j`,
opposite cells `A j`) are joined by auxiliary columns `ax j k` at `q`, with head in `A j` and
tail in `A k`. Under the rule (iii) retention conditions one advance vector makes every listed
row non-deficient, at cost at most `base·e/2 + ∑ ex j · mass j`. -/
theorem rule_iii_advance (F : Offer n I P C) (aux : Aux → AuxCol n I P)
    [Fintype C] [Fintype Aux] {x : Twins.Labels n} (hx : x ∈ subtourLP n) (root : Fin n)
    {z : ℝ} (hz : z ∈ Set.Ioo (0:ℝ) 1)
    (q : P) (Dw : Finset (Cities n)) (hlast : Fin.last n ∉ Dw)
    (hD : cutSum (splitPoint x root) Dw ≤ 3) (hD2 : 2 ≤ cutSum (splitPoint x root) Dw)
    (rows : Finset (Rows S)) (atq : ∀ r ∈ rows, r.fst = q)
    (wallr : ∀ r ∈ rows, outer H r = inner H r ∪ Dw)
    (side : ∀ r ∈ rows, Admissible.Side (splitPoint x root) Dw (Fin.last n) (inner H r))
    {ι : Type} [Fintype ι] [DecidableEq ι] (mass : ι → ℝ) (mnn : ∀ j, 0 ≤ mass j)
    (A : ι → Finset (Cities n)) (Ane : ∀ j, (A j).Nonempty)
    (split : ∀ r ∈ rows, ∀ j, A j ⊆ inner H r ∨ A j ⊆ (Dw ∪ inner H r)ᶜ)
    (nowit : ∀ r ∈ rows,
      Admissible.missing (splitPoint x root) Dw (inner H r) ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ inner H r), mass j ∧
      ((cutSum (splitPoint x root) Dw - 2) - (cutSum (splitPoint x root) (inner H r) - 2)) / 2 ≤
        ∑ j ∈ univ.filter (fun j => A j ⊆ (Dw ∪ inner H r)ᶜ), mass j)
    (big : cutSum (splitPoint x root) Dw - 2 ≤ ∑ j, mass j)
    (ax : ι → ι → Aux) (room : ∀ j k, j ≠ k → (aux (ax j k)).room = q)
    (head : ∀ j k, j ≠ k → (aux (ax j k)).edge.1 ∈ A j)
    (tail : ∀ j k, j ≠ k → (aux (ax j k)).edge.2 ∈ A k)
    {c : Edge n → ℝ} (base : ℝ) (ex : ι → ℝ) (hb : 0 ≤ base) (hex : ∀ j, 0 ≤ ex j)
    (hw : ∀ j k, j ≠ k → Diagram.costs (F.withAux aux) c (.inr (ax j k)) ≤ base + ex j + ex k) :
    ∃ v : C ⊕ Aux → ℝ, 0 ≤ v ∧
      (∀ r ∈ rows, 1 ≤ incoming x root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        (incidence S ((F.withAux aux).arcs H) (F.withAux aux).target *ᵥ v) (.inl r)) ∧
      Diagram.costs (F.withAux aux) c ⬝ᵥ v ≤
        base * ((cutSum (splitPoint x root) Dw - 2) / 2) + ∑ j, ex j * mass j := by
  set G := F.withAux aux
  set M := incidence S (G.arcs H) G.target
  -- the admissible inners and the incidence row of each
  set Fam : Finset (Finset (Cities n)) := rows.image (inner H) with hFam
  have pick : ∀ I ∈ Fam, ∃ r ∈ rows, inner H r = I := fun I hI => by
    obtain ⟨r,hr,e⟩ := mem_image.mp hI
    exact ⟨r,hr,e⟩
  -- rows of the wall with one inner have one incidence row
  have row_dep : ∀ r ∈ rows, ∀ r' ∈ rows, inner H r = inner H r' →
      ∀ col, M (.inl r) col = M (.inl r') col := by
    intro r hr r' hr' e col
    have o1 := wallr r hr
    have o2 := wallr r' hr'
    obtain ⟨q1,X1⟩ := r
    obtain ⟨q2,X2⟩ := r'
    have h1 : q1 = q := atq _ hr
    have h2 : q2 = q := atq _ hr'
    subst h1
    subst h2
    refine incidence_congr G e ?_ col
    show outer H ⟨_,X1⟩ = outer H ⟨_,X2⟩
    rw [o1,o2,e]
  let f : Finset (Cities n) → C ⊕ Aux → ℝ := fun I col =>
    if h : ∃ r ∈ rows, inner H r = I then M (.inl h.choose) col else 0
  have f_row : ∀ r ∈ rows, ∀ col, f (inner H r) col = M (.inl r) col := by
    intro r hr col
    have h : ∃ r' ∈ rows, inner H r' = inner H r := ⟨r,hr,rfl⟩
    simp only [f,dif_pos h]
    exact row_dep _ h.choose_spec.1 r hr h.choose_spec.2 col
  have hf : ∀ I col, 0 ≤ f I col := by
    intro I col
    simp only [f]
    split_ifs
    · exact incidence_nonneg S G _ col
    · exact le_rfl
  have famSide : ∀ I ∈ Fam, Admissible.Side (splitPoint x root) Dw (Fin.last n) I := by
    intro I hI
    obtain ⟨r,hr,e⟩ := pick I hI
    rw [← e]
    exact side _ hr
  have enters : ∀ I ∈ Fam, ∀ j k, A j ⊆ I → A k ⊆ (Dw ∪ I)ᶜ → f I (.inr (ax j k)) = 1 := by
    intro I hI j k hj hk
    obtain ⟨r,hr,e⟩ := pick I hI
    subst e
    rw [f_row r hr]
    have hjk : j ≠ k := by
      rintro rfl
      obtain ⟨u,hu⟩ := Ane j
      exact (mem_compl.mp (hk hu)) (mem_union_right _ (hj hu))
    have ho := wallr r hr
    obtain ⟨q',X⟩ := r
    have hq' : q' = q := atq _ hr
    refine incidence_aux (F := F) (aux := aux) S X (ax j k) (hq'.trans (room j k hjk).symm) (hj (head j k hjk)) ?_
    intro hout
    change (aux (ax j k)).edge.2 ∈ outer H ⟨q',X⟩ at hout
    rw [ho,union_comm] at hout
    exact (mem_compl.mp (hk (tail j k hjk))) hout
  obtain ⟨v,vnn,cover,costv⟩ := TwoChain.rule_iii_rows hx root (PrimaryFlow.scale hz) hlast hD hD2
    Fam famSide mass mnn A Ane
    (fun I hI j => by
      obtain ⟨r,hr,e⟩ := pick I hI
      rw [← e]
      exact split _ hr j)
    (fun I hI => by
      obtain ⟨r,hr,e⟩ := pick I hI
      rw [← e]
      exact nowit _ hr)
    big (fun j k => .inr (ax j k)) (Diagram.costs G c) base ex hb hex hw f hf enters
  refine ⟨v,vnn,fun r hr => ?_,costv⟩
  have h := cover (inner H r) (mem_image_of_mem _ hr)
  have row_eq : (M *ᵥ v) (.inl r) = ∑ col, f (inner H r) col * v col := by
    show ∑ col, M (.inl r) col * v col = _
    exact sum_congr rfl fun col _ => by rw [f_row r hr col]
  rw [row_eq,wallr r hr]
  exact h

end RuleThree

end Reservations.Purchase.Offer

namespace Reservations.Purchase.Offer.Diagram
open Finset TSPGap Cover Cover.CycleTree Hierarchy Multi Wall Matrix Twins
open scoped Classical

variable {n : ℕ}
variable {c x : Vec n} {B : Bands c x} {hx : x ∈ subtourLP n}
  {L : B.Schedules hx} {K₀ : Finset (Label n)}

/-- `OnFlows` on a diagram extended by auxiliary columns: the data of the original diagram,
split data and price bounds for the new columns, an advance vector, supplementary prices at
the rows it leaves deficient, the signed input and the scalar inequality. -/
theorem OnFlows.withAux {a : Grid.CommonLinks L K₀} {tab : Retention.Table} {z : ℝ}
    (hz : z ∈ Set.Ioo (0:ℝ) 1)
    {P C Aux : Type} [PartialOrder P] {V : P → Type}
    {F : Offer n (Fin a.count) P C} {H : Cells (Cities n) V} (D : Diagram F H)
    (aux : Aux → AuxCol n (Fin a.count) P)
    [Fintype C] [Fintype Aux] [Fintype P] [∀ p, Fintype (V p)] [∀ p, DecidableEq (V p)]
    {S : ∀ p, Finset (Test (V p))}
    (noaux : ∀ j A, F.buy j ≠ .auxiliary A)
    (data : ∀ a', Nonempty (SplitData (D.withAux F aux) (.inr a') (aux a').split))
    (lam : D.Nested)
    (size : a.count + 1 = n) (all : ∀ p X, X ∈ S p ↔ X.Valid (D.adj p))
    (good : ∀ j, (F.buy j).Good c a.least)
    (agood : ∀ a' i b, c ((aux a').split.label i b) ≤ (aux a').split.upper i)
    (off : ∀ i, ¬(a.least i).IsDiag)
    (tree : Original F.buy a.least Set.univ)
    (pool : PrimaryFlow F x c a.s)
    (uniq : ∀ j j', F.scope j = .extra → F.scope j' = .extra → F.edge j = F.edge j' →
      costs F c j = costs F c j')
    (est : (D.withAux F aux).ProjAt c) (vir : D.Virtual)
    (v : C ⊕ Aux → ℝ) (vnn : 0 ≤ v)
    (unit : Finset (Cities n) → ℝ) (unn : ∀ U, 0 ≤ unit U)
    (price : ∀ l, 0 < pool.weight l → costs F c (pool.column l) ≤ unit (D.tail l.1))
    (wall : P × Finset (Cities n) → ℝ) (wnn : ∀ k, 0 ≤ wall k)
    (supply : ∀ r : Rows S, r.snd.val.wallSize = 1 →
      2 + Retention.eta z < cutSum (splitPoint x F.root) (outer H r \ inner H r) →
      incoming x F.root (PrimaryFlow.factor z) (inner H r) (outer H r) +
        (incidence S ((F.withAux aux).arcs H) (F.withAux aux).target *ᵥ v) (.inl r) < 1 →
      costs (F.withAux aux) c ((pool.withAux aux).least (D.withAux F aux) all r) ≤
        wall (r.fst,outer H r \ inner H r))
    (final : (Column.J:ℝ)*pool.loss a.ledger.m +
      (∑ U ∈ PrimaryFlow.Program.tails D, unit U * PrimaryFlow.Program.volumeCap x F.root z U) +
      (∑ k ∈ allWallKeys H S, wall k * PrimaryFlow.Program.volumeCap x F.root z k.2) +
      costs (F.withAux aux) c ⬝ᵥ v ≤ (Column.J:ℝ)*tab.value z) :
    OnFlows a tab z :=
  OnFlows.of_prices_adv hz (D.withAux F aux) (withAux_admissible D noaux data)
    (withAux_nested D lam) size all (withAux_good F aux good agood) off
    (original_withAux F aux tree) (pool.withAux aux) est (withAux_virtual D vir) v vnn unit unn
    (fun l hl => (PrimaryFlow.withAux_column_cost pool uniq hl).trans_le (price l hl))
    wall wnn supply final

end Reservations.Purchase.Offer.Diagram
