import TSPGap.EdmondsJoin
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.ZMod.Basic

/-!
# Signed joins in a cographic system (Section 13)

An arbitrary finite binary row system is represented by a multigraph.
An embedding indexes the nonloop edges among all rows. This allows graph
loops after contraction, since loops occur in no cut. Parallel edges and
disconnected graphs require no special cases. The join theorem comes from
TSPGap.EdmondsJoin. The score and extension arguments are proved here.
-/

noncomputable section
namespace Reservations.Parity
open TSPGap Finset Classical
open scoped symmDiff
set_option maxHeartbeats 1000000

abbrev F := ZMod 2

variable {V E I A : Type} [Fintype V] [Fintype E] [Fintype I]
    [AddCommGroup A] [Module F A]

/-- Over the binary field, linear combinations are subset sums. -/
def combination (r : I → A) : (I → F) →ₗ[F] A where
  toFun c := ∑ i, c i • r i
  map_add' c d := by simp [add_smul,sum_add_distrib]
  map_smul' a c := by simp [mul_smul,smul_sum]

theorem binary (x : F) : x = 0 ∨ x = 1 :=
  (by decide +kernel : ∀ z : F, z = 0 ∨ z = 1) x

theorem combination_eq (r : I → A) (c : I → F) :
    combination r c = ∑ i ∈ univ.filter (fun i => c i = 1), r i := by
  change (∑ i, c i • r i) = _
  rw [sum_filter]
  refine sum_congr rfl fun i _ => ?_
  rcases binary (c i) with h|h <;> simp [h]

theorem combination_unit (r : I → A) (i : I) :
    combination r (fun j => if j = i then 1 else 0) = r i := by
  rw [combination_eq]
  simp [sum_filter]

/-- An assignment to rows comes from a binary linear functional whenever
it respects every linear relation. The separating space is the range of
the augmented rows (r i, b i). -/
theorem lift_assignment (r : I → A) (b : I → F)
    (hr : ∀ K : Finset I, (∑ i ∈ K, r i) = 0 → (∑ i ∈ K, b i) = 0) :
    ∃ y : A →ₗ[F] F, ∀ i, y (r i) = b i := by
  let aug := (combination r).prod (combination b)
  have bad : (0,1) ∉ LinearMap.range aug := by
    rintro ⟨v,hv⟩
    have h1 : combination r v = 0 := congrArg Prod.fst hv
    have h2 : combination b v = 1 := congrArg Prod.snd hv
    rw [combination_eq] at h1 h2
    exact one_ne_zero (h2.symm.trans (hr _ h1))
  obtain ⟨g,hg,hker⟩ := Submodule.exists_le_ker_of_notMem bad
  have g1 : g (0,1) = 1 := (binary _).resolve_left hg
  refine ⟨g.comp (LinearMap.inl F A F),fun i => ?_⟩
  have gh : g (r i,b i) = 0 := by
    apply LinearMap.mem_ker.mp
    apply hker
    refine ⟨fun j => if j=i then 1 else 0, ?_⟩
    change (combination r _, combination b _) = _
    rw [combination_unit,combination_unit]
  rw [LinearMap.comp_apply, LinearMap.inl_apply]
  rcases binary (b i) with hi|hi
  · rw [hi] at gh ⊢
    exact gh
  · rw [hi] at gh ⊢
    have hsum : g (r i,0) + 1 = 0 := by
      rw [← g1,← map_add]
      simpa using gh
    rcases binary (g (r i,0)) with h|h
    · rw [h,zero_add] at hsum
      exact False.elim (one_ne_zero hsum)
    · exact h

/-- A finite multigraph represents the row dependencies exactly.
Rows outside the image of edge are free, including primal loops. -/
def Cographic (G : MGraph V E) (edge : E ↪ I) (r : I → A) : Prop :=
  ∀ K : Finset I, (∑ i ∈ K, r i) = 0 ↔ ∃ U, K = (G.cut U).map edge

/-- Distance to an odd corner of a cut, as in the signed comparison. -/
def CutConstraints (r : I → A) (b : I → ℝ) : Prop :=
  (∀ i, 0 ≤ b i ∧ b i ≤ 1) ∧
    ∀ K : Finset I, (∑ i ∈ K, r i) = 0 → ∀ P ⊆ K, Odd P.card →
      1 ≤ (∑ i ∈ K \ P, b i) + ∑ i ∈ P, (1-b i)

def flipped (d b : I → ℝ) (i : I) := if 0 < d i then 1-b i else b i
def positives (d : I → ℝ) := univ.filter (fun i => 0 < d i)
def positiveEdges (edge : E ↪ I) (d : I → ℝ) := univ.filter (fun e => 0 < d (edge e))

omit [Fintype I] [Module F A] in
theorem flipped_nonneg {r : I → A} {b : I → ℝ} (hb : CutConstraints r b)
    (d : I → ℝ) (i : I) : 0 ≤ flipped d b i := by
  unfold flipped
  split
  · exact sub_nonneg.mpr (hb.1 i).2
  · exact (hb.1 i).1

omit [Fintype I] [Module F A] in
/-- Complement on the positive coefficients. Each terminal-odd cut
selects a specific odd corner of the corresponding row dependence. -/
theorem flipped_feasible {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    {b : I → ℝ} (hg : Cographic G edge r) (hb : CutConstraints r b)
    (d : I → ℝ) (U : Finset V) (hU : Odd (U ∩ G.odd (positiveEdges edge d)).card) :
    1 ≤ ∑ e ∈ G.cut U, flipped d b (edge e) := by
  let K := (G.cut U).map edge
  let D := positiveEdges edge d
  let P := (D ∩ G.cut U).map edge
  have hodd : Odd P.card := by
    unfold P
    rw [card_map]
    exact G.odd_card_inter_cut (J := D) rfl hU
  have hsub : P ⊆ K := map_subset_map.mpr inter_subset_right
  have hr := (hg K).mpr ⟨U,rfl⟩
  have h := hb.2 K hr P hsub hodd
  have mem : ∀ i ∈ K, i ∈ P ↔ 0 < d i := by
    intro i hi
    obtain ⟨e,he,rfl⟩ := mem_map.mp hi
    simp [P,D,positiveEdges,mem_map',he]
  have eq : ∑ i ∈ K, flipped d b i = (∑ i ∈ K \ P, b i) + ∑ i ∈ P, (1-b i) := by
    rw [← sum_sdiff hsub]
    refine congrArg₂ (·+·) (sum_congr rfl ?_) (sum_congr rfl ?_)
    · intro i hi
      obtain ⟨hi,hn⟩ := mem_sdiff.mp hi
      exact ite_eq_right (mt (mem i hi).mpr hn)
    · intro i hi
      exact ite_eq_left ((mem i (hsub hi)).mp hi)
  rw [← eq] at h
  simpa only [K,sum_map] using h


def corrected (edge : E ↪ I) (d : I → ℝ) (J : Finset E) :=
  positives d ∆ J.map edge

/-- On the graph, the selected rows form the even subgraph D ∆ J.
Outside the edge embedding their selection remains unconstrained. -/
theorem corrected_cut (edge : E ↪ I) (d : I → ℝ) (J K : Finset E) :
    (K.map edge ∩ corrected edge d J) = ((positiveEdges edge d ∆ J) ∩ K).map edge := by
  ext i
  by_cases h : i ∈ K.map edge
  · obtain ⟨e,he,rfl⟩ := mem_map.mp h
    simp [corrected,mem_symmDiff,mem_map',positives,positiveEdges,he]
  · have h' : i ∉ ((positiveEdges edge d ∆ J) ∩ K).map edge :=
      fun hi => h (map_subset_map.mpr inter_subset_right hi)
    simp [h,h']

def assignment (Y : Finset I) (i : I) : F := if i ∈ Y then 1 else 0

/-- The corrected indicator annihilates every dependence, even if the
representing graph is disconnected. -/
theorem corrected_lift {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    (hg : Cographic G edge r) (d : I → ℝ) (J : Finset E)
    (hj : G.IsJoin (G.odd (positiveEdges edge d)) J) :
    ∃ y : A →ₗ[F] F, ∀ i, y (r i) = assignment (corrected edge d J) i := by
  apply lift_assignment
  intro K hk
  obtain ⟨U,rfl⟩ := (hg K).mp hk
  have even := G.isEven_symmDiff_of_isJoin (J := positiveEdges edge d) rfl hj
  have ho := G.isEven_iff_odd_eq_empty.mp even
  have hj' : G.IsJoin ∅ (positiveEdges edge d ∆ J) := ho
  have hnot : ¬Odd ((positiveEdges edge d ∆ J) ∩ G.cut U).card := by
    rw [G.odd_card_inter_cut_iff U hj']
    simp
  unfold assignment
  rw [sum_boole,filter_mem_eq_inter,corrected_cut,card_map]
  exact (ZMod.natCast_eq_zero_iff _ 2).mpr (even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp hnot))

omit [Fintype E] in
/-- Score lost when a positive coefficient is removed or a nonpositive
one is added. -/
theorem corrected_score (edge : E ↪ I) (d : I → ℝ) (J : Finset E) :
    (∑ i, if i ∈ corrected edge d J then d i else 0) =
      (∑ i, if 0 < d i then d i else 0) - ∑ e ∈ J, |d (edge e)| := by
  have eq : (∑ e ∈ J, |d (edge e)|) = ∑ i, if i ∈ J.map edge then |d i| else 0 := by
    rw [sum_ite_mem,univ_inter,sum_map]
  rw [eq,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : 0 < d i
  · by_cases he : i ∈ J.map edge <;>
      simp [corrected,mem_symmDiff,positives,hp,he,abs_of_pos hp]
  · by_cases he : i ∈ J.map edge <;>
      simp [corrected,mem_symmDiff,positives,hp,he,abs_of_nonpos (le_of_not_gt hp)]

theorem signed_identity (d b : I → ℝ) :
    (∑ i, if 0 < d i then d i else 0) - (∑ i, flipped d b i * |d i|) =
      ∑ i, d i * b i := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : 0 < d i
  · simp only [flipped,hp,↓reduceIte,abs_of_pos hp]
    ring
  · simp only [flipped,hp,↓reduceIte,abs_of_nonpos (le_of_not_gt hp)]
    ring

/-- Signed comparison lemma. This is the existence statement with real
weights of either sign, on a binary row system with a cographic witness.
No join, even set or linear extension is supplied as a hypothesis. -/
theorem signed_join {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    (hg : Cographic G edge r) {b : I → ℝ} (hb : CutConstraints r b)
    (d : I → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ i, d i*b i) ≤ ∑ i, if y (r i) = 1 then d i else 0 := by
  obtain ⟨J,hj,hcost⟩ := G.exists_join_cost_le (fun e => |d (edge e)|)
    (fun _ => abs_nonneg _) (T := G.odd (positiveEdges edge d))
    ⟨positiveEdges edge d,rfl⟩ (y := fun e => flipped d b (edge e))
    (fun _ => flipped_nonneg hb d _) (flipped_feasible hg hb d)
  have hcost' : (∑ e ∈ J, |d (edge e)|) ≤ ∑ i, flipped d b i * |d i| := by
    refine hcost.trans ?_
    have hle := sum_le_sum_of_subset_of_nonneg
      (f := fun i => flipped d b i * |d i|) (subset_univ (univ.map edge))
      (fun i _ _ => mul_nonneg (flipped_nonneg hb d i) (abs_nonneg _))
    rw [sum_map] at hle
    exact hle
  obtain ⟨y,hy⟩ := corrected_lift hg d J hj
  refine ⟨y,?_⟩
  have bit : ∀ i, y (r i) = 1 ↔ i ∈ corrected edge d J := by
    intro i
    rw [hy]
    simp [assignment]
  simp_rw [bit]
  rw [corrected_score,← signed_identity d b]
  exact sub_le_sub_left hcost' _


/-! ## A constant comparison on distinct nonzero binary rows -/

theorem double_zero (a : A) : a+a = 0 := by
  have h : (1+1 : F) = 0 := by decide +kernel
  calc
    _ = (1+1 : F) • a := by rw [add_smul,one_smul]
    _ = 0 := by rw [h,zero_smul]

omit [Fintype I] in
theorem dependent_size {r : I → A} (hinj : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) {K : Finset I} (h : (∑ i ∈ K, r i) = 0)
    (hK : K.Nonempty) : 3 ≤ K.card := by
  have ho := card_pos.mpr hK
  by_contra! hlt
  have : K.card = 1 ∨ K.card = 2 := by omega
  rcases this with h₁|h₂
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h₁
    rw [sum_singleton] at h
    exact hn i h
  · obtain ⟨i,j,hne,rfl⟩ := card_eq_two.mp h₂
    rw [sum_pair hne] at h
    exact hne (hinj (add_right_cancel (h.trans (double_zero (r j)).symm)))

omit [Fintype I] in
theorem central_prices {r : I → A} (hinj : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) {b : I → ℝ}
    (hb : ∀ i, 1/3 ≤ b i ∧ b i ≤ 2/3) : CutConstraints r b := by
  refine ⟨fun i => ?_,?_⟩
  · constructor <;> linarith only [(hb i).1,(hb i).2]
  intro K hk P hp hodd
  have hp' : 0 < P.card := by rw [Nat.odd_iff] at hodd; omega
  have hK := dependent_size hinj hn hk ((card_pos.mp hp').mono hp)
  have h₁ := sum_le_sum (s := K \ P) (fun i _ => (hb i).1)
  have h₂ := sum_le_sum (s := P) (fun i _ =>
    show (1/3:ℝ) ≤ 1-b i by linarith only [(hb i).2])
  have hc : (3:ℝ) ≤ ((K \ P).card:ℝ) + P.card := by
    exact_mod_cast (show 3 ≤ (K \ P).card+P.card by rw [card_sdiff_add_card_eq_card hp]; exact hK)
  rw [sum_const,nsmul_eq_mul] at h₁ h₂
  linarith only [h₁,h₂,hc]

def bit (z : F) : ℝ := if z = 1 then 1 else 0

theorem two_thirds {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    (hg : Cographic G edge r) (hinj : Function.Injective r)
    (hn : ∀ i, r i ≠ 0) (w : I → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ i, w i*(2/3)) ≤ ∑ i, w i*bit (y (r i)) := by
  have h : CutConstraints r (fun _ => 2/3) :=
    central_prices hinj hn (fun _ => by norm_num)
  obtain ⟨y,hy⟩ := signed_join hg h w
  refine ⟨y,?_⟩
  simpa only [bit,mul_ite,mul_one,mul_zero] using hy

/-! ## Quotient construction and the two-functionals estimate -/

variable {B : Type} [AddCommGroup B] [Module F B]

/-- The quotient map can be any binary linear map. Its kernel is the
space of imposed zero rows. Only images of zero-mask rows are priced. -/
def active (r : I → A) (x : A →ₗ[F] F) (π : A →ₗ[F] B) : Finset B :=
  ((univ.filter (fun i => x (r i) = 0)).image (fun i => π (r i))).erase 0

theorem mem_active {r : I → A} {x : A →ₗ[F] F} {π : A →ₗ[F] B} {j : B} :
    j ∈ active r x π ↔ j ≠ 0 ∧ ∃ i, x (r i) = 0 ∧ π (r i) = j := by
  simp [active]

def grouped (r : I → A) (x : A →ₗ[F] F) (π : A →ₗ[F] B) (w : I → ℝ)
    (j : ↥(active r x π)) : ℝ :=
  ∑ i, if x (r i) = 0 ∧ π (r i) = j.val then w i else 0

theorem grouped_sum (r : I → A) (x : A →ₗ[F] F) (π : A →ₗ[F] B)
    (w : I → ℝ) (g : B → ℝ) :
    (∑ j : ↥(active r x π), grouped r x π w j*g j.val) =
      ∑ i, if x (r i) = 0 ∧ π (r i) ≠ 0 then w i*g (π (r i)) else 0 := by
  simp only [grouped,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x (r i) = 0 ∧ π (r i) ≠ 0
  · let j : ↥(active r x π) := ⟨π (r i),mem_active.mpr ⟨h.2,i,h.1,rfl⟩⟩
    rw [ite_eq_left h,sum_eq_single_of_mem j (mem_univ _)]
    · rw [ite_eq_left (show x (r i) = 0 ∧ π (r i) = j.val from ⟨h.1,rfl⟩)]
    intro k _ hne
    have hn : ¬ (x (r i) = 0 ∧ π (r i) = k.val) :=
      fun he => hne (Subtype.ext he.2.symm)
    rw [ite_eq_right hn,zero_mul]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun j _ => ?_
    have hn : ¬ (x (r i) = 0 ∧ π (r i) = j.val) := by
      rintro ⟨h₀,h₁⟩
      exact h ⟨h₀,h₁.symm ▸ (mem_active.mp j.property).1⟩
    rw [ite_eq_right hn,zero_mul]


def maskPrice (mask : F) (image : B) : ℝ :=
  let J : ℝ := if mask = 0 then 1 else 0
  let collapsed : ℝ := if image = 0 then 1 else 0
  1/2+J/6-2/3*J*collapsed

def score (r : I → A) (w : I → ℝ) (y : A →ₗ[F] F) :=
  ∑ i, w i * bit (y (r i))

theorem row_difference (mask : F) (image : B) (w : ℝ) (f : B →ₗ[F] F) :
    w*maskPrice mask image - (w*bit (f image)+w*bit (mask + f image))/2 =
      (if mask = 0 ∧ image ≠ 0 then w*(2/3) else 0) -
      (if mask = 0 ∧ image ≠ 0 then w*bit (f image) else 0) := by
  have one : (1+1:F) = 0 := by decide +kernel
  rcases binary mask with h|h
  · by_cases hi : image = 0
    · simp [h,hi,maskPrice,bit]
      norm_num
    · simp [h,hi,maskPrice]
      norm_num
  · rcases binary (f image) with h'|h' <;> simp [maskPrice,h,h',bit,one] <;> ring

/-- Equation (13.8) (`sig:quotient`). The chosen y vanishes on the kernel of π.
The guaranteed comparison is the arithmetic mean of two actual scores. -/
theorem quotient_average {G : MGraph V E} (r : I → A)
    (x : A →ₗ[F] F) (π : A →ₗ[F] B) {edge : E ↪ ↥(active r x π)}
    (hg : Cographic G edge (fun j : ↥(active r x π) => j.val)) (w : I → ℝ) :
    ∃ y : A →ₗ[F] F, (∀ a, π a = 0 → y a = 0) ∧
      (∑ i, w i * maskPrice (x (r i)) (π (r i))) ≤
        (score r w y + score r w (x+y))/2 := by
  obtain ⟨f,hf⟩ := two_thirds hg Subtype.val_injective
    (fun j => (mem_active.mp j.property).1) (grouped r x π w)
  rw [grouped_sum r x π w (fun _ => 2/3),grouped_sum r x π w (fun a => bit (f a))] at hf
  refine ⟨f.comp π,fun a ha => by simp [ha],?_⟩
  have hrow := sum_congr (s₁ := univ) rfl (fun i _ =>
    row_difference (x (r i)) (π (r i)) (w i) f)
  simp only [sum_sub_distrib,← sum_div,sum_add_distrib] at hrow
  simp only [score,LinearMap.comp_apply,LinearMap.add_apply]
  linarith only [hf,hrow]

theorem quotient_score {G : MGraph V E} (r : I → A)
    (x : A →ₗ[F] F) (π : A →ₗ[F] B) {edge : E ↪ ↥(active r x π)}
    (hg : Cographic G edge (fun j : ↥(active r x π) => j.val)) (w : I → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ i, w i * maskPrice (x (r i)) (π (r i))) ≤ score r w y := by
  obtain ⟨y,-,hy⟩ := quotient_average r x π hg w
  rcases le_total (score r w y) (score r w (x+y)) with h|h
  · exact ⟨x+y,by linarith⟩
  · exact ⟨y,by linarith⟩


/-! ## Deriving the quotient bound from the original graph

This alternative proof avoids constructing a graph representation of a
minor. Use price zero on rows projected to zero and 2/3 on every other
ordinary occurrence. Penalizing the zero rows enforces the prescribed
kernel. Duplicate nonzero images cause no difficulty.
-/

def imagePrice (a : B) : ℝ := if a = 0 then 0 else 2/3

omit [Module F B] in
theorem image_price_nonneg (a : B) : 0 ≤ imagePrice a := by
  unfold imagePrice
  split <;> norm_num

omit [Module F B] in
theorem image_price_le (a : B) : imagePrice a ≤ 2/3 := by
  unfold imagePrice
  split <;> norm_num

omit [Fintype I] in
theorem image_constraints (r : I → A) (π : A →ₗ[F] B) :
    CutConstraints r (fun i => imagePrice (π (r i))) := by
  refine ⟨fun i => ⟨image_price_nonneg _,(image_price_le _).trans (by norm_num)⟩,?_⟩
  intro K hk P hsub ho
  dsimp only
  have hleft : 0 ≤ ∑ i ∈ K \ P, imagePrice (π (r i)) := sum_nonneg fun _ _ =>
    image_price_nonneg _
  have hright : (P.card:ℝ)*(1/3) ≤ ∑ i ∈ P, (1-imagePrice (π (r i))) := by
    rw [← nsmul_eq_mul,← sum_const]
    refine sum_le_sum fun i _ => ?_
    linarith only [image_price_le (π (r i))]
  by_cases h : P.card = 1
  · obtain ⟨i,rfl⟩ := card_eq_one.mp h
    rw [sum_singleton]
    by_cases hi : π (r i) = 0
    · rw [show imagePrice (π (r i)) = 0 by simp [hi,imagePrice]]
      linarith only [hleft]
    have hj : ∃ j ∈ K \ {i}, π (r j) ≠ 0 := by
      by_contra! bad
      have hk' := congrArg π hk
      rw [← sum_sdiff hsub,map_add,map_zero,map_sum,sum_singleton,
        sum_eq_zero (fun j hj => bad j hj),zero_add] at hk'
      exact hi hk'
    obtain ⟨j,hj,hj'⟩ := hj
    have hstrong := single_le_sum (f := fun t => imagePrice (π (r t)))
      (fun t _ => image_price_nonneg _) hj
    rw [imagePrice,ite_eq_right hj'] at hstrong
    linarith only [hstrong,image_price_le (π (r i))]
  · have hcard : (3:ℝ) ≤ P.card := by
      rw [Nat.odd_iff] at ho
      exact_mod_cast (show 3 ≤ P.card by omega)
    linarith only [hleft,hright,hcard]

/-- Zero targets can be enforced simultaneously. The penalty is finite
and depends only on the input weights and the benchmark. -/
theorem signed_with_zeroes {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    (hg : Cographic G edge r) {b : I → ℝ} (hb : CutConstraints r b)
    (d : I → ℝ) :
    ∃ y : A →ₗ[F] F, (∀ i, b i = 0 → y (r i) = 0) ∧
      (∑ i, d i*b i) ≤ score r d y := by
  let benchmark := ∑ i, d i*b i
  let upper := ∑ i, |d i|
  let M := upper - benchmark + 1
  have h₀ : benchmark ≤ upper := by
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hb.1 i).1).trans
      ((mul_le_mul_of_nonneg_left (hb.1 i).2 (abs_nonneg _)).trans_eq (mul_one _))
  have hM : 0 ≤ M := by unfold M; linarith only [h₀]
  let d' := fun i => d i - if b i = 0 then M else 0
  obtain ⟨y,hy⟩ := signed_join hg hb d'
  have heq : (∑ i, d' i*b i) = benchmark := by
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : b i = 0 <;> simp [d',hi]
  rw [heq] at hy
  have upper' (i : I) : (if y (r i) = 1 then d' i else 0) ≤ |d i| := by
    split
    · unfold d'
      split <;> linarith only [hM,le_abs_self (d i)]
    · exact abs_nonneg _
  have zeroes : ∀ i, b i = 0 → y (r i) = 0 := by
    intro i hi
    by_contra hn
    have hit := (binary _).resolve_left hn
    have hsum : (∑ j, if y (r j) = 1 then d' j else 0) ≤
        ∑ j, (|d j| - if j = i then M else 0) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hji : j = i
      · subst j
        simp only [hit,d',hi,↓reduceIte]
        exact sub_le_sub_right (le_abs_self _) _
      · rw [ite_eq_right hji,sub_zero]; exact upper' j
    rw [sum_sub_distrib] at hsum
    have contradiction : benchmark ≤ upper - M := by simpa [upper] using hy.trans hsum
    unfold M at contradiction
    linarith only [contradiction]
  refine ⟨y,zeroes,hy.trans (sum_le_sum ?_)⟩
  intro i _
  by_cases hi : b i = 0
  · simp [zeroes i hi,bit]
  · simp [d',hi,bit,mul_ite]

theorem factor_functional (π : A →ₗ[F] B) (y : A →ₗ[F] F)
    (hk : LinearMap.ker π ≤ LinearMap.ker y) :
    ∃ f : B →ₗ[F] F, ∀ a, f (π a) = y a := by
  let aug := π.prod y
  have bad : (0,1) ∉ LinearMap.range aug := by
    rintro ⟨a,h⟩
    have h₁ : π a = 0 := congrArg Prod.fst h
    have h₂ : y a = 1 := congrArg Prod.snd h
    exact one_ne_zero (h₂.symm.trans (LinearMap.mem_ker.mp (hk (LinearMap.mem_ker.mpr h₁))))
  obtain ⟨g,hg,hker⟩ := Submodule.exists_le_ker_of_notMem bad
  have g1 : g (0,1) = 1 := (binary _).resolve_left hg
  refine ⟨g.comp (LinearMap.inl F B F),fun a => ?_⟩
  have gh : g (π a,y a) = 0 :=
    LinearMap.mem_ker.mp (hker (show (π a,y a) ∈ LinearMap.range aug from ⟨a,rfl⟩))
  rw [LinearMap.comp_apply,LinearMap.inl_apply]
  rcases binary (y a) with h|h
  · rw [h] at gh ⊢
    exact gh
  · rw [h] at gh ⊢
    have hsum : g (π a,0)+1 = 0 := by
      rw [← g1,← map_add]
      simpa using gh
    rcases binary (g (π a,0)) with he|he
    · rw [he,zero_add] at hsum
      exact False.elim (one_ne_zero hsum)
    · exact he


/-- A linear image is obtained by prescribing ordinary rows to be zero
when those rows generate its kernel. -/
def Generated (raw : I → A) (π : A →ₗ[F] B) : Prop :=
  LinearMap.ker π ≤ Submodule.span F {a | ∃ i, raw i = a ∧ π (raw i) = 0}

theorem projected_two_thirds {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (π : A →ₗ[F] B) (hgen : Generated raw π)
    (d : I → ℝ) :
    ∃ f : B →ₗ[F] F,
      (∑ i, d i*imagePrice (π (raw i))) ≤ ∑ i, d i*bit (f (π (raw i))) := by
  obtain ⟨y,hzero,hscore⟩ := signed_with_zeroes hg (image_constraints raw π) d
  have hk : LinearMap.ker π ≤ LinearMap.ker y := by
    refine hgen.trans (Submodule.span_le.mpr ?_)
    rintro a ⟨i,rfl,hi⟩
    exact LinearMap.mem_ker.mpr (hzero i (by simp [imagePrice,hi]))
  obtain ⟨f,hf⟩ := factor_functional π y hk
  refine ⟨f,?_⟩
  simp_rw [hf]
  exact hscore

variable {J : Type} [Fintype J]

def collect (pick : J → I) (w : J → ℝ) (i : I) :=
  ∑ j, if pick j = i then w j else 0

theorem collect_sum (pick : J → I) (w : J → ℝ) (g : I → ℝ) :
    (∑ i, collect pick w i*g i) = ∑ j, w j*g (pick j) := by
  simp only [collect,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

/-- Any family of nonzero images of ordinary rows can be priced with a
single join. Multiplicity in the family and arbitrary signs are allowed. -/
theorem projected_family {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (π : A →ₗ[F] B) (hgen : Generated raw π)
    (family : J → B) (hn : ∀ j, family j ≠ 0)
    (represented : ∀ j, ∃ i, π (raw i) = family j) (w : J → ℝ) :
    ∃ f : B →ₗ[F] F, (∑ j, w j*(2/3)) ≤ ∑ j, w j*bit (f (family j)) := by
  choose pick hp using represented
  obtain ⟨f,hf⟩ := projected_two_thirds hg π hgen (collect pick w)
  rw [collect_sum pick w (fun i => imagePrice (π (raw i))),
      collect_sum pick w (fun i => bit (f (π (raw i))))] at hf
  refine ⟨f,?_⟩
  simpa only [hp,imagePrice,hn,↓reduceIte] using hf

/-- The common selection condition of the second and third procedures.
For a zero mask bit, the row must vanish or coincide with an ordinary
row in the quotient. No condition is imposed for mask bit one. -/
def Exposed (raw : I → A) (r : J → A) (x : A →ₗ[F] F) (π : A →ₗ[F] B) : Prop :=
  ∀ j, x (r j) = 0 → π (r j) ≠ 0 → ∃ i, π (raw i) = π (r j)

/-- Derivation of the quotient comparison directly from the original
ordinary system. No graph-minor witness for the quotient is needed. -/
theorem quotient_from_ordinary {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (r : J → A) (x : A →ₗ[F] F)
    (π : A →ₗ[F] B) (hgen : Generated raw π) (hrep : Exposed raw r x π) (w : J → ℝ) :
    ∃ y : A →ₗ[F] F, (∀ a, π a = 0 → y a = 0) ∧
      (∑ j, w j * maskPrice (x (r j)) (π (r j))) ≤
        (score r w y + score r w (x+y))/2 := by
  have rep : ∀ t : ↥(active r x π), ∃ i, π (raw i) = t.val := by
    intro t
    obtain ⟨hn,j,hj,he⟩ := mem_active.mp t.property
    rw [← he] at hn ⊢
    exact hrep j hj hn
  obtain ⟨f,hf⟩ := projected_family hg π hgen (fun t : ↥(active r x π) => t.val)
    (fun t => (mem_active.mp t.property).1) rep (grouped r x π w)
  rw [grouped_sum r x π w (fun _ => 2/3),grouped_sum r x π w (fun a => bit (f a))] at hf
  refine ⟨f.comp π,fun a ha => by simp [ha],?_⟩
  have hrow := sum_congr (s₁ := univ) rfl (fun j _ =>
    row_difference (x (r j)) (π (r j)) (w j) f)
  simp only [sum_sub_distrib,← sum_div,sum_add_distrib] at hrow
  simp only [score,LinearMap.comp_apply,LinearMap.add_apply]
  linarith only [hf,hrow]


/-! ## Specialization to the marked pairs of the paper -/

def pins (raw : I → A) (S : Finset I) : Submodule F A :=
  Submodule.span F (raw '' (S : Set I))

omit [Fintype I] in
theorem pinned (raw : I → A) (S : Finset I) {i : I} (hi : i ∈ S) :
    raw i ∈ pins raw S :=
  Submodule.subset_span ⟨i,hi,rfl⟩

omit [Fintype I] in
theorem generated_pins (raw : I → A) (S : Finset I) :
    Generated raw (pins raw S).mkQ := by
  unfold Generated
  rw [Submodule.ker_mkQ]
  refine Submodule.span_le.mpr ?_
  rintro a ⟨i,hi,rfl⟩
  apply Submodule.subset_span
  exact ⟨i,rfl,(Submodule.Quotient.mk_eq_zero _).mpr (pinned raw S hi)⟩

def marked (raw : I → A) (p v : J → I) (j : J) : A := raw (p j) + raw (v j)
def augmented (raw : I → A) (p v : J → I) : I ⊕ J → A :=
  Sum.elim raw (marked raw p v)

/-- Each zero-mask group either has a pinned slot or already has a
representative (possibly zero) modulo the final selected span. -/
def Selection (raw : I → A) (p v : J → I) (x : A →ₗ[F] F) (S : Finset I) : Prop :=
  ∀ j, x (marked raw p v j) = 0 →
    p j ∈ S ∨ v j ∈ S ∨ marked raw p v j ∈ pins raw S ∨
      ∃ i, raw i - marked raw p v j ∈ pins raw S

omit [Fintype I] [Fintype J] in
theorem exposed_of_selection (raw : I → A) (p v : J → I) (x : A →ₗ[F] F)
    (S : Finset I) (h : Selection raw p v x S) :
    Exposed raw (augmented raw p v) x (pins raw S).mkQ := by
  intro t hx hn
  cases t with
  | inl i => exact ⟨i,rfl⟩
  | inr j =>
    change (pins raw S).mkQ (marked raw p v j) ≠ 0 at hn
    change ∃ i, (pins raw S).mkQ (raw i) = (pins raw S).mkQ (marked raw p v j)
    rcases h j hx with hp|hv|hzero|⟨i,he⟩
    · have hq : (pins raw S).mkQ (raw (p j)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (pinned raw S hp)
      exact ⟨v j,by rw [marked,map_add,hq,zero_add]⟩
    · have hq : (pins raw S).mkQ (raw (v j)) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).mpr (pinned raw S hv)
      exact ⟨p j,by rw [marked,map_add,hq,add_zero]⟩
    · exact False.elim (hn ((Submodule.Quotient.mk_eq_zero _).mpr hzero))
    · exact ⟨i,(Submodule.Quotient.eq _).mpr he⟩

def selectionPrice (L : Submodule F A) (x : A →ₗ[F] F) (a : A) : ℝ :=
  let J₀ : ℝ := if x a = 0 then 1 else 0
  let collapsed : ℝ := if a ∈ L then 1 else 0
  1/2+J₀/6-2/3*J₀*collapsed

theorem selection_price_eq (L : Submodule F A) (x : A →ₗ[F] F) (a : A) :
    selectionPrice L x a = maskPrice (x a) (L.mkQ a) := by
  simp only [selectionPrice,maskPrice,Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]

/-- The two output functionals of the common construction. This allows
arbitrary signed weights on ordinary rows and marks. Cographicity is
required only of the original ordinary rows. -/
theorem marked_quotient {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (p v : J → I) (x : A →ₗ[F] F)
    (S : Finset I) (h : Selection raw p v x S) (w : I ⊕ J → ℝ) :
    ∃ y : A →ₗ[F] F, (∀ i ∈ S, y (raw i) = 0) ∧
      (∑ t, w t * selectionPrice (pins raw S) x (augmented raw p v t)) ≤
        (score (augmented raw p v) w y + score (augmented raw p v) w (x+y))/2 := by
  obtain ⟨y,hzero,hscore⟩ := quotient_from_ordinary hg (augmented raw p v) x
    (pins raw S).mkQ (generated_pins raw S) (exposed_of_selection raw p v x S h) w
  refine ⟨y,fun i hi => hzero _ ((Submodule.Quotient.mk_eq_zero _).mpr (pinned raw S hi)),?_⟩
  simp_rw [selection_price_eq]
  exact hscore

/-- The larger actual score has at least the price from equation (13.8) (`sig:quotient`). -/
theorem marked_selection_score {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (p v : J → I) (x : A →ₗ[F] F)
    (S : Finset I) (h : Selection raw p v x S) (w : I ⊕ J → ℝ) :
    ∃ y : A →ₗ[F] F, (∑ t, w t * selectionPrice (pins raw S) x (augmented raw p v t)) ≤
        score (augmented raw p v) w y := by
  obtain ⟨y,-,hy⟩ := marked_quotient hg p v x S h w
  rcases le_total (score (augmented raw p v) w y) (score (augmented raw p v) w (x+y)) with h|h
  · exact ⟨x+y,by linarith only [hy,h]⟩
  · exact ⟨y,by linarith only [hy,h]⟩

/-- The rational statement of the signed join inequality. -/
theorem signed_join_rat {G : MGraph V E} {edge : E ↪ I} {r : I → A}
    (hg : Cographic G edge r) (b d : I → ℚ) (hb : CutConstraints r (fun i => b i)) :
    ∃ y : A →ₗ[F] F, (∑ i, d i*b i) ≤ ∑ i, if y (r i) = 1 then d i else 0 := by
  obtain ⟨y,hy⟩ := signed_join hg hb (fun i => d i)
  refine ⟨y,?_⟩
  apply (Rat.cast_le (K := ℝ)).mp
  push_cast
  simpa only [apply_ite,Rat.cast_zero] using hy



/-! ## Oriented linearization for the first comparison -/

/-- Value when the mask hits the row, plus the selected contribution
when the mask misses. -/
def maskedValue (a : F) (s : ℝ) := if a = 0 then s else 1/2

theorem masked_identity (a b : F) :
    maskedValue a (bit b) = (bit b+bit (a+b))/2 := by
  have h₁ : (1+1:F) = 0 := by decide +kernel
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    norm_num [bit,maskedValue,ha,hb,h₁]

theorem linearized (a b : F) : bit a - bit b ≤ bit (a+b) := by
  have h₁ : (1+1:F) = 0 := by decide +kernel
  rcases binary a with ha|ha <;> rcases binary b with hb|hb <;>
    norm_num [bit,ha,hb,h₁]

def maskedWeight (r : I → A) (x : A →ₗ[F] F) (w : I → ℝ) (i : I) :=
  if x (r i) = 0 then w i else 0

def linearPrice (raw : I → A) (p v : J → I) (x : A →ₗ[F] F)
    (w : I → ℝ) (m : J → ℝ) (b : I → ℝ) :=
  (∑ i, w i*maskedValue (x (raw i)) (b i)) +
  (∑ j, m j*maskedValue (x (marked raw p v j)) (b (p j)-b (v j)))

theorem masked_difference (r : I → A) (x : A →ₗ[F] F) (w g f : I → ℝ) :
    (∑ i, w i*maskedValue (x (r i)) (g i)) -
    (∑ i, w i*maskedValue (x (r i)) (f i)) =
      ∑ i, maskedWeight r x w i*(g i-f i) := by
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : x (r i) = 0 <;> simp [maskedValue,maskedWeight,h,mul_sub]

theorem maximize_linear_price {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (p v : J → I) (x : A →ₗ[F] F)
    (w : I → ℝ) (m : J → ℝ) {b : I → ℝ} (hb : CutConstraints raw b) :
    ∃ y : A →ₗ[F] F, linearPrice raw p v x w m b ≤
      linearPrice raw p v x w m (fun i => bit (y (raw i))) := by
  let d := maskedWeight raw x w
  let c := maskedWeight (marked raw p v) x m
  let d' := fun i => d i + collect p c i - collect v c i
  obtain ⟨y,hy⟩ := signed_join hg hb d'
  let f := fun i => bit (y (raw i))
  have h : (∑ i, d' i*b i) ≤ ∑ i, d' i*f i := by
    simpa only [f,bit,mul_ite,mul_one,mul_zero] using hy
  have hsum (g : I → ℝ) : (∑ i, d' i*g i) =
      (∑ i, d i*g i) + ∑ j, c j*(g (p j)-g (v j)) := by
    simp only [d',sub_mul,add_mul,sum_sub_distrib,sum_add_distrib,collect_sum,mul_sub]
    ring
  rw [hsum,hsum] at h
  refine ⟨y,?_⟩
  have h₁ := masked_difference raw x w b f
  have h₂ := masked_difference (marked raw p v) x m
    (fun j => b (p j)-b (v j)) (fun j => f (p j)-f (v j))
  rw [show (fun i => bit (y (raw i))) = f from rfl]
  unfold linearPrice
  unfold d c at h
  simp only [mul_sub,sum_sub_distrib] at h h₁ h₂
  linarith only [h,h₁,h₂]

theorem first_comparison {G : MGraph V E} {edge : E ↪ I} {raw : I → A}
    (hg : Cographic G edge raw) (p v : J → I) (x : A →ₗ[F] F)
    (w : I → ℝ) (m : J → ℝ) (hm : ∀ j, 0 ≤ m j)
    {b : I → ℝ} (hb : CutConstraints raw b) :
    ∃ y : A →ₗ[F] F, linearPrice raw p v x w m b ≤
      (score (augmented raw p v) (Sum.elim w m) y +
       score (augmented raw p v) (Sum.elim w m) (x+y))/2 := by
  obtain ⟨y,hy⟩ := maximize_linear_price hg p v x w m hb
  refine ⟨y,hy.trans ?_⟩
  have hmark : (∑ j, m j*maskedValue (x (marked raw p v j))
        (bit (y (raw (p j)))-bit (y (raw (v j))))) ≤
      ∑ j, m j*maskedValue (x (marked raw p v j)) (bit (y (marked raw p v j))) := by
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hm j)
    unfold maskedValue
    split
    · rw [marked,map_add]
      exact linearized _ _
    · exact le_rfl
  unfold linearPrice
  refine le_trans (add_le_add le_rfl hmark) ?_
  simp only [masked_identity,score,Fintype.sum_sum_type,augmented,Sum.elim_inl,Sum.elim_inr,
    LinearMap.add_apply,mul_div_assoc',mul_add,sum_add_distrib,← sum_div]
  exact le_of_eq (by ring)

end Reservations.Parity

