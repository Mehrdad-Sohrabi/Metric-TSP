import Reservations.SpokeAdvanceEarlyIntegral
import Reservations.SpokeAdvanceEarlySplit
import Mathlib.Combinatorics.Hall.Finite
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-!
# Distinct cheap components for the remaining sites in §12

At each level, charge the portion of the total mass entering a cheap
prefix component that is above two, in proportion to the contributions.
What remains at any component is at most two. A site whose bill is
still positive has strictly more than two remaining units. Strict Hall
then gives a forest connecting two different cheap pieces per site.

The chosen endpoints are cheap contacts, possibly of the same member.
The argument by itself does not give a connector comparison for the
resulting forest.
-/
noncomputable section
namespace Reservations.Assembly.Discount.Cutoff.Early.Concentration
open TSPGap Finset Classical RecursiveTSP RecursiveTSP.Price RecursiveTSP.Pricing
open Bands.Schedules Spokes PriceIntervals
set_option maxHeartbeats 450000
set_option maxRecDepth 8400
variable {n : ℕ} {c x : Vec n} {d : Bands c x} {hx : x ∈ subtourLP n}
  {L : d.Schedules hx} {T : Labels n} {i r : Fin L.m}
  {j k : ℤ} {a b : Cell} {t s : ℝ} {J : Finset ℤ}
  {U V K : Piece n} {S : Finset (Fin L.m)}

def row (L : d.Schedules hx) (j : ℤ) :=
  univ.filter fun i => (L.site i).level = j

theorem in_row : i ∈ row L j ↔ (L.site i).level = j := by simp [row]

def positive (L : d.Schedules hx) (i : Fin L.m) :=
  (neighbors L i).filter fun V => 0 < (L.site i).load (L.step i) V

def group (L : d.Schedules hx) (i : Fin L.m) :=
  (positive L i).image (part L (base L i))

def amount (L : d.Schedules hx) (i : Fin L.m) (K : Piece n) :=
  ∑ V ∈ (positive L i).filter (fun V => part L (base L i) V = K),
    (L.site i).load (L.step i) V

def totalAt (L : d.Schedules hx) (j : ℤ) (K : Piece n) :=
  ∑ i ∈ row L j, amount L i K

def kept (m : ℝ) := if m ≤ 2 then 1 else 2/m

def share (L : d.Schedules hx) (i : Fin L.m) (K : Piece n) :=
  amount L i K * kept (totalAt L (L.site i).level K)

def usable (L : d.Schedules hx) (i : Fin L.m) :=
  ∑ K ∈ group L i, share L i K

def levy (L : d.Schedules hx) (i : Fin L.m) := mass L i - usable L i

theorem kept_range (m : ℝ) : 0 ≤ kept m ∧ kept m ≤ 1 := by
  rw [kept]
  split
  · exact ⟨zero_le_one,le_rfl⟩
  next h =>
    have h₀ : 0 < m := lt_trans (by norm_num) (lt_of_not_ge h)
    exact ⟨div_nonneg (by norm_num) h₀.le,(div_le_one h₀).mpr (lt_of_not_ge h).le⟩

theorem kept_eq (m : ℝ) : m * kept m = min m 2 := by
  rw [kept]
  split
  next h => rw [mul_one,min_eq_left h]
  next h =>
    have h₀ : 0 < m := lt_trans (by norm_num) (lt_of_not_ge h)
    rw [min_eq_right (lt_of_not_ge h).le,mul_div_cancel₀ _ h₀.ne']

theorem amount_nn (L : d.Schedules hx) (i : Fin L.m) (K : Piece n) :
    0 ≤ amount L i K :=
  sum_nonneg fun _ hv => (mem_filter.mp (mem_filter.mp hv).1).2.le

theorem share_nn (L : d.Schedules hx) (i : Fin L.m) (K : Piece n) :
    0 ≤ share L i K := mul_nonneg (amount_nn L i K) (kept_range _).1

theorem amount_zero (off : K ∉ group L i) : amount L i K = 0 := by
  apply sum_eq_zero
  intro V hV
  obtain ⟨hp,hk⟩ := mem_filter.mp hV
  exact (off (mem_image.mpr ⟨V,hp,hk⟩)).elim

theorem amount_total (L : d.Schedules hx) (i : Fin L.m) :
    ∑ K ∈ group L i, amount L i K = mass L i := by
  have eq : ∑ V ∈ positive L i, (L.site i).load (L.step i) V = mass L i := by
    refine sum_subset (filter_subset _ _) fun V hv nh => ?_
    exact le_antisymm (not_lt.mp fun h => nh (mem_filter.mpr ⟨hv,h⟩))
      (add_nonneg ((L.site i).link_nn hx _ _) ((L.site i).link_nn hx _ _))
  rw [← eq]
  exact sum_fiberwise_of_maps_to (g:=part L (base L i))
    (fun V h => mem_image_of_mem _ h) _

theorem levy_nn (L : d.Schedules hx) (i : Fin L.m) : 0 ≤ levy L i := by
  rw [levy,← amount_total]
  exact sub_nonneg.mpr (sum_le_sum fun K _ =>
    mul_le_of_le_one_right (amount_nn L i K) (kept_range _).2)

theorem share_total (L : d.Schedules hx) (j : ℤ) (K : Piece n) :
    ∑ i ∈ row L j, share L i K = min (totalAt L j K) 2 := by
  rw [← kept_eq,totalAt,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [share,in_row.mp hi,totalAt]

theorem strict_hall (hs : S ⊆ row L j) (ne : S.Nonempty)
    (alive : ∀ i ∈ S, 2 < usable L i) :
    S.card < (S.biUnion (group L)).card := by
  let A := S.biUnion (group L)
  have h : ∑ i ∈ S, usable L i ≤ ∑ _K ∈ A, (2:ℝ) := by
    calc
      _ ≤ ∑ i ∈ S, ∑ K ∈ A, share L i K :=
        sum_le_sum fun i hi => sum_le_sum_of_subset_of_nonneg
          (subset_biUnion_of_mem _ hi) fun _ _ _ => share_nn L i _
      _ = ∑ K ∈ A, ∑ i ∈ S, share L i K := sum_comm
      _ ≤ _ := by
        refine sum_le_sum fun K _ => ?_
        exact (sum_le_sum_of_subset_of_nonneg hs fun _ _ _ => share_nn L _ K).trans
          ((share_total L j K).trans_le (min_le_right _ _))
  have h' := (sum_lt_sum_of_nonempty ne alive).trans_le h
  simp only [sum_const,nsmul_eq_mul] at h'
  have hc : (S.card:ℝ) < A.card := by linarith only [h']
  exact_mod_cast hc

section Forest
variable {α β : Type*} [DecidableEq α] [DecidableEq β] {G : α → Finset β}
  {A : Finset α}

theorem orient (f : α → β)
    (h : ∀ S ⊆ A, S.Nonempty → S.card < (S.biUnion G).card) :
    ∃ g : α → β, ∃ r : α → ℕ, ∀ i ∈ A, g i ∈ G i ∧
      ∀ k ∈ A, g i = f k → r k < r i := by
  induction A using Finset.strongInductionOn with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with rfl|ne
    · exact ⟨f,fun _ => 0,by simp⟩
    have fresh : ¬ A.biUnion G ⊆ A.image f :=
      fun sub => (h A (Subset.refl _) ne).not_ge ((card_le_card sub).trans card_image_le)
    obtain ⟨B,hB,hfresh⟩ := not_subset.mp fresh
    obtain ⟨i,hi,hBi⟩ := mem_biUnion.mp hB
    obtain ⟨g,r,plan⟩ := ih (A.erase i) (erase_ssubset hi)
      (fun S sub => h S (sub.trans (erase_subset _ _)))
    refine ⟨fun k => if k = i then B else g k,
      fun k => if k = i then 0 else r k + 1,?_⟩
    intro k hk
    by_cases eq : k = i
    · subst k
      simp only [ite_true]
      exact ⟨hBi,fun u hu e => (hfresh (mem_image.mpr ⟨u,hu,e.symm⟩)).elim⟩
    simp only [ite_eq_right eq]
    obtain ⟨h₁,h₂⟩ := plan k (mem_erase.mpr ⟨eq,hk⟩)
    refine ⟨h₁,?_⟩
    intro u hu e
    by_cases eu : u = i
    · rw [ite_eq_left eu]
      exact Nat.zero_lt_succ _
    rw [ite_eq_right eu]
    exact Nat.succ_lt_succ (h₂ u (mem_erase.mpr ⟨eu,hu⟩) e)

theorem forest [Inhabited β]
    (h : ∀ S ⊆ A, S.Nonempty → S.card < (S.biUnion G).card) :
    ∃ f g : α → β, ∃ r : α → ℕ, Set.InjOn f A ∧
      ∀ i ∈ A, f i ∈ G i ∧ g i ∈ G i ∧ ∀ k ∈ A, g i = f k → r k < r i := by
  have mh : ∀ S : Finset ↥A, S.card ≤ (S.biUnion fun i => G i.val).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl|ne
    · simp
    let Q := S.image Subtype.val
    have sub : Q ⊆ A := by
      intro i hi
      obtain ⟨v,_,rfl⟩ := mem_image.mp hi
      exact v.property
    have extn : Q.biUnion G ⊆ S.biUnion (fun i => G i.val) := by
      intro b hb
      obtain ⟨i,hi,hb⟩ := mem_biUnion.mp hb
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      exact mem_biUnion.mpr ⟨v,hv,hb⟩
    have count : S.card = Q.card := (card_image_of_injective S Subtype.val_injective).symm
    exact count.trans_le ((h Q sub (ne.image _)).le.trans (card_le_card extn))
  obtain ⟨F,hF,pick⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (fun i : ↥A => G i.val)).mp mh
  let f := fun i => if e : i ∈ A then F ⟨i,e⟩ else default
  obtain ⟨g,r,good⟩ := orient f h
  refine ⟨f,g,r,?_,?_⟩
  · intro i hi k hk he
    change i ∈ A at hi
    change k ∈ A at hk
    dsimp only [f] at he
    rw [dite_eq_left hi,dite_eq_left hk] at he
    exact congrArg Subtype.val (hF he)
  intro i hi
  have he : f i = F ⟨i,hi⟩ := dif_pos hi
  exact ⟨he.symm ▸ pick ⟨i,hi⟩,(good i hi).1,(good i hi).2⟩

end Forest

theorem distinct (hs : S ⊆ row L j) (alive : ∀ i ∈ S, 2 < usable L i) :
    ∃ f g : Fin L.m → Piece n, ∃ r : Fin L.m → ℕ, Set.InjOn f S ∧
      ∀ i ∈ S, f i ∈ group L i ∧ g i ∈ group L i ∧
        ∀ k ∈ S, g i = f k → r k < r i :=
  forest fun A sub ne => strict_hall (sub.trans hs) ne fun i hi => alive i (sub hi)

end Reservations.Assembly.Discount.Cutoff.Early.Concentration
