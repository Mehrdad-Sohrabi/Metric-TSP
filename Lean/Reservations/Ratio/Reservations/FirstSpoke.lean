import Reservations.SpokeSchedule
import Mathlib.Data.Fin.Tuple.Sort

/-! # Existence of the ordered first-price switch schedule -/
noncomputable section
namespace Reservations.Spokes.Network
open TSPGap Finset Classical
set_option maxHeartbeats 1800000
variable {ι κ : Type*} {k : ℕ} {h : ℝ} (N : Network ι κ k h)

def through (K : κ) (s : ℝ) :=
  ∑ i ∈ N.contacts.filter (fun i => N.part i = K), if N.premium i ≤ s then N.v i else 0

def degreeAt (K : κ) (s : ℝ) : ℝ :=
  ∑ i ∈ N.forest.filter (fun i => N.part i = K), if N.premium i ≤ s then 1 else 0

def Due (K : κ) (s : ℝ) := 0.734*N.degreeAt K s + N.loss K < N.through K s

def tickets (K : κ) := N.contacts.filter fun i =>
  N.part i = K ∧ N.premium i < h ∧ N.Due K (N.premium i)

def called := N.pieces.filter fun K => (N.tickets K).Nonempty

def first (K : κ) :=
  if h : (N.tickets K).Nonempty then (N.tickets K).inf' h N.premium else 0

theorem found {K : κ} (hK : K ∈ N.called) :
    ∃ i ∈ N.contacts, N.part i = K ∧ N.first K = N.premium i ∧ N.first K < h ∧ N.Due K (N.first K) := by
  have a := (mem_filter.mp hK).2
  obtain ⟨i,hi,he⟩ := exists_min_image _ N.premium a
  have eq : N.first K = N.premium i := by
    rw [first,dite_eq_left a]
    exact le_antisymm (inf'_le _ hi) (le_inf' _ _ he)
  obtain ⟨hi,h₁,h₂,h₃⟩ := mem_filter.mp hi
  rw [eq]
  exact ⟨i,hi,h₁,rfl,h₂,h₃⟩

theorem trigger {K : κ} (hK : K ∈ N.pieces) (nn : 0 ≤ N.loss K)
    {t : ℝ} (ht : t ≤ h) (big : 0.734*N.deg K t + N.loss K < N.mass K t) :
    K ∈ N.called ∧ N.first K < t := by
  let F := N.contacts.filter fun i => N.part i = K ∧ N.premium i < t
  have ne : F.Nonempty := by
    by_contra hg
    have eq : N.mass K t = 0 := by
      refine sum_eq_zero fun i hi => ?_
      obtain ⟨hi,eq⟩ := mem_filter.mp hi
      exact ite_eq_right fun hp => hg ⟨i,mem_filter.mpr ⟨hi,eq,hp⟩⟩
    have hd : 0 ≤ N.deg K t := sum_nonneg fun _ _ => ite_nonneg zero_le_one le_rfl
    linarith only [hd,nn,big,eq]
  obtain ⟨i,hi,he⟩ := exists_max_image _ N.premium ne
  obtain ⟨hi,hk,hp⟩ := mem_filter.mp hi
  have eq (j) (hj : j ∈ N.contacts) (hj' : N.part j = K) :
      N.premium j < t ↔ N.premium j ≤ N.premium i :=
    ⟨fun h => he j (mem_filter.mpr ⟨hj,hj',h⟩),fun h => h.trans_lt hp⟩
  have hm : N.mass K t = N.through K (N.premium i) :=
    sum_congr rfl fun j hj => by simp only [lowWeight,eq j (mem_filter.mp hj).1 (mem_filter.mp hj).2]
  have hd : N.deg K t = N.degreeAt K (N.premium i) :=
    sum_congr rfl fun j hj => by
      simp only [lowWeight,eq j (N.among (mem_filter.mp hj).1) (mem_filter.mp hj).2]
  rw [hm,hd] at big
  have tk : i ∈ N.tickets K := mem_filter.mpr ⟨hi,hk,hp.trans_le ht,big⟩
  have htk : (N.tickets K).Nonempty := ⟨i,tk⟩
  refine ⟨mem_filter.mpr ⟨hK,htk⟩,?_⟩
  rw [first,dite_eq_left htk]
  exact (inf'_le _ tk).trans_lt hp

def line : Fin N.called.card ≃ ↥N.called :=
  let e := N.called.equivFin.symm
  (Tuple.sort (fun i => N.first (e i))).trans e

def Spans := ∀ i ∈ N.contacts, N.premium i < h →
  ∃ j ∈ N.forest, N.part j = N.part i ∧ N.premium j ≤ N.premium i

def arrange (good : N.Spans) : Network ι κ N.called.card h :=
  { N with
    scheduled := fun j => N.line j
    time := fun j => N.first (N.line j)
    events := fun j => (mem_filter.mp (N.line j).property).1
    start := fun j => by
      obtain ⟨i,hi,_,he,_⟩ := N.found (N.line j).property
      rw [he]
      exact N.nonnegative i hi
    stop := fun j => by
      obtain ⟨_,_,_,_,he,_⟩ := N.found (N.line j).property
      exact he
    degree := fun j => by
      obtain ⟨i,hi,eq,he,hp,_⟩ := N.found (N.line j).property
      rw [he] at hp ⊢
      rw [← eq]
      exact good i hi hp }

theorem timely (good : N.Spans) (nn : ∀ K ∈ N.pieces, 0 ≤ N.loss K) :
    (N.arrange good).Timely := by
  intro K hK t ht big
  obtain ⟨hm,hf⟩ := N.trigger hK (nn _ hK) ht big
  obtain ⟨j,hj⟩ := N.line.surjective ⟨K,hm⟩
  have eq : (N.line j).val = K := congrArg Subtype.val hj
  exact ⟨j,eq,show N.first (N.line j) < t by rw [eq]; exact hf⟩

theorem ordered (good : N.Spans) : Monotone (N.arrange good).time :=
  Tuple.monotone_sort (fun i => N.first (N.called.equivFin.symm i))

theorem one_per_piece (good : N.Spans) : Function.Injective (N.arrange good).scheduled :=
  fun _ _ eq => N.line.injective (Subtype.ext eq)

end Reservations.Spokes.Network
