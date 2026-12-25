import CloudAwardPairOptional
import CloudAwardPairPartner
import CloudAwardPairTable
import Reservations.CloudProvider
set_option linter.concreteInstances false
set_option linter.unusedSectionVars false
variable [scheduleSource : Reservations.Bands.Schedules.Provider]


/-! All two-forced-witness cases in the double-mark acceptance table. -/
noncomputable section
namespace Reservations.Paper.Fair.Search.Select.Award
open Finset Selection Selection.System TSPGap Parity
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 9600
set_option linter.unusedSectionVars false

variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    [Fintype J] {C : Source D} {μ : Mean J A}
    {j i k l r : J} {b c e : Bool} {d : Option A} {a : A}
    (H : FairLaw C μ) (g : D.Regular) (hb : ∀ i,D.Below D.n (D.raw i))


include H g hb
theorem forced (hd : D.Double j) (b : Bool) (hc : (D.forcedW (C.δ.red j b) j).card = 2) :
    ForcedResult C μ j b := by
  let p := (D.doubled C.hh hd).some
  let S := D.forcedW (C.δ.red j b) j
  obtain ⟨r,e,hr,fail⟩ := forced_fails hd b hc
  by_cases partners : S = p.partners
  · apply forced_partners H g hb p
    intro z hz
    rcases fail z hz with ⟨y,hy,hf⟩|⟨hn,_⟩|⟨⟨hk,hb⟩,⟨hl,hc⟩⟩
    · change y ∈ S at hy
      rw [partners] at hy
      simp only [Doubled.partners,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl <;> exact .inl ⟨hz.1,(D.falls_designP _ hf).1⟩
    · exact (hn partners).elim
    by_cases x : dry D p.i z
    · exact .inl ⟨hz.1,x⟩
    exact .inr ⟨⟨⟨⟨⟨hz.1,hk⟩,hl⟩,x⟩,hb⟩,hc⟩
  have main {k i : J} {c d : Bool} (ki : k ≠ i)
      (hk : D.ht k < D.ht j) (hi : D.ht i < D.ht j)
      (eq : S = {D.value k c,D.value i d})
      (cov : ∀ z, wants D p.k p.b z ∧ wants D p.l p.c z → wants D k c z)
      (sep : ∀ l, D.NoComplement j l → D.NoLowerPair j l →
        D.mark k + D.mark i ≠ D.mark l ∧ D.mark k + D.mark i ≠ D.mark j + D.mark l)
      (free : ∀ a, Free D j a → D.mark k ≠ a + D.mark j ∧ D.mark i ≠ a + D.mark j) :
      ForcedResult C μ j b := by
    apply forced_optional (c:=c) (e:=d) (u:=e) H g hb ki hk hi hr sep free
    intro z hz
    rcases fail z hz with ⟨y,hy,hf⟩|⟨_,he⟩|hw
    · change y ∈ S at hy
      rw [eq,mem_insert,mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact .inl ⟨hz.1,.inl (D.falls_designP _ hf)⟩
      exact .inl ⟨hz.1,.inr (D.falls_designP _ hf)⟩
    · exact .inr he
    exact .inl ⟨hz.1,.inl (cov _ hw)⟩
  have many : 1 < S.card := by rw [show S.card = 2 from hc]; decide
  have two (y z) (hy : y ∈ S) (hz : z ∈ S) (ne : y ≠ z) : S = {y,z} := by
    refine (eq_of_subset_of_card_le ?_ ?_).symm
    · exact insert_subset hy (singleton_subset_iff.mpr hz)
    rw [show S.card = 2 from hc,card_pair ne]
  have ik := D.ht_ne p.lt
  have il := D.ht_ne p.lt'
  have kj := p.lt.trans p.top
  have lj := p.lt'.trans p.top
  have left (l) (n : D.NoComplement j l) (_ : D.NoLowerPair j l) :
      D.mark p.k + D.mark p.i ≠ D.mark l ∧ D.mark p.k + D.mark p.i ≠ D.mark j + D.mark l :=
    by rw [add_comm (D.mark p.k)]; exact n p.lt p.left
  have right (l) (n : D.NoComplement j l) (_ : D.NoLowerPair j l) :
      D.mark p.l + D.mark p.i ≠ D.mark l ∧ D.mark p.l + D.mark p.i ≠ D.mark j + D.mark l :=
    by rw [add_comm (D.mark p.l)]; exact n p.lt' p.right
  have fi (a) (h : Free D j a) := h.pair ik p.top p.left
  have fk (a) (h : Free D j a) := h.pair ik.symm kj (p.left.trans (add_comm _ _))
  have fl (a) (h : Free D j a) := h.pair il.symm lj (p.right.trans (add_comm _ _))
  by_cases ak : D.value p.k p.b ∈ S
  · obtain ⟨y,hy,ny⟩ := Finset.exists_mem_ne many (D.value p.k p.b)
    rcases forced_four C p b y hy with rfl|rfl|rfl|rfl
    · exact main ik.symm kj p.top (two _ _ ak hy ny.symm) (fun _ h => h.1) left
        (fun a h => ⟨fk a h,fi a h⟩)
    · exact (ny rfl).elim
    · exact main ik.symm kj p.top (two _ _ ak hy ny.symm) (fun _ h => h.1) left
        (fun a h => ⟨fk a h,fi a h⟩)
    exact main p.ne kj lj (two _ _ ak hy ny.symm) (fun _ h => h.1)
      (fun _ _ n => n p) (fun a h => ⟨fk a h,fl a h⟩)
  by_cases al : D.value p.l p.c ∈ S
  · obtain ⟨y,hy,ny⟩ := Finset.exists_mem_ne many (D.value p.l p.c)
    rcases forced_four C p b y hy with rfl|rfl|rfl|rfl
    · exact main il.symm lj p.top (two _ _ al hy ny.symm) (fun _ h => h.2) right
        (fun a h => ⟨fl a h,fi a h⟩)
    · exact (ak hy).elim
    · exact main il.symm lj p.top (two _ _ al hy ny.symm) (fun _ h => h.2) right
        (fun a h => ⟨fl a h,fi a h⟩)
    exact (ny rfl).elim
  apply (partners _).elim
  refine eq_of_subset_of_card_le ?_ (by rw [show S.card = 2 from hc]; exact card_le_two)
  intro y hy
  rcases forced_four C p b y hy with rfl|rfl|rfl|rfl
  · exact mem_insert_self ..
  · exact (ak hy).elim
  · exact mem_insert_of_mem (mem_singleton_self _)
  exact (al hy).elim

end Reservations.Paper.Fair.Search.Select.Award
#print axioms Reservations.Paper.Fair.Search.Select.Award.forced
