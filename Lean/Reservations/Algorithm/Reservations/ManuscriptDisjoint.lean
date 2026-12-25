import Reservations.ManuscriptScan

/-!
# Disjoint witness events for a double representation in §13
-/
noncomputable section
namespace Reservations.Selection.System.Descending
open Finset Parity Classical
set_option maxHeartbeats 1200000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A}
    (δ : D.Descending) (hh : D.Distinct) [Fintype J]

def Separate (a b : A) : Prop :=
  ∀ ω x s, ¬(D.FallsR (D.paperRule (δ.tests hh ω)) x s a ∧
    D.FallsR (D.paperRule (δ.tests hh ω)) x s b)

theorem swap {a b : A} (H : δ.Separate hh a b) : δ.Separate hh b a :=
  fun ω x s h => H ω x s h.symm

theorem partners (i : J) (d : Bool) : δ.Separate hh (D.value i d) (D.value i (!d)) := by
  intro ω x s h
  rw [D.slotR_iff,D.slotR_iff] at h
  have he := h.1.2.symm.trans h.2.2
  cases d <;> contradiction

theorem pair {j i k : J} {d c : Bool} (hd : D.Double j) (_lt : D.ht k < D.ht i)
    (rep : D.mark j = D.value i d + D.value k c) :
    δ.Separate hh (D.value i d) (D.value k c) := by
  intro ω x s h
  obtain ⟨a,b,r,u,v,w,lb,lr,hl,hr⟩ := hd
  have hH : D.value a u + D.value b v ∈ δ.H := hl ▸ δ.marks j
  apply D.double_survivesM x s δ.toDescentM (δ.tests hh ω) (δ.pass hh ω).hopp u v w lb lr hH
    (hl.symm.trans hr)
  rw [← hl,rep]
  exact add_mem h.1 h.2

theorem veto {i k : J} {c : Bool} (lt : D.ht k < D.ht i)
    (he : ({D.value k c} : Finset A) ∈ D.commonTests i) (d : Bool) :
    δ.Separate hh (D.value i d) (D.value k c) := by
  intro ω x s h
  have hi := ((D.slotR_iff _ x s i d).mp h.1).1.2.2.1 _ he
  have below : D.Below (D.ht i) (D.value k c) :=
    fun t ht => (D.top k c).1 t (lt.trans_le ht)
  have hF := (D.stableR (D.paperRule (δ.tests hh ω)) x s below (D.bound i).le).mp h.2
  apply hi
  intro a ha
  rw [mem_singleton.mp (Finset.mem_coe.mp ha)]
  exact hF

theorem lower_veto {j : J} (h : D.Doubled j) (single : ¬D.Double h.i) (d : Bool) :
    δ.Separate hh (D.value h.i d) (D.value h.k h.b) ∧
    δ.Separate hh (D.value h.i d) (D.value h.l h.c) := by
  have lt := h.order
  rw [ite_eq_right single] at lt
  let q : D.SinglePair h.i := ⟨h.k,h.l,h.b,h.c,lt,h.lt',h.parent,single⟩
  exact ⟨δ.veto hh h.lt (D.mem_common.mpr (.inr (.inr ⟨q,.inl rfl⟩))) d,
    δ.veto hh h.lt' (D.mem_common.mpr (.inr (.inr ⟨q,.inr rfl⟩))) d⟩

end Reservations.Selection.System.Descending
