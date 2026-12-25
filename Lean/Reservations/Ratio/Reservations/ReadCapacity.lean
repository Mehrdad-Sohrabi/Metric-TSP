import Reservations.Discount
import Reservations.PhaseMeans

noncomputable section
namespace Reservations.Selection.System
open Finset Parity Signed Signed.Table
open scoped Classical
set_option maxHeartbeats 1300000
variable {I J A : Type} [AddCommGroup A] [Module F A] {D : System I J A} {j : J} [Fintype J]

theorem Profile.family_average (p : D.Profile j) (F : D.Family) (reg : D.Regular)
    (hh : D.Distinct) :
    ∀ g, D.mean (p.quoteAt F g) = average p.code (quote p.code g) := by
  by_cases hlo : number p.code < 330
  · have he (g : Data → Bill) : p.quoteAt F g = fun x s => quote p.code g (p.read x s) :=
      funext fun x => funext fun s => p.empty_quote F g x s hlo
    simp only [he]
    exact fun g => p.average_price reg hh (quote p.code g)
  cases p with
  | empty _ => simp [code,number] at hlo
  | single h =>
    simp only [code] at hlo
    split at hlo <;> contradiction
  | double h =>
    have eq : D.kind h.i = 3 := by
      have hi := h.bounds.2.1
      rw [← h.index]
      omega
    have hd : D.Double h.i := by
      by_contra ne
      simp only [kind,ne,ite_false] at eq
      split_ifs at eq <;> contradiction
    cases hq : F h.i with
    | empty no => exact (no (D.double_repr _ hd)).elim
    | single q => exact (q.single hd).elim
    | double q =>
      cases hr : F q.i with
      | empty no =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            padding (historyQuote (double h).code g ((double h).read x s) (h.symbol q x s))/4 := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol]
        simp only [same]
        exact fun g => (h.one_symbol_mean q reg hh (historyQuote (double h).code g)).trans
          (h.quote_identity reg hh g)
      | single r =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            padding (historyQuote (double h).code g ((double h).read x s) (h.symbol q x s))/4 := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol]
        simp only [same]
        exact fun g => (h.one_symbol_mean q reg hh (historyQuote (double h).code g)).trans
          (h.quote_identity reg hh g)
      | double r =>
        have same (g : Data → Bill) :
            (double h).quoteAt F g = fun x s =>
            historyQuote (double h).code g ((double h).read x s)
              (h.symbol q x s) (q.symbol r x s) := by
          funext x s
          simp only [quoteAt,first,next,hq,hr,Doubled.initialSymbol,padding]
          ring
        simp only [same]
        exact fun g => (h.two_symbol_mean q r reg hh (historyQuote (double h).code g)).trans
          (h.quote_identity reg hh g)

def selectSlot (u : Data) (r : Bool) (v : Data) : Bill :=
  if v = u then (if r then ⟨0,0,1⟩ else ⟨0,1,0⟩) else ⟨0,0,0⟩

theorem selected_slot (u : Data) (r : Bool) (v : Data) (l h : ℝ) :
    (selectSlot u r v).evaluate l h = if v = u then (if r then h else l) else 0 := by
  by_cases eq : v = u <;> cases r <;> simp [selectSlot,eq,Bill.evaluate]

theorem selected_average (L : Layout) (u : Data) (r : Bool) :
    8 * average L (quote L (selectSlot u r)) = scaledTotal L u r := by
  rw [quote_mean,sum_eq_single u]
  · rw [selected_slot,ite_eq_left rfl]
    cases r <;> norm_num <;> ring
  · intro v _ ne
    rw [selected_slot,ite_eq_right ne]
  · simp

omit [Fintype J] in
theorem Profile.stage_C (p : D.Profile j) (x : Mask A) (s : J → Bool) (b : Bool) :
    D.stage j b true false x s = ind (p.addr x s = (0,0,p.zero ^^ b)) := by
  rw [p.addr_val,stage]
  have hv : x (D.mark j) = 0 → x (D.value j b) = x (D.value j p.zero) := by
    intro hm
    have eq : x (D.value j true) = x (D.value j false) :=
      add_right_cancel (by rw [← map_add,D.partner,Bool.not_true,hm,double_zero])
    cases b <;> cases p.zero <;> first | rfl | exact eq | exact eq.symm
  by_cases hm : x (D.mark j) = 0
  · rw [hv hm]
    cases b <;> cases p.zero <;> cases hs : s j <;> simp [ind,hm,hs]
  · simp [ind,hm]

theorem selected_ref (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool)
    (x : Mask A) (s : J → Bool) :
    let p := Z j
    let r := p.zero ^^ b
    D.stage j b true false x s * reference Z w j b x s =
    p.quoteAt Z (selectSlot (0,0,r) r) x s := by
  intro p r
  rw [p.stage_C,p.aligned,selected_slot]
  by_cases he : p.addr x s = (0,0,r)
  · rw [ite_eq_left he]
    change ind (p.addr x s = (0,0,r)) * actualBill (p.addr x s) r _
      (p.amountAt Z x s false) (p.amountAt Z x s true) = _
    simp [ind,he,actualBill]
  · simp [ind,he,r]

theorem stage_ref (Z : D.Family) (w : J → Bool → ℝ) (j : J) (b : Bool)
    (reg : D.Regular) (hh : D.Distinct) :
    let p := Z j
    let r := p.zero ^^ b
    D.stageMean j b true false (reference Z w j b) =
      scaledTotal p.code (0,0,r) r := by
  intro p r
  have he : (fun x s => D.stage j b true false x s * reference Z w j b x s) =
      p.quoteAt Z (selectSlot (0,0,r) r) := funext fun x => funext fun s => selected_ref Z w j b x s
  rw [stageMean,he,p.family_average Z reg hh,selected_average]

end Reservations.Selection.System
#print axioms Reservations.Selection.System.stage_ref
