import Reservations.PaperCutSplit

/-!
# Location of the mark relative to a bridge, §13

Project a dependence for the two current slots onto one side. The
upper coordinate determines its coefficient at the shared edge.
All remaining terms on the far side sum to a multiple of the bridge.
-/
noncomputable section
namespace Reservations.Selection.Display
open Finset Parity
open scoped Classical
set_option maxHeartbeats 1600000
variable {A V : Type} [AddCommGroup A] [Module F A]
variable (R : Display V A) (p : A →ₗ[F] F) (b : A) (f : V → F)

theorem piece_off (w : A → F) (supp : ∀ x, w x ≠ 0 → p x = 0) :
    p (R.piece f w) = 0 := by
  unfold piece rowSum
  rw [map_sum]
  apply sum_eq_zero
  intro x _
  by_cases h : w x = 0
  · simp [h]
  rw [map_smul,supp _ h,smul_zero]

theorem remainder_near (w : A → F) (supp : ∀ x, w x ≠ 0 → p x = 0) :
    rowSum R.rows w - R.piece f w ∈ R.side p b f 0 := by
  have eq : rowSum R.rows w - R.piece f w =
      rowSum R.rows (fun x => w x - R.finish f x * w x) := by
    simp only [piece,rowSum,sub_smul,sum_sub_distrib]
  rw [eq]
  refine rowSum_mem _ _ fun x hx hn => Submodule.subset_span ⟨hx,?_,Or.inr ?_⟩
  · exact supp x fun h => hn (by simp [h])
  exact (binary _).resolve_right (fun e => hn (by simp [e]))

theorem member_side {a : A} (ha : a ∈ R.rows) (h : p a = 0) :
    a ∈ R.side p b f (R.finish f a) := Submodule.subset_span ⟨ha,h,Or.inr rfl⟩

namespace Triad
variable {R p b f} {v : A} (h : R.Triad p v b f)
include h

theorem near_sum {a : A} (ha : a ∈ R.rows) (root : R.finish f a = 0)
    (sum : a+v ∈ Submodule.span F {x | x ∈ R.rows ∧ p x = 0}) :
    a+v ∈ R.side p b f 0 := by
  obtain ⟨w,hw,supp⟩ := span_rowSum (P:=fun x => p x = 0) sum
  obtain ⟨s,t,st⟩ := h.split (fun x => w x + (atom a x + atom v x))
    (by rw [rowSum_add,rowSum_add,hw,rowSum_atom ha,rowSum_atom h.base,double_zero])
  rw [piece_add,piece_add,piece_atom _ _ ha,piece_atom _ _ h.base,root,zero_smul,zero_add] at st
  have eq := congrArg p st
  simp only [map_add,map_smul,piece_off _ _ _ _ supp,h.vo,h.off,smul_eq_mul,mul_one,
    mul_zero,add_zero,zero_add] at eq
  rw [eq,add_comm (s • v)] at st
  have far := add_right_cancel st
  have near := R.remainder_near p b f w supp
  have whole := (R.side p b f 0).add_mem near ((R.side p b f 0).smul_mem t (h.bridge 0))
  rwa [←far,sub_add_cancel,hw] at whole

theorem lower_pair {a a' : A} (ha : a ∈ R.rows) (ha' : a' ∈ R.rows)
    (off : p a = 0) (off' : p a' = 0) (w : A → F) (supp : ∀ x, w x ≠ 0 → p x = 0)
    (sum : rowSum R.rows w = a + a') :
    ∃ t : F, R.piece f w + (R.finish f a • a + R.finish f a' • a') = t • b := by
  have dep : rowSum R.rows (fun x => w x + (atom a x + atom a' x)) = 0 := by
    rw [rowSum_add,rowSum_add,sum,rowSum_atom ha,rowSum_atom ha',double_zero]
  have pieces : R.piece f (fun x => w x + (atom a x + atom a' x)) =
      R.piece f w + (R.finish f a • a + R.finish f a' • a') := by
    rw [piece_add,piece_add,piece_atom _ _ ha,piece_atom _ _ ha']
  rw [←pieces]
  exact h.split_low _ dep (by
    rw [pieces,map_add,map_add,R.piece_off p f w supp,map_smul,map_smul,off,off',
      smul_zero,smul_zero,zero_add,zero_add])

end Triad
end Reservations.Selection.Display
