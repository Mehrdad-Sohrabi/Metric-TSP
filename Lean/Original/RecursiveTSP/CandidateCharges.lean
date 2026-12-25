import RecursiveTSP.GridCandidates

/-!
# Charging heavy endpoints and positive bridge deficits

We orient candidates only to assign ownership. Reversing an edge cannot
create another candidate, so all incidence counts fit in the LP cut and
each bridge contributes at most once.
-/
noncomputable section

namespace RecursiveTSP.Price.Grid.Region.Schedule.Candidates
open TSPGap Finset Classical

variable {n : ℕ} {c x : Sym2 (Fin n) → ℝ} {d : Grid c x} {R : Region d}
  {q : Schedule R R.children} {Y : Finset (Shore n)} (a : Candidates q Y)
  {T : Finset (Shore n × Shore n)} {V : Shore n}

def mass (x : Sym2 (Fin n) → ℝ) (p : Shore n × Shore n) := pairSum x p.1 p.2
def incident (T : Finset (Shore n × Shore n)) (V : Shore n) :=
  T.filter fun p => V = p.1 ∨ V = p.2
def other (V : Shore n) (p : Shore n × Shore n) := if V = p.1 then p.2 else p.1

theorem other_spec {p : Shore n × Shore n} (h : p ∈ incident T V) :
    s(V,other V p) = s(p.1,p.2) ∧ pairSum x V (other V p) = mass x p := by
  rw [other,mass]
  split
  · rename_i he
    rw [he]
    exact ⟨rfl,rfl⟩
  · rename_i hn
    rw [((mem_filter.mp h).2.resolve_left hn)]
    exact ⟨Sym2.eq_swap, pairSum_comm x _ _⟩

theorem inc_bound (hx : x ∈ subtourLP n) (hs : T ⊆ a.pairs)
    (hm : ∀ p ∈ T, 0.8 ≤ mass x p) (hv : V ∈ q.survive) :
    0.8 * (incident T V).card ≤ 2 + (cutSum x V - 2) := by
  have hsub : (incident T V).image (other V) ⊆ q.neighbors V := by
    intro W hW
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hW
    obtain ⟨hu,hv',ha⟩ := a.live _ (hs (mem_filter.mp hp).1)
    unfold other
    split
    · rename_i he
      rw [he]; exact mem_filter.mpr ⟨hv',ha⟩
    · rename_i hn
      rw [((mem_filter.mp hp).2.resolve_left hn)]
      exact mem_filter.mpr ⟨hu,ha.symm⟩
  have hi : Set.InjOn (other V) (incident T V) := by
    intro p hp t ht he
    refine a.unique (hs (mem_filter.mp hp).1) (hs (mem_filter.mp ht).1) ?_
    rw [← (other_spec (x := x) hp).1,← (other_spec (x := x) ht).1,he]
  have hu : (∑ W ∈ q.neighbors V, pairSum x V W) ≤ cutSum x V :=
    sub_nonneg.mp (q.loss_nn hx hv)
  rw [show 2 + (cutSum x V - 2) = cutSum x V by ring]
  refine le_trans ?_ ((sum_le_sum_of_subset_of_nonneg hsub
    (fun W _ _ => pairSum_nonneg hx.1 V W)).trans hu)
  rw [sum_image hi,mul_comm,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum fun p hp => (hm _ (mem_filter.mp hp).1).trans_eq (other_spec hp).2.symm

theorem incidence_sum (hs : T ⊆ a.pairs) (f : Shore n → ℝ) :
    (∑ p ∈ T, (f p.1 + f p.2)) = ∑ V ∈ q.survive, (incident T V).card * f V := by
  have h (V : Shore n) :
      (incident T V).card * f V = ∑ p ∈ T, if V = p.1 ∨ V = p.2 then f V else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul]; rfl
  simp_rw [h]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hu,hv,ha⟩ := a.live _ (hs hp)
  have he : q.survive.filter (fun V => V = p.1 ∨ V = p.2) = {p.1,p.2} := by
    ext V
    simp only [mem_filter,mem_insert,mem_singleton]
    exact and_iff_right_of_imp (by rintro (rfl | rfl) <;> assumption)
  rw [← sum_filter,he,sum_pair ha.ne]

def endpoint (x : Sym2 (Fin n) → ℝ) (p : Shore n × Shore n) :=
  if 0.8 ≤ mass x p then alpha (cutSum x p.1 - 2) + alpha (cutSum x p.2 - 2) else 0

theorem endpoint_total (hx : x ∈ subtourLP n) (hs : T ⊆ a.pairs) :
    (∑ p ∈ T, endpoint x p) ≤ (2000/3)*q.E₀ + 14*q.E₁ := by
  let H := T.filter fun p => 0.8 ≤ mass x p
  have hh : H ⊆ a.pairs := (filter_subset _ _).trans hs
  have hb (V : Shore n) (hv : V ∈ q.survive) :=
    endpoint_bound (R.child_excess hx (q.survive_sub hv))
      (a.inc_bound hx hh (fun _ hp => (mem_filter.mp hp).2) hv)
  unfold endpoint
  rw [← sum_filter,a.incidence_sum hh (fun V => alpha (cutSum x V - 2))]
  refine (sum_le_sum hb).trans_eq ?_
  unfold E₀ E₁
  rw [sum_filter,sum_filter,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun V _ => ?_
  by_cases h : cutSum x V - 2 ≤ 0.2 <;> simp only [h,ite_true,not_true_eq_false,ite_false,
    not_false_eq_true] <;> ring

theorem bridge_total (hs : T ⊆ a.pairs \ a.assigned) :
    (∑ p ∈ T, max (1 - mass x p) 0) ≤ q.bridge := by
  let L := T.filter fun p => mass x p < 1
  have hL (p) (hp : p ∈ L) := mem_sdiff.mp (hs (mem_filter.mp hp).1)
  have he : (∑ p ∈ T, max (1 - mass x p) 0) = ∑ p ∈ L, (1 - mass x p) := by
    unfold L
    rw [sum_filter]
    refine sum_congr rfl fun p _ => ?_
    split
    · exact max_eq_left (sub_nonneg.mpr (le_of_lt (by assumption)))
    · exact max_eq_right (sub_nonpos.mpr (le_of_not_gt (by assumption)))
  have hpair (p : ↥L) : ∃ i j, (q.U i,q.U j) = p.val := by
    obtain ⟨h₁,h₂,_⟩ := a.live _ (hL _ p.property).1
    obtain ⟨i,hi⟩ := q.U_onto h₁
    obtain ⟨j,hj⟩ := q.U_onto h₂
    exact ⟨i,j,Prod.ext hi hj⟩
  choose i j hij using hpair
  let e (p : ↥L) := s(i p,j p)
  have hz (p : ↥L) : q.z (e p) = mass x p.val := by
    rw [← hij p]; rfl
  have hsub : L.attach.image e ⊆ q.bridges := by
    intro b hb
    obtain ⟨p,_,rfl⟩ := mem_image.mp hb
    obtain ⟨hpa,hpb⟩ := hL _ p.property
    rw [← hij p] at hpa hpb
    exact mem_filter.mpr ⟨q.mem_F.mpr (a.live _ hpa).2.2,a.bridges _ _ hpa hpb,
      (hz p).trans_lt (mem_filter.mp p.property).2⟩
  have hinj : Function.Injective e := by
    intro p t h
    apply Subtype.ext
    apply a.unique (hL _ p.property).1 (hL _ t.property).1
    rw [← hij p,← hij t]
    exact congrArg (Sym2.map q.U) h
  rw [he,← sum_attach]
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub
    (f := fun b => 1 - q.z b) (fun _ hb _ => sub_nonneg.mpr (mem_filter.mp hb).2.2.le))
  rw [sum_image hinj.injOn]
  exact le_of_eq (sum_congr rfl fun p _ => by rw [hz])

end RecursiveTSP.Price.Grid.Region.Schedule.Candidates
