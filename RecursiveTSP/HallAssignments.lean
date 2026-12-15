import RecursiveTSP.Usable
import Mathlib.Combinatorics.Hall.Finite

/-!
# Distinct usable assignments in a cyclic block

A proper nonempty set of ordinary vertices has at least one more
incident usable edge than vertices, by double counting and a crossing
edge. Hall's theorem therefore allows one distinguished ordinary
vertex to request both its incident edges when the block is mixed.
-/

noncomputable section
namespace RecursiveTSP.Price.Exposure
open Finset Classical

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {J O X : Finset V}

private def incident (G : SimpleGraph V) (J : Finset V) (u : V) : Finset (Sym2 V) :=
  (usable G J u).image fun v => s(u,v)

private theorem incident_card (G : SimpleGraph V) (J : Finset V) (u : V) :
    (incident G J u).card = (usable G J u).card := by
  refine card_image_of_injective _ ?_
  intro v w h
  rcases Sym2.eq_iff.mp h with h | h
  · exact h.2
  · exact h.2.trans h.1

private theorem incident_mem {e : Sym2 V} {u : V} (h : e ∈ incident G J u) : u ∈ e := by
  obtain ⟨v,_,rfl⟩ := mem_image.mp h
  exact Sym2.mem_iff.mpr (.inl rfl)

private theorem count_incident (hd : ∀ u ∈ X, (usable G J u).card = 2) :
    X.card ≤ (X.biUnion (incident G J)).card ∧
    ((∃ u ∈ X, ∃ v ∈ usable G J u, v ∉ X) →
      X.card < (X.biUnion (incident G J)).card) := by
  let E := X.biUnion (incident G J)
  let ends (e : Sym2 V) := X.filter (fun u => e ∈ incident G J u)
  have h₁ : (∑ e ∈ E, (ends e).card) = X.card * 2 := by
    simp only [ends,card_filter]
    rw [sum_comm]
    calc
      _ = ∑ _ ∈ X, 2 := by
        refine sum_congr rfl fun u hu => ?_
        have he : E.filter (fun e => e ∈ incident G J u) = incident G J u := by
          rw [filter_mem_eq_inter, inter_eq_right]
          exact fun e h => mem_biUnion.mpr ⟨u,hu,h⟩
        rw [← card_filter,he,incident_card,hd _ hu]
      _ = _ := by simp
  have h₂ : (∑ _ ∈ E, (2 : ℕ)) = E.card * 2 := by simp
  have ends_le (e : Sym2 V) (_ : e ∈ E) : (ends e).card ≤ 2 := by
    induction e using Sym2.ind with
    | _ u v =>
      refine (card_le_card (t := ({u,v} : Finset V)) ?_).trans card_le_two
      intro w hw
      rw [mem_insert,mem_singleton]
      exact Sym2.mem_iff.mp (incident_mem (mem_filter.mp hw).2)
  change X.card ≤ E.card ∧ (_ → X.card < E.card)
  constructor
  · have h := sum_le_sum ends_le
    rw [h₁,h₂] at h
    omega
  · rintro ⟨u,hu,v,hv,hv'⟩
    have hE : s(u,v) ∈ E := mem_biUnion.mpr ⟨u,hu,mem_image.mpr ⟨v,hv,rfl⟩⟩
    have ht : (ends s(u,v)).card < 2 := by
      have hs : ends s(u,v) ⊆ {u} := by
        intro w hw
        obtain ⟨hw,he⟩ := mem_filter.mp hw
        exact mem_singleton.mpr ((Sym2.mem_iff.mp (incident_mem he)).resolve_right
          (fun e => hv' (e ▸ hw)))
      have := card_le_card hs
      rw [card_singleton] at this
      omega
    have h := sum_lt_sum ends_le ⟨_,hE,ht⟩
    rw [h₁,h₂] at h
    omega

private def requests (O M : Finset V) : Finset (V × Bool) :=
  (O.image fun u => (u,false)) ∪ (M.image fun u => (u,true))

private theorem requests_card (O M : Finset V) :
    (requests O M).card = O.card + M.card := by
  have hd : Disjoint (O.image fun u => (u,false)) (M.image fun u => (u,true)) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,_,hv⟩ := mem_image.mp hy
    simp at hv
  rw [requests,card_union_of_disjoint hd,
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
    card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]

private theorem mem_requests {M : Finset V} {p : V × Bool} :
    p ∈ requests O M ↔ (p.1 ∈ O ∧ p.2 = false) ∨ (p.1 ∈ M ∧ p.2 = true) := by
  rcases p with ⟨p,b⟩
  simp [requests,eq_comm]

theorem Biconnected.assign (hj : Biconnected G J) (hO : O ⊆ J)
    (hd : ∀ u ∈ O, (usable G J u).card = 2)
    (cross : ∀ X : Finset V, X ⊂ J → X.Nonempty → ∃ u ∈ X, ∃ v ∈ usable G J u, v ∉ X)
    (M : Finset V) (hs : M ⊆ O) (hm : M.card ≤ 1) (hp : M.Nonempty → O ⊂ J) :
    ∃ E : Finset (V × V), (∀ p ∈ E, p.1 ∈ O ∧ p.2 ∈ usable G J p.1) ∧
      (∀ p ∈ E, p.swap ∉ E) ∧
      (∀ u v w, (u,v) ∈ E → (u,w) ∈ E → v ≠ w → u ∈ M) ∧ O.card + M.card ≤ E.card := by
  let I := requests O M
  let source (i : ↥I) := i.val.1
  have src (i : ↥I) : source i ∈ O :=
    (mem_requests.mp i.property).elim And.left (fun h => hs h.1)
  have hall (Y : Finset ↥I) :
      Y.card ≤ (Y.biUnion (fun i => incident G J (source i))).card := by
    rcases Y.eq_empty_or_nonempty with hy | hy
    · simp [hy]
    let X := Y.image source
    have hx : X ⊆ O := by
      intro u hu
      obtain ⟨i,_,rfl⟩ := mem_image.mp hu
      exact src i
    have hbound : Y.card ≤ X.card + M.card := by
      rw [← requests_card,← card_image_of_injective Y Subtype.val_injective]
      refine card_le_card ?_
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_requests.mpr ((mem_requests.mp j.property).imp_left
        (fun h => ⟨mem_image_of_mem source hj,h.2⟩))
    have hcard := count_incident (G := G) (J := J) (X := X) (fun u hu =>
      le_antisymm (hd u (hx hu)).le (hj.two (hO (hx hu))))
    have he : Y.biUnion (fun i => incident G J (source i)) = X.biUnion (incident G J) := by
      ext e
      rw [mem_biUnion,mem_biUnion]
      constructor
      · rintro ⟨i,hi,h⟩
        exact ⟨_,mem_image_of_mem source hi,h⟩
      · rintro ⟨u,hu,h⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hu
        exact ⟨i,hi,h⟩
    rw [he]
    rcases M.eq_empty_or_nonempty with h | h
    · rw [h,card_empty,add_zero] at hbound
      exact hbound.trans hcard.1
    · have hlt := hcard.2 (cross X (Finset.ssubset_of_subset_of_ssubset hx (hp h))
        (hy.image source))
      omega
  obtain ⟨f,hf,hf'⟩ := (all_card_le_biUnion_card_iff_existsInjective'
    (fun i => incident G J (source i))).mp hall
  choose v hv hv' using fun i => mem_image.mp (hf' i)
  let edge (i : ↥I) := (source i,v i)
  have he : Function.Injective edge := by
    intro i j h
    apply hf
    rw [← hv' i,← hv' j]
    exact congrArg (fun p : V × V => s(p.1,p.2)) h
  refine ⟨univ.image edge,?_,?_,?_,?_⟩
  · intro p h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact ⟨src i,hv i⟩
  · intro p h hh
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,_,h⟩ := mem_image.mp hh
    have eq : j = i := by
      apply hf
      rw [← hv' i,← hv' j]
      exact (congrArg (fun p : V × V => s(p.1,p.2)) h).trans Sym2.eq_swap
    subst j
    exact (mem_usable.mp (hv i)).2.1.ne (congrArg Prod.fst h)
  · intro u v w h₁ h₂ hne
    obtain ⟨i,_,hi⟩ := mem_image.mp h₁
    obtain ⟨j,_,hj⟩ := mem_image.mp h₂
    have hi' : i.val.1 = u := congrArg Prod.fst hi
    have hj' : j.val.1 = u := congrArg Prod.fst hj
    by_contra hn
    have hi'' := (mem_requests.mp i.property).resolve_right (fun h => hn (hi' ▸ h.1))
    have hj'' := (mem_requests.mp j.property).resolve_right (fun h => hn (hj' ▸ h.1))
    have eq : i = j := Subtype.ext (Prod.ext (hi'.trans hj'.symm) (hi''.2.trans hj''.2.symm))
    subst j
    exact hne (congrArg Prod.snd (hi.symm.trans hj))
  · rw [card_image_of_injective _ he,card_univ,Fintype.card_coe,requests_card]

end RecursiveTSP.Price.Exposure
