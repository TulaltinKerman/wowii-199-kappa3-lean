import PortSpace
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000

variable {D : Finset V} {i j : V}
theorem Route.insertWith (h : Route G H p q) (B : Route G S a b)
    (guard : ∀ x ∈ P, G.Adj x a ∧ G.Adj x b) (α2 : AlphaTwo G W)
    (link : ∀ x ∈ P, ∀ y ∈ W, G.Adj x y)
    (hs : ∀ x ∈ H, x ∉ S) (hw : ∀ x ∈ H, x ∉ W) (sw : ∀ x ∈ S, x ∉ W)
    (cap : H.card + 4 ≤ 2 * (H ∩ P).card) :
    Route G (H ∪ W ∪ S) p q := by
  obtain ⟨A,C,u,v,cov,ac,F,R,pu,pv,_,l⟩ := h.slot P 3 (by decide) (by split <;> omega)
  subst H
  have e := F.join B (guard _ pu).1 (fun i h => hs _ (Finset.mem_union_left _ h))
  have t := R.insertPair α2 link (fun i h => hw _ (Finset.mem_union_right _ h)) l
  have f := e.join t (guard _ pv).2.symm (by
    intro x h1 h2
    rcases Finset.mem_union.mp h1 with xa|xs <;> rcases Finset.mem_union.mp h2 with xc|xw
    · exact ac x xa xc
    · exact hw x (Finset.mem_union_left _ xa) xw
    · exact hs x (Finset.mem_union_right _ xc) xs
    · exact sw x xs xw)
  have eq : A ∪ S ∪ (C ∪ W) = A ∪ C ∪ W ∪ S := by grind
  exact eq ▸ f

structure Corridor (G : SimpleGraph V) (H P U : Finset V) : Prop where
  j : Spacious G H P
  cap : H.card + 4 ≤ 2 * P.card
  small : AlphaTwo G U
  link : ∀ p ∈ P, ∀ u ∈ U, G.Adj p u
  sep : ∀ x ∈ H, x ∉ U

namespace Corridor
variable (m : Corridor G H P U)
include m

theorem flex (h : Route G S a b) (ha : a ∈ U) (hb : b ∈ U)
    (hs : ∀ x ∈ H, x ∉ S) (sub : T ⊆ U) (ts : ∀ x ∈ T, x ∉ S)
    (hi : i ∈ P ∪ T) (hj : j ∈ P ∪ T) (ne : i ≠ j) :
    Route G (H ∪ T ∪ S) i j := by
  have ij := m.j
  have inside := ij.inside
  have fill {x y} (hx : x ∈ P) (hy : y ∈ P) (n : x ≠ y) {W : Finset V} (w : W ⊆ T) :
      Route G (H ∪ W ∪ S) x y := by
    have sm : AlphaTwo G W :=
      fun _ e _ f _ g => m.small _ (sub (w e)) _ (sub (w f)) _ (sub (w g))
    exact (ij.path _ hx _ hy n).insertWith h (P := P)
      (fun x hx => ⟨m.link x hx a ha,m.link x hx b hb⟩) sm
      (fun p hp x h => m.link p hp _ (sub (w h))) hs
      (fun _ h t => m.sep _ h (sub (w t))) (fun _ h t => ts _ (w t) h)
      (by rw [Finset.inter_eq_right.mpr inside];exact m.cap)
  have ht (x) (xH : x ∈ H) (xT : x ∈ T) : False := m.sep _ xH (sub xT)
  have left {x y} (xt : x ∈ T) (yp : y ∈ P) : Route G (H ∪ T ∪ S) x y := by
    obtain ⟨p,hp,np⟩ := Finset.exists_mem_ne ij.size y
    have r := fill hp yp np (Finset.erase_subset x T)
    have k := (Route.single G x).join r (m.link _ hp _ (sub xt)).symm (by grind)
    have eq : {x} ∪ (H ∪ T.erase x ∪ S) = H ∪ T ∪ S := by grind
    exact eq ▸ k
  rcases Finset.mem_union.mp hi with a'|a' <;> rcases Finset.mem_union.mp hj with b'|b'
  · exact fill a' b' ne (Finset.Subset.refl _)
  · exact (left b' a').rev
  · exact left a' b'
  · obtain ⟨p,hp,q,hq,n⟩ := Finset.one_lt_card.mp ij.size
    have r := fill hp hq n (show (T.erase i).erase j ⊆ T from fun _ h =>
      (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2)
    have k := (Route.single G i).join r (m.link _ hp _ (sub a')).symm (by grind)
    have l := k.join (.single G j) (m.link _ hq _ (sub b')) (by grind)
    have eq : {i} ∪ (H ∪ (T.erase i).erase j ∪ S) ∪ {j} = H ∪ T ∪ S := by grind
    exact eq ▸ l

theorem anchored (h : Route G S a b) (hb : b ∈ U)
    (hs : ∀ x ∈ H, x ∉ S) (sub : T ⊆ U) (ts : ∀ x ∈ T, x ∉ S)
    (hj : j ∈ P ∪ T) : Route G (H ∪ T ∪ S) a j := by
  obtain ⟨p,hp,np⟩ := Finset.exists_mem_ne m.j.size j
  have sm : AlphaTwo G T := fun _ e _ f _ g => m.small _ (sub e) _ (sub f) _ (sub g)
  have aug := m.j.augment sm (fun i hi y hy => m.link _ hi _ (sub hy))
    (fun i hi y => m.sep _ hi (sub y))
  have r := aug.path p (Finset.mem_union_left _ hp) j hj np
  rw [Finset.union_comm]
  exact h.join r (m.link _ hp _ hb).symm (by grind)

theorem withSpur (hd : ∀ x ∈ H, x ∉ D) (ud : ∀ x ∈ U, x ∉ D)
    (hi : i ∈ P ∪ U) (hj : j ∈ P ∪ U) (ne : i ≠ j)
    (ha : a ∈ U) (hb : b ∈ U) (h : Route G (insert a (insert b D)) a b)
    (ok : ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)) :
    Route G (H ∪ U ∪ D) i j := by
  let T := (U.erase a).erase b
  let S := insert a (insert b D)
  have inside := m.j.inside
  have hU := m.sep
  have sub : T ⊆ U := by unfold T; grind
  have ts : ∀ x ∈ T, x ∉ S := by unfold T S; grind
  have hs : ∀ x ∈ H, x ∉ S := by unfold S; grind
  have options (k) (u : k ∈ P ∪ U) : k = a ∨ k = b ∨ k ∈ P ∪ T := by unfold T; grind
  have eq : H ∪ U ∪ D = H ∪ T ∪ S := by unfold T S; grind
  rw [eq]
  rcases options i hi with rfl|rfl|it <;> rcases options j hj with rfl|rfl|jt
  · contradiction
  · exact (ok.1 ⟨rfl,rfl⟩).elim
  · exact m.anchored h hb hs sub ts jt
  · exact (ok.2 ⟨rfl,rfl⟩).elim
  · contradiction
  · exact m.anchored h.rev ha hs sub ts jt
  · exact (m.anchored h hb hs sub ts it).rev
  · exact (m.anchored h.rev ha hs sub ts it).rev
  · exact m.flex h ha hb hs sub ts it jt ne

#print axioms withSpur
end Corridor
end Islands
