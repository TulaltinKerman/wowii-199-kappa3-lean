import Batches
open SimpleGraph
namespace Islands
variable {I V : Type*} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
  {L : I → Finset V} {q : I → V} {F : I → Finset V}
  {p r a b x y z w : V} {i j k u : I} {A D W U : Finset V}
set_option maxHeartbeats 2500000

theorem Route.spliceEnds {S : Finset V} (h : Route G S p r) (E : Route G A a b)
    (link : ∀ u ∈ W, G.Adj u a ∧ G.Adj u b) (sep : ∀ v ∈ S, v ∉ A)
    (cap : S.card + 2 ≤ 2 * (S ∩ W).card) :
    Route G (S ∪ A) p r := by
  obtain ⟨X,C,u,v,cov,ac,M,R,pu,pv,_⟩ := h.slot W 1 (by decide) (by split <;> omega)
  have e := M.join E (link u pu).1 (by grind)
  have f := e.join R (link v pv).2.symm (by grind)
  have eq : X ∪ A ∪ C = S ∪ A := by grind
  exact eq ▸ f

def Fits (G : SimpleGraph V) (P A : Finset V) :=
  A = ∅ ∨ ∃ a b, Route G A a b ∧ ∀ p ∈ P, G.Adj p a ∧ G.Adj p b

namespace Groups
variable (g : Groups G L q)
include g

theorem carry (hp : p ∈ L i) (f : Fits G (L i) A)
    (sep : ∀ v ∈ block L q i, v ∉ A) :
    ∃ b ∈ L i, Route G (block L q i ∪ A) p b := by
  obtain ⟨b,hb,Q⟩ := g.visit hp
  refine ⟨b,hb,?_⟩
  rcases f with nil|⟨x,y,R,link⟩
  · simpa [nil] using Q
  apply Q.spliceEnds R link sep
  have sub : L i ⊆ block L q i := Finset.subset_insert _ _
  rw [Finset.inter_eq_right.mpr sub, block, Finset.card_insert_of_notMem (g.outside i)]
  have := g.size i
  omega

variable [Fintype I] [Nontrivial I]
theorem carryTwo (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r)
    (f : Fits G (L k) A) (h : Fits G (L u) D)
    (ki : k ≠ i) (ui : u ≠ i) (ku : k ≠ u)
    (sep : ∀ v ∈ region L q, v ∉ A ∪ D) (ad : ∀ v ∈ A, v ∉ D) :
    Route G (region L q ∪ (A ∪ D)) p r := by
  let E (t : I) := if t = k then A else if t = u then D else ∅
  let F (t : I) := block L q t ∪ E t
  have inside (t) (v) (hv : v ∈ block L q t) : v ∈ region L q :=
    Finset.mem_biUnion.mpr ⟨t,Finset.mem_univ _,hv⟩
  have es (t) : E t ⊆ A ∪ D := by unfold E; split_ifs <;> grind
  have dis (t l : I) (n : t ≠ l) : ∀ v ∈ E t, v ∉ E l := by
    unfold E
    split_ifs <;> grind
  have pack : Batches G L q F := by
    refine ⟨g,?_,?_⟩
    · intro t l n v h₁ h₂
      rcases Finset.mem_union.mp h₁ with x|x <;> rcases Finset.mem_union.mp h₂ with y|y
      · exact g.sep _ _ n v x y
      · exact sep _ (inside _ _ x) (es _ y)
      · exact sep _ (inside _ _ y) (es _ x)
      · exact dis t l n v x y
    · intro v t e
      have valid : Fits G (L t) (E t) := by
        unfold E
        split_ifs with n o
        · exact n.symm ▸ f
        · exact o.symm ▸ h
        · exact .inl rfl
      exact g.carry e valid (fun w hw a => sep _ (inside _ w hw) (es t a))
  have straight : F i = block L q i := by simp [F,E,ki.symm,ui.symm]
  have cov : Finset.univ.biUnion F = region L q ∪ (A ∪ D) := by
    ext v
    constructor
    · intro hv
      obtain ⟨t,_,s⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_union.mpr ((Finset.mem_union.mp s).imp (inside t v) (fun e => es t e))
    · intro hv
      rcases Finset.mem_union.mp hv with s|s
      · obtain ⟨t,ht,hv⟩ := Finset.mem_biUnion.mp s
        exact Finset.mem_biUnion.mpr ⟨t,ht,Finset.mem_union_left _ hv⟩
      rcases Finset.mem_union.mp s with a|d
      · exact Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,Finset.mem_union_right _ (by simp [E,a])⟩
      · exact Finset.mem_biUnion.mpr ⟨u,Finset.mem_univ _,Finset.mem_union_right _ (by simp [E,ku.symm,d])⟩
  rw [← cov]
  exact pack.prescribed hp hr ne straight
end Groups

def Flexible (G : SimpleGraph V) (L : I → Finset V) (x y : V) :=
  ∀ i j : I, ∃ k, k ≠ i ∧ k ≠ j ∧ ∀ p ∈ L k, G.Adj p x ∧ G.Adj p y

structure Choices (G : SimpleGraph V) (L : I → Finset V) (U : Finset V) : Prop where
  one : ∀ x ∈ U, ∀ y ∈ U, ∀ i : I, ∃ k, k ≠ i ∧ ∀ p ∈ L k, G.Adj p x ∧ G.Adj p y
  self : ∀ x ∈ U, Flexible G L x x
  two : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, ∀ w ∈ U,
    ¬ G.Adj x z → ¬ G.Adj x w → ¬ G.Adj y z → ¬ G.Adj y w →
    Flexible G L x y ∨ Flexible G L z w

namespace Groups
variable [Fintype I] [Nontrivial I]
variable (g : Groups G L q) (small : AlphaTwo G U) (wide : Choices G L U)
    (sep : ∀ v ∈ region L q, v ∉ U)
include g small wide sep

omit small in
theorem insertRoute (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r) (sub : W ⊆ U)
    (E : Route G W x y) : Route G (region L q ∪ W) p r := by
  have xu := sub E.start
  obtain ⟨k,ki,h⟩ := wide.one x xu y (sub E.finish) i
  obtain ⟨u,ui,uk,_⟩ := wide.self x xu i k
  have rr := g.carryTwo hp hr ne (.inr ⟨_,_,E,h⟩) (D := ∅) (.inl rfl) ki ui uk.symm
    (by simpa using (show ∀ v ∈ region L q, v ∉ W from fun v hv h => sep v hv (sub h))) (by simp)
  simpa using rr

theorem absorb (hp : p ∈ L i) (hr : r ∈ L j) (ne : p ≠ r) (sub : W ⊆ U) :
    Route G (region L q ∪ W) p r := by
  by_cases many : 1 < W.card
  · obtain ⟨x,hx,y,hy,xy⟩ := Finset.one_lt_card.mp many
    have bound : AlphaTwo G W := fun _ a _ b _ c => small _ (sub a) _ (sub b) _ (sub c)
    obtain ⟨A,D,s,t,z,R,Q,ad,tot⟩ := twoPaths bound hx hy xy
    subst W
    have all (x y : V) (E : Route G (A ∪ D) x y) := g.insertRoute wide sep hp hr ne sub E
    by_cases xt : G.Adj x t
    · exact all _ _ (R.rev.join Q xt ad)
    by_cases xz : G.Adj x z
    · exact all _ _ (R.rev.join Q.rev xz ad)
    by_cases st : G.Adj s t
    · exact all _ _ (R.join Q st ad)
    by_cases sz : G.Adj s z
    · exact all _ _ (R.join Q.rev sz ad)
    have xu := sub hx
    have su := sub (Finset.mem_union_left _ R.finish)
    have tu := sub (Finset.mem_union_right _ Q.start)
    have zu := sub (Finset.mem_union_right _ Q.finish)
    rcases wide.two x xu s su t tu z zu xt xz st sz with f|f
    · obtain ⟨u,ui,e⟩ := wide.one t tu z zu i
      obtain ⟨k,ki,ku,h⟩ := f i u
      exact g.carryTwo hp hr ne (.inr ⟨_,_,R,h⟩) (.inr ⟨_,_,Q,e⟩) ki ui ku
        (fun v hv l => sep v hv (sub l)) ad
    · obtain ⟨k,ki,h⟩ := wide.one x xu s su i
      obtain ⟨u,ui,uk,e⟩ := f i k
      exact g.carryTwo hp hr ne (.inr ⟨_,_,R,h⟩) (.inr ⟨_,_,Q,e⟩) ki ui uk.symm
        (fun v hv l => sep v hv (sub l)) ad
  by_cases nil : W = ∅
  · simpa [nil] using g.prescribed hp hr ne
  have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr nil)
  obtain ⟨x,rfl⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
  exact g.insertRoute wide sep hp hr ne sub (.single G x)

#print axioms absorb
end Groups
end Islands
