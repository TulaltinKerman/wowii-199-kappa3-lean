import NegativeDocks
import PortCrown
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000

def Across (B : V → V → Bool) (a b d : V) :=
  ∀ {p q w t}, Entry B a b d p q → Entry B a b d w t → q ≠ t → B p w = true
def SmallGroup (B : V → V → Bool) (a b d : V) :=
  ∀ {x y z q}, Entry B a b d x q → Entry B a b d y q → Entry B a b d z q →
    Apart B x y → Apart B x z → Apart B y z → False
def ShortRest (B : V → V → Bool) (a b d : V) :=
  ∀ {x y z w}, Rest B a b d x → Rest B a b d y → Rest B a b d z → Rest B a b d w →
    Wow199.Five.Four B x y z w → False
def LinkedRest (B : V → V → Bool) (a b d : V) :=
  ∀ {x y}, Rest B a b d x → Rest B a b d y → RestrictedReach B (Rest B a b d) x y

theorem offAdj (g : x ≠ y) (k : ¬ G.Adj x y) : Apart (adjBool G) x y :=
  ⟨g,Bool.eq_false_iff.mpr (fun j => k ((adjBool_eq_true G _ _).mp j))⟩

theorem fourApart (h : Islands.Four G x y z w) : Four (adjBool G) x y z w := by
  obtain ⟨nd,n⟩ := h
  simp [List.pairwise_cons] at n
  simp at nd
  exact ⟨offAdj (by tauto) (by tauto),offAdj (by tauto) (by tauto),offAdj (by tauto) (by tauto),
    offAdj (by tauto) (by tauto),offAdj (by tauto) (by tauto),offAdj (by tauto) (by tauto)⟩

namespace Docks
variable [DecidableEq V] [Fintype V] (m : Docks (adjBool G) c a b d)
include m

theorem layout (cross : Across (adjBool G) a b d) (small : SmallGroup (adjBool G) a b d)
    : ∃ H P U : Finset V, Islands.Robust G ∧ Islands.Corridor G H P U ∧
        (∀ x, x ∉ H ∪ U ↔ Rest (adjBool G) a b d x) ∧
        (∀ x, x ∈ U ↔ Full (adjBool G) a b d x) := by
  classical
  let B := adjBool G
  let I := {q : V // Quiet B a b d q}
  let Q : I → V := fun u => u.val
  let L : I → Finset V := fun i => Finset.univ.filter (fun p => Entry B a b d p (Q i))
  let U := Finset.univ.filter (Full B a b d)
  have size : Nontrivial I := by
    obtain ⟨r,s,hr,hs,n⟩ := m.two
    exact ⟨⟨r,hr⟩,⟨s,hs⟩,fun e => n (congrArg Q e)⟩
  letI : Nontrivial I := size
  have ent (i : I) (x : V) : x ∈ L i ↔ Entry B a b d x (Q i) := by simp [L]
  have elite (x : V) : x ∈ U ↔ Full B a b d x := by simp [U]
  have group : Islands.Groups G L Q := by
    constructor
    · intro i
      obtain ⟨p,q,t,hp,hq,ht,pq,pt,qt⟩ := m.g.three m.f i.property
      have inside {z} (e : Port B a b d (Q i) z) : z ∈ L i := by
        obtain ⟨v,k,h⟩ := e
        exact (ent i z).mpr ((m.same k).symm ▸ h)
      have tri : ({p,q,t} : Finset V) ⊆ L i := by
        intro z hz
        simp only [Finset.mem_insert,Finset.mem_singleton] at hz
        rcases hz with rfl|rfl|rfl
        · exact inside hp
        · exact inside hq
        · exact inside ht
      have n : ({p,q,t} : Finset V).card = 3 := by simp [pq,pt,qt]
      exact n ▸ Finset.card_le_card tri
    · intro i x hx y hy z hz xy xz yz
      apply Classical.byContradiction
      intro k
      simp only [not_or] at k
      exact small ((ent _ _).mp hx) ((ent _ _).mp hy) ((ent _ _).mp hz)
        (offAdj xy k.1) (offAdj xz k.2.1) (offAdj yz k.2.2)
    · intro i hi
      exact m.g.bright ((ent _ _).mp hi) i.property
    · intro i x h
      exact (adjBool_eq_true G _ _).mp ((ent i x).mp h).2.2
    · intro i j n x hi hj
      rcases Finset.mem_insert.mp hi with hi|hi <;> rcases Finset.mem_insert.mp hj with hj|hj
      · exact n (Subtype.ext (hi.symm.trans hj))
      · exact m.g.bright ((ent j x).mp hj) (hi.symm ▸ i.property)
      · exact m.g.bright ((ent i x).mp hi) (hj.symm ▸ j.property)
      · exact n (Subtype.ext (m.distinct ((ent _ _).mp hi) ((ent _ _).mp hj)))
    · intro i j n x hi y hj
      exact (adjBool_eq_true G _ _).mp
        (cross ((ent _ _).mp hi) ((ent _ _).mp hj) (fun e => n (Subtype.ext e)))
  let H := Islands.Groups.region L Q
  have region (x : V) : x ∈ H ↔ Quiet B a b d x ∨ Gate B a b d x := by
    constructor
    · intro k
      obtain ⟨i,_,v⟩ := Finset.mem_biUnion.mp k
      rcases Finset.mem_insert.mp v with h|h
      · exact .inl (h.symm ▸ i.property)
      · exact .inr ⟨Q i,(ent i _).mp h⟩
    · rintro (h|⟨q,e⟩)
      · exact Finset.mem_biUnion.mpr ⟨⟨x,h⟩,Finset.mem_univ _,Finset.mem_insert_self _ _⟩
      · exact Finset.mem_biUnion.mpr ⟨⟨q,e.1⟩,Finset.mem_univ _,
          Finset.mem_insert_of_mem ((ent _ _).mpr e)⟩
  have rest (x : V) : x ∉ H ∪ U ↔ Rest B a b d x := by
    rw [Finset.mem_union,region,elite]
    unfold Full Rest
    simp only [not_or]
    constructor
    · rintro ⟨⟨n,k⟩,h⟩
      refine ⟨n,k,?_⟩
      apply Classical.byContradiction
      intro l
      apply h
      refine ⟨n,k,?_⟩
      intro p hp
      cases eq : B p x
      · exact (l ⟨p,hp,eq⟩).elim
      · rfl
    · rintro ⟨n,k,p,h,e⟩
      exact ⟨⟨n,k⟩,fun j => Bool.eq_false_iff.mp e (j.2.2 p h)⟩
  refine ⟨H,Finset.univ.biUnion L,U,?_,?_,rest,elite⟩
  · intro T sz i j
    have l : T.toList.length ≤ 2 := by simpa using sz
    have eq : (↑T : Set V)ᶜ = {x | x ∉ T.toList} := by ext; simp
    have reach := m.g.conn T.toList l i.val j.val
      (fun h => i.property (Finset.mem_toList.mp h)) (fun h => j.property (Finset.mem_toList.mp h))
    apply reach_induce G _ _ i.property j.property
    exact Eq.mpr (congrArg (fun D : Set V => RestrictedReach (adjBool G) D i.val j.val) eq) reach
  apply group.corridor (U := U)
  · intro i x h
    apply (region x).mpr
    by_cases e : Quiet B a b d x
    · exact .inl e
    · exact .inr ⟨Q i,m.g.offGate i.property e ((adjBool_eq_true G _ _).mpr h.symm)⟩
  · intro x hx y hy z hz xy xz yz
    apply Classical.byContradiction
    intro k
    simp only [not_or] at k
    exact m.fullBound ((elite _).mp hx) ((elite _).mp hy) ((elite _).mp hz)
      (offAdj xy k.1) (offAdj xz k.2.1) (offAdj yz k.2.2)
  · intro p hp x hx
    obtain ⟨i,_,hi⟩ := Finset.mem_biUnion.mp hp
    exact (adjBool_eq_true G _ _).mp (((elite _).mp hx).2.2 p ⟨Q i,(ent i _).mp hi⟩)
  · intro v hv hu
    obtain ⟨u,k,_⟩ := (elite _).mp hu
    exact ((region _).mp hv).elim u k

theorem finish (cross : Across (adjBool G) a b d) (small : SmallGroup (adjBool G) a b d)
    (width : ShortRest (adjBool G) a b d) (connect : LinkedRest (adjBool G) a b d) :
    Traceable G := by
  classical
  obtain ⟨H,P,U,rob,j,rest,_⟩ := m.layout cross small
  let T := H ∪ U
  have arms : Islands.OutsideParts G T (Tᶜ) ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,by simp,?_,?_⟩
    · have eq : (↑(Tᶜ) : Set V) = {x | Rest (adjBool G) a b d x} := by
        ext x
        exact Finset.mem_compl.trans (rest x)
      rw [eq]
      intro x y
      exact reach_induce G _ (connect x.property y.property) x.property y.property
    · intro x y
      exact (Finset.notMem_empty _ x.property).elim
  apply Islands.glue rob (j.j.augment j.small j.link j.sep) arms
  intro x y z w hx hy hz hw h
  exact width ((rest _).mp hx) ((rest _).mp hy) ((rest _).mp hz) ((rest _).mp hw) (fourApart h)

theorem crowned (cross : Across (adjBool G) a b d) (small : SmallGroup (adjBool G) a b d)
    {D : V → Prop} (ds : ∀ x, D x → Rest (adjBool G) a b d x)
    (cl : ∀ x y, D x → D y → x ≠ y → adjBool G x y = true)
    (near : ∀ x y, D x → ¬ D y → adjBool G x y = true → Full (adjBool G) a b d y)
    {s : V} (anchor : Full (adjBool G) a b d s)
    (hit : ∀ x, D x → adjBool G s x = true)
    {R : V → Prop} (away : ∀ x, R x ↔ Rest (adjBool G) a b d x ∧ ¬ D x)
    (width : ∀ x y z w, R x → R y → R z → R w → Four (adjBool G) x y z w → False)
    {v w : V} (rv : R v) (rw : R w)
    (dom : ∀ x, R x → x = v ∨ x = w ∨ adjBool G x v = true ∨ adjBool G x w = true) :
    Traceable G := by
  classical
  obtain ⟨H,P,U,rob,j,rest,elite⟩ := m.layout cross small
  let X := Finset.univ.filter D
  have xs (i) : i ∈ X ↔ D i := by simp [X]
  have out (i) (h : i ∈ X) : i ∉ H ∪ U := (rest i).mpr (ds i ((xs _).mp h))
  have bound : Islands.Joinable G (H ∪ U ∪ X) (P ∪ U) := by
    refine j.crown rob (fun i hi t => out _ t (Finset.mem_union_left _ hi))
      (fun i hi t => out _ t (Finset.mem_union_right _ hi)) ?_ ?_ ((elite _).mpr anchor) ?_
    · exact fun i hi k hk n => (adjBool_eq_true G _ _).mp (cl i k ((xs _).mp hi) ((xs _).mp hk) n)
    · rintro i ni ⟨k,hk,e⟩
      exact (elite _).mpr (near k i ((xs _).mp hk) (fun h => ni ((xs _).mpr h))
        ((adjBool_eq_true G _ _).mpr e.symm))
    · exact fun i hi => (adjBool_eq_true G _ _).mp (hit _ ((xs _).mp hi))
  have ix (i) : i ∉ H ∪ U ∪ X ↔ R i := by
    rw [Finset.mem_union,not_or,rest,xs,away]
  have cover (x) (h : x ∉ H ∪ U ∪ X) : x = v ∨ x = w ∨ G.Adj x v ∨ G.Adj x w := by
    simpa only [adjBool_eq_true] using dom x ((ix x).mp h)
  obtain ⟨A,C,arms⟩ := Islands.twoParts ((ix _).mpr rv) ((ix _).mpr rw) cover
  apply Islands.glue rob bound arms
  intro i k t u hi hk ht hu h
  exact width i k t u ((ix _).mp hi) ((ix _).mp hk) ((ix _).mp ht) ((ix _).mp hu) (fourApart h)

#print axioms finish
#print axioms crowned
end Docks
end Wow199.Isle
