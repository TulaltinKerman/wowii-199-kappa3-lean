import BrightWidth
import DockFinish

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S T U A C P W M N : Finset V} {a b c d p q r x y z : V}

set_option maxHeartbeats 1500000

theorem threeSeeds [Fintype V] (hb : b ∉ H) (hd : d ∉ H) (hz : z ∉ H) (adj : z = b ∨ G.Adj z b)
    (dom : ∀ x ∉ H, x = b ∨ x = d ∨ G.Adj x b ∨ G.Adj x d ∨ G.Adj x z) :
    ∃ A C, OutsideParts G H A C := by
  obtain ⟨A,ab,sep,conn,closed⟩ := componentOutside G hb
  have az : z ∈ A := by
    rcases adj with eq|e
    · exact eq.symm ▸ ab
    by_contra h
    exact hz (closed z h ⟨b,ab,e⟩)
  let C := (H ∪ A)ᶜ
  have c (x : V) : x ∈ C ↔ x ∉ H ∧ x ∉ A := by simp [C]
  have none (x) (xa : x ∈ A) (y) (yc : y ∈ C) (e : G.Adj x y) : False :=
    ((c y).mp yc).1 (closed _ ((c y).mp yc).2 ⟨x,xa,e.symm⟩)
  refine ⟨A,C,?_,sep,fun x h => ((c x).mp h).1,
    fun x h f => ((c x).mp f).2 h,none,conn.preconnected,?_⟩
  · intro x h
    rw [c x]; tauto
  · have step (x : C) : d ∈ C ∧ (x.val = d ∨ G.Adj x.val d) := by
      have k := (c _).mp x.property
      rcases dom x.val k.1 with eq|eq|e|e|e
      · exact False.elim (k.2 (eq.symm ▸ ab))
      · exact ⟨eq ▸ x.property,.inl eq⟩
      · exact False.elim (none b ab _ x.property e.symm)
      · exact ⟨(c d).mpr ⟨hd,fun h => none d h _ x.property e.symm⟩,.inr e⟩
      · exact False.elim (none z az _ x.property e.symm)
    have reach (x : C) (h : d ∈ C) : (G.induce (C : Set V)).Reachable x ⟨d,h⟩ := by
      rcases (step x).2 with eq|e
      · have z : x = ⟨d,h⟩ := Subtype.ext eq
        rw [z]
      · exact (show (G.induce (C : Set V)).Adj x ⟨d,h⟩ from e).reachable
    intro x y
    exact (reach x (step x).1).trans (reach y (step x).1).symm

end Islands
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def JoinedOutside [DecidableEq V] (G : SimpleGraph V) (R : V → Prop) (a : V) :=
  ∃ H K, Islands.Robust G ∧ Islands.Joinable G H K ∧ (∀ x, x ∉ H ↔ Larger R a x)

namespace Bright
variable [Fintype V] [DecidableEq V] {R : V → Prop} (m : Bright (adjBool G) c a b d R)
include m

theorem directed (hub : JoinedOutside G R a) (hz : Larger R a z) (adj : z = a ∨ adjBool G z a = true)
    (dom : ∀ v, R v → adjBool G v a = false → adjBool G v b = true →
       adjBool G v z = true) : Traceable G := by
  obtain ⟨H,P,rob,aug,out⟩ := hub
  have cover (x) (h : x ∉ H) : x = a ∨ x = d ∨ G.Adj x a ∨ G.Adj x d ∨ G.Adj x z := by
    rcases (out _).mp h with e|e
    · exact .inl e
    by_cases n : x = d
    · exact .inr (.inl n)
    refine .inr (.inr ?_)
    cases xa : adjBool G x a
    case true => exact .inl ((adjBool_eq_true G _ _).mp xa)
    have hit := m.g.getHit (m.rest e).1 (m.first e) (m.swap.first e) (Ne.symm n)
    rcases hit with t|t|t
    · exact (Bool.eq_false_iff.mp xa t).elim
    · exact .inr (.inr ((adjBool_eq_true G _ _).mp (dom x e xa t)))
    · exact .inr (.inl ((adjBool_eq_true G _ _).mp t))
  obtain ⟨A,C,p⟩ := Islands.threeSeeds ((out _).mpr (.inl (Eq.refl a))) ((out _).mpr (.inr m.last))
    ((out _).mpr hz) (adj.imp_right (adjBool_eq_true G _ _).mp) cover
  apply Islands.glue rob aug p
  intro x y z w hx hy hz hw g
  exact m.width ((out _).mp hx) ((out _).mp hy) ((out _).mp hz) ((out _).mp hw) (fourApart g)

theorem useHubs (ha : JoinedOutside G R a) (hb : JoinedOutside G R b) : Traceable G := by
  by_cases h : ∃ z, R z ∧ adjBool G z a = true ∧ adjBool G z b = false
  · obtain ⟨z,e,za,zb⟩ := h
    exact m.directed ha (.inr e) (.inr za) (fun _ k xa xb => m.g.flip (m.sides e k za zb xa xb))
  · exact m.swap.directed hb (.inl rfl) (.inl rfl)
      (fun x e xb xa => (h ⟨x,e,xa,xb⟩).elim)
end Bright
namespace Bright
variable [Fintype V] [DecidableEq V] {R : V → Prop} (m : Bright (adjBool G) c a b d R)
include m
theorem usual (eq : ∀ x, R x ↔ Rest (adjBool G) a b d x) : JoinedOutside G R a := by
  obtain ⟨H,P,U,rob,k,rest,elite⟩ := m.layout (fun e h n => m.cross e h n) (fun i j l => m.small i j l)
  let T := U.erase a
  have sub : T ⊆ U := Finset.erase_subset _ _
  have aug : Islands.Joinable G (H ∪ T) (P ∪ T) :=
    k.j.augment (fun _ x _ y _ z => k.small _ (sub x) _ (sub y) _ (sub z))
      (fun _ x _ y => k.link _ x _ (sub y)) (fun _ x y => k.sep _ x (sub y))
  have out (x) : x ∉ H ∪ T ↔ Larger R a x := by
    have ha := (elite _).mpr m.anchor
    have hna : a ∉ H := fun n => k.sep _ n ha
    unfold Larger
    by_cases n : x = a
    · subst x; simp [T,hna]
    rw [eq,← rest]
    simp [T,n]
  exact ⟨_,_,rob,aug,out⟩

theorem path (eq : ∀ x, R x ↔ Rest (adjBool G) a b d x) : Traceable G :=
  m.useHubs (m.usual eq) (m.swap.usual (fun x => (eq x).trans ⟨changeRest,changeRest⟩))

#print axioms path
end Bright
end Wow199.Isle
