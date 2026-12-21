import HostLift
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def Compatible (B : V → V → Bool) (c a b d : V) :=
  Positive B c a b d ∧ ∃ i ∈ [a,b,d], ∀ p, Gate B a b d p → B p i = false

def Core (B : V → V → Bool) (c a b d x : V) :=
  x ∈ [c,a,b,d] ∨ Rest B a b d x

def CoreBound (B : V → V → Bool) (c a b d : V) :=
  ∀ x y z w, Core B c a b d x → Core B c a b d y → Core B c a b d z →
    Core B c a b d w → Four B x y z w → False

def Centered (B : V → V → Bool) (c a b d : V) :=
  ∀ v, Rest B a b d v → v = c ∨ B c v = true

namespace Docks
variable (m : Docks B c a b d)
include m

theorem compatible (h : Compatible B c a b d) : Across B a b d ∧ SmallGroup B a b d := by
  obtain ⟨pos,i,leaf,miss⟩ := h
  constructor
  · intro p q w t e h n
    rcases (m.pair e h n).law with r|⟨_,k|k⟩
    · exact r.1
    · exact (k.1 ((pos _ _ e).trans (pos _ _ h).symm)).elim
    · exact (k.2.2 i leaf ((miss _ ⟨q,e⟩).trans (miss _ ⟨t,h⟩).symm)).elim
  · intro x y z q e f h xy xz yz
    have adj : B c i = true ∧ B i q = false := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at leaf
      rcases leaf with rfl|rfl|rfl
      · exact ⟨m.f.ca,e.1.1.2⟩
      · exact ⟨m.f.cb,e.1.2.1.2⟩
      · exact ⟨m.f.cd,e.1.2.2.2⟩
    have off {v} (k : Entry B a b d v q) : Apart B v i :=
      ⟨fun l => Bool.eq_false_iff.mp adj.2 (l ▸ k.2.2),miss _ ⟨q,k⟩⟩
    exact m.g.noStar ⟨xy,xz,off e,yz,off f,off h⟩ (m.g.flip (pos _ _ e)) (m.g.flip (pos _ _ f))
      (m.g.flip (pos _ _ h)) adj.1

theorem starOut (hx : x ∈ [c,a,b,d]) : ¬ Quiet B a b d x ∧ ¬ Gate B a b d x := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl
  · exact ⟨fun u => Bool.eq_false_iff.mp u.1.2 (m.g.flip m.f.ca),
      fun ⟨_,e,_,v⟩ => Bool.eq_false_iff.mp (m.g.silent m.f e) v⟩
  · exact ⟨fun u => u.1.1 rfl,fun ⟨_,e,_,v⟩ => Bool.eq_false_iff.mp e.1.2 v⟩
  · exact ⟨fun u => u.2.1.1 rfl,fun ⟨_,e,_,v⟩ => Bool.eq_false_iff.mp e.2.1.2 v⟩
  · exact ⟨fun u => u.2.2.1 rfl,fun ⟨_,e,_,v⟩ => Bool.eq_false_iff.mp e.2.2.2 v⟩

theorem centerCore (e : Core B c a b d x) : RestrictedReach B (Core B c a b d) c x := by
  have center : Core B c a b d c := .inl (by simp)
  have leaf {i} (hi : i ∈ [a,b,d]) : RestrictedReach B (Core B c a b d) c i := by
    have adj : B c i = true := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl|rfl
      · exact m.f.ca
      · exact m.f.cb
      · exact m.f.cd
    exact .step (.refl _ center) (.inl (List.mem_cons_of_mem _ hi)) adj
  by_cases f : x ∈ [c,a,b,d]
  · rcases List.mem_cons.mp f with h|h
    · subst x; exact .refl _ center
    · exact leaf h
  have v := (Or.resolve_left e f).1
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at f
  rcases m.g.getHit v (Ne.symm f.2.1) (Ne.symm f.2.2.1) (Ne.symm f.2.2.2) with k|k|k
  · exact .step (leaf (by simp)) e (m.g.flip k)
  · exact .step (leaf (by simp)) e (m.g.flip k)
  · exact .step (leaf (by simp)) e (m.g.flip k)

theorem centerBound (h : Centered B c a b d) : CoreBound B c a b d := by
  have step {v} (e : Core B c a b d v) : v = c ∨ B c v = true := by
    rcases e with l|l
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at l
      rcases l with l|l|l|l
      · exact .inl l
      · exact .inr (l.symm ▸ m.f.ca)
      · exact .inr (l.symm ▸ m.f.cb)
      · exact .inr (l.symm ▸ m.f.cd)
    · exact h v l
  have hit {v u} (e : Core B c a b d v) (f : Core B c a b d u) (vu : Apart B v u) :
      B c v = true := by
    rcases step e with eq|k
    · subst v
      exact (Bool.eq_false_iff.mp vu.2 ((step f).resolve_left vu.1.symm)).elim
    · exact k
  intro x y z w e f g l u
  exact m.g.noStar u (hit e f u.1) (hit f e (m.g.rev u.1))
    (hit g e (m.g.rev u.2.1)) (hit l e (m.g.rev u.2.2.1))

end Docks

theorem Docks.corePath [Fintype V] [DecidableEq V] (m : Docks (adjBool G) c a b d)
    (comp : Compatible (adjBool G) c a b d) (width : CoreBound (adjBool G) c a b d) :
    Traceable G := by
  classical
  obtain ⟨cross,small⟩ := m.compatible comp
  obtain ⟨H,P,U,rob,j,rest,elite⟩ := m.layout cross small
  let T := U.filter (fun x => x ∉ [c,a,b,d])
  have sub : T ⊆ U := Finset.filter_subset _ _
  have aug : Islands.Joinable G (H ∪ T) (P ∪ T) :=
    j.j.augment (fun _ x _ y _ z => j.small _ (sub x) _ (sub y) _ (sub z))
      (fun _ x _ y => j.link _ x _ (sub y)) (fun _ x y => j.sep _ x (sub y))
  have outside (x) : x ∉ H ∪ T ↔ Core (adjBool G) c a b d x := by
    unfold Core
    rw [← rest]
    by_cases k : x ∈ [c,a,b,d]
    · have out : x ∉ H := by
        obtain ⟨u,v⟩ := m.starOut k
        by_cases f : ∃ p, Gate (adjBool G) a b d p ∧ adjBool G p x = false
        · exact fun e => (rest _).mpr ⟨u,v,f⟩ (Finset.mem_union_left _ e)
        have fx : Full (adjBool G) a b d x := by
          refine ⟨u,v,?_⟩
          intro p hp
          cases w : adjBool G p x
          · exact (f ⟨p,hp,w⟩).elim
          · rfl
        exact fun e => j.sep _ e ((elite x).mpr fx)
      refine ⟨fun _ => .inl k,fun _ t => ?_⟩
      exact (Finset.mem_union.mp t).elim out (fun e => (Finset.mem_filter.mp e).2 k)
    have eq : x ∈ T ↔ x ∈ U := ⟨fun e => sub e,fun e => Finset.mem_filter.mpr ⟨e,k⟩⟩
    rw [Finset.mem_union,Finset.mem_union,eq,or_iff_right k]
  have arms : Islands.OutsideParts G (H ∪ T) ((H ∪ T)ᶜ) ∅ := by
    refine ⟨by simp,by simp,by simp,by simp,by simp,?_,?_⟩
    · have eq : (↑((H ∪ T)ᶜ) : Set V) = {x | Core (adjBool G) c a b d x} := by
        ext x
        exact Finset.mem_compl.trans (outside x)
      rw [eq]
      intro x y
      exact reach_induce G _ (restricted_trans (restricted_rev m.g.sym (m.centerCore x.property))
        (m.centerCore y.property)) x.property y.property
    · intro x y
      exact (Finset.notMem_empty _ x.property).elim
  apply Islands.glue rob aug arms
  intro x y z w hx hy hz hw h
  exact width _ _ _ _ ((outside _).mp hx) ((outside _).mp hy) ((outside _).mp hz) ((outside _).mp hw)
    (fourApart h)

#print axioms Docks.corePath
end Wow199.Isle
