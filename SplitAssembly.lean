import SplitNegative
import SplitBridge
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


open Islands
namespace SplitPair
variable [Fintype V] [DecidableEq V] (m : SplitPair (adjBool G) c a b d)
include m

theorem path : Traceable G := by
  classical
  let B := adjBool G
  obtain ⟨N,p,z,nh,pt,RN⟩ := m.negativeVisit
  obtain ⟨H,P,hh,ph,cap,l,hl,r,hr,RH⟩ := m.visitSide true (fun _ _ h e => allPositive h e)
  let M := Finset.univ.filter (Mid B c a b d)
  let T := Finset.univ.filter (TailV B c a b d)
  let J := bridgeSet a b M
  let U := Finset.univ.filter (fun i => TopV B c a b d i ∧ i ∉ J)
  have mh (i) : i ∈ M ↔ Mid B c a b d i := by simp [M]
  have th (i) : i ∈ T ↔ TailV B c a b d i := by simp [T]
  have uh (i) : i ∈ U ↔ TopV B c a b d i ∧ i ∉ J := by simp [U]
  have ha := m.core.1
  have hb := m.core.2.1
  have hc := m.core.2.2.1
  have hd := m.core.2.2.2
  have mj : M ⊆ J := by
    intro i h
    have ne : M ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨i,h⟩
    simp [J,bridgeSet,ne,h]
  have jh (i) (h : i ∈ J) : i = a ∨ i = b ∨ Mid B c a b d i := by
    unfold J bridgeSet at h
    split at h
    · exact .inl (Finset.mem_singleton.mp h)
    · simpa only [Finset.mem_insert,mh] using h
  have jf (i) (h : i ∈ J) : FreeV B c a b d i ∧ i ∉ T := by
    rw [th]
    rcases jh i h with rfl|rfl|u
    · exact ⟨ha.1,fun t => ha.2 t.1⟩
    · exact ⟨hb.1,fun t => hb.2 t.1⟩
    · exact ⟨u.1.1,fun t => Bool.eq_false_iff.mp t.2 u.2⟩
  have cu : c ∈ U := by
    refine (uh _).mpr ⟨hc,?_⟩
    intro h
    rcases jh c h with u|u|u
    · exact ((adjBool_eq_true G _ _).mp m.f.ca).ne u
    · exact ((adjBool_eq_true G _ _).mp m.f.cb).ne u
    · exact hc.2 u.1
  have ps : P ⊆ H := fun _ h => (hh _).mpr (.inr ((ph _).mp h))
  have small : AlphaTwo G U := by
    intro i hi j hj k hk ij ik jk
    by_contra n
    simp only [not_or] at n
    exact m.topSmall ((uh _).mp hi).1 ((uh _).mp hj).1 ((uh _).mp hk).1
      (offAdj ij n.1) (offAdj ik n.2.1) (offAdj jk n.2.2)
  have tiny : AlphaTwo G M := by
    intro i hi j hj k hk ij ik jk
    by_contra n
    simp only [not_or] at n
    exact m.midSmall ((mh _).mp hi) ((mh _).mp hj) ((mh _).mp hk)
      (offAdj ij n.1) (offAdj ik n.2.1) (offAdj jk n.2.2)
  have R := openPrefix RH hl ps cap small
    (fun _ u _ h => (adjBool_eq_true G _ _).mp (((uh _).mp h).1.hit ((ph _).mp u)))
    (fun _ h k => ((uh _).mp k).1.1.2 ((hh _).mp h)) cu
  obtain ⟨x,L⟩ := cliqueRoute (G:=G)
    (fun _ h _ k n => (adjBool_eq_true G _ _).mp (m.tailClique ((th _).mp h) ((th _).mp k) n))
    ((th _).mpr hd)
  have L' := L.join R ((adjBool_eq_true G _ _).mp m.f.cd).symm (by
    intro i h k
    have u := ((th _).mp h).1
    exact (Finset.mem_union.mp k).elim (fun v => ((uh _).mp v).1.2 u) (fun v => u.1.2 ((hh _).mp v)))
  have pa : G.Adj p a ∧ G.Adj p b := by
    obtain ⟨q,e⟩ := pt
    exact ⟨(adjBool_eq_true G _ _).mp (m.mask e).1,(adjBool_eq_true G _ _).mp (m.mask e).2.1⟩
  have ra : G.Adj r a := by
    obtain ⟨q,e⟩ := (ph _).mp hr
    exact (adjBool_eq_true G _ _).mp (m.mask e).1
  obtain ⟨t,F,tp⟩ := openBridge tiny
    (fun h => ha.2 ((mh _).mp h).1) (fun h => hb.2 ((mh _).mp h).1) m.f.ab.1
    (fun _ h => ((adjBool_eq_true G _ _).mp ((mh _).mp h).2).symm)
    (fun _ h => ((adjBool_eq_true G _ _).mp
      ((m.links ((mh _).mp h).1).1.symm.trans ((mh _).mp h).2)).symm)
    (fun _ h => (adjBool_eq_true G _ _).mp
      (((m.links ((mh _).mp h).1).2 _ pt).trans ((mh _).mp h).2)) pa.1 pa.2
  have F' := F.join RN tp (fun i h k => (jf i h).1.1 ((nh _).mp k))
  have W := L'.join F' ra (by
    intro i h k
    rcases Finset.mem_union.mp h with v|v
    · rcases Finset.mem_union.mp k with u|u
      · exact (jf _ u).2 v
      · exact ((th _).mp v).1.1.1 ((nh _).mp u)
    rcases Finset.mem_union.mp v with w|w
    · rcases Finset.mem_union.mp k with u|u
      · exact ((uh _).mp w).2 u
      · exact ((uh _).mp w).1.1.1 ((nh _).mp u)
    rcases Finset.mem_union.mp k with u|u
    · exact (jf _ u).1.2 ((hh _).mp w)
    · exact m.disjoint ((nh _).mp u) ((hh _).mp w))
  have tot : T ∪ (U ∪ H) ∪ (J ∪ N) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro i
    simp only [Finset.mem_union,uh,th,hh,nh]
    by_cases v : i ∈ J
    · exact .inr (.inl v)
    by_cases n : Land B c a b d false i
    · exact .inr (.inr n)
    by_cases h : Land B c a b d true i
    · exact .inl (.inr (.inr h))
    by_cases k : Away B c a b d i
    · cases e : B i a
      · exact .inl (.inl ⟨k,e⟩)
      · exact (v (mj ((mh i).mpr ⟨k,e⟩))).elim
    exact .inl (.inr (.inl ⟨⟨⟨n,h⟩,k⟩,v⟩))
  change Route G (T ∪ (U ∪ H) ∪ (J ∪ N)) x z at W
  rw [tot] at W
  exact ⟨x,z,W.hamilton⟩

#print axioms path
end SplitPair
end Wow199.Isle
