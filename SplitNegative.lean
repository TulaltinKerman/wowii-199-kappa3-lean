import SplitRegion
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


namespace SplitPair
variable [Fintype V] [DecidableEq V] (m : SplitPair (adjBool G) c a b d)
include m

theorem negativeVisit :
    ∃ (N : Finset V) (p z : V), (∀ x, x ∈ N ↔ Land (adjBool G) c a b d false x) ∧
      Token (adjBool G) c a b d false p ∧ Islands.Route G N p z := by
  classical
  let B := adjBool G
  by_cases same : Solid B c a b d false
  · obtain ⟨N,P,nh,ph,_,p,hp,z,_,R⟩ := m.visitSide false same
    exact ⟨N,p,z,nh,(ph _).mp hp,R⟩
  unfold Solid at same
  push Not at same
  obtain ⟨w,q,h,k,l⟩ := same
  have wc : B w c = true := by cases f : B w c <;> first | rfl | exact (l f).elim
  have only (t) (u : Side B c a b d false t) : t = q := by
    by_contra n
    exact m.singleMixed k wc u.2 n h.2
  let L := Finset.univ.filter (Token B c a b d false)
  have le (i) : i ∈ L ↔ Token B c a b d false i := by simp [L]
  have col (i) (hi : i ∈ L) : Col B c a b d false i q := by
    obtain ⟨t,e⟩ := (le _).mp hi
    exact only _ e.1 ▸ e
  have small : Islands.AlphaTwo G L := by
    intro i hi j hj k hk ij ik jk
    by_contra n
    simp only [not_or] at n
    exact m.small (col _ hi) (col _ hj) (col _ hk) (offAdj ij n.1)
      (offAdj ik n.2.1) (offAdj jk n.2.2)
  have out : q ∉ L := fun u => m.g.bright (col q u).2.1 h.1
  have spoke (i) (hi : i ∈ L) : G.Adj i q := (adjBool_eq_true G _ _).mp (col _ hi).2.1.2.2
  have nh (x) : x ∈ insert q L ↔ Land B c a b d false x := by
    rw [Finset.mem_insert,le]
    exact or_congr ⟨fun n => n.symm ▸ h,only x⟩ Iff.rfl
  obtain ⟨p,u⟩ := m.token false
  have hp := (le _).mpr u
  by_cases alt : ∃ t ∈ L, p ≠ t
  · obtain ⟨t,ht,ne⟩ := alt
    obtain ⟨r,_,R⟩ := Islands.oneIsland small out spoke hp ht ne
    exact ⟨_,_,_,nh,u,R⟩
  have eq : L = {p} := by
    ext i
    rw [Finset.mem_singleton]
    exact ⟨fun k => Classical.byContradiction (fun n => alt ⟨i,k,Ne.symm n⟩),fun n => n.symm ▸ hp⟩
  refine ⟨insert q L,p,q,nh,u,?_⟩
  have R := (Islands.Route.single G q).join (Islands.Route.single G p) (spoke _ hp).symm
    (by rw [← eq]; simpa using out)
  rw [eq]
  simpa using R.rev

#print axioms negativeVisit
end SplitPair
end Wow199.Isle
