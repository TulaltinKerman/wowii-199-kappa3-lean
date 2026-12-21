import Islands.Virtual
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A B D H : Finset V} {a e l r f h j k : V}

/-- The split used by the rotation is obtained from the actual walk. -/
theorem Route.splitAt (P : Route G A e l) (ha : a ∈ A) (ne : a ≠ l) :
    ∃ u, Split G A e l a u := by
  obtain ⟨p,hp,cov⟩ := P
  have hm := (cov a).mpr ha
  obtain ⟨u,edge,q,eq⟩ := (p.dropUntil a hm).exists_eq_cons_of_ne ne
  let t := p.takeUntil a hm
  have supp : p.support = t.support ++ q.support := by
    have he := p.take_spec hm
    rw [eq] at he
    exact (congrArg Walk.support he).symm.trans (by simp [t,Walk.support_append])
  have nd := hp.support_nodup
  rw [supp, List.nodup_append] at nd
  refine ⟨u,t.support.toFinset,q.support.toFinset,?_,?_,
    ⟨t, (Walk.isPath_def _).mpr nd.1,fun _ => List.mem_toFinset.symm⟩,edge,
    ⟨q,(Walk.isPath_def _).mpr nd.2.1,fun _ => List.mem_toFinset.symm⟩⟩
  · ext v
    rw [← cov, supp, List.mem_append, Finset.mem_union, List.mem_toFinset, List.mem_toFinset]
  · intro v hv hq
    exact nd.2.2 v (List.mem_toFinset.mp hv) v (List.mem_toFinset.mp hq) rfl

/-- Independence number at most three on the complement of H. -/
def OutsideSmall (G : SimpleGraph V) (H : Finset V) : Prop :=
  ∀ e r u d, e ∉ H → r ∉ H → u ∉ H → d ∉ H → ¬ Four G e r u d

/-- A two-arm configuration, retaining both old attachment edges. -/
structure Arms (G : SimpleGraph V) (H A B : Finset V) (e l h j r f : V) : Prop where
  left : Route G A e l
  right : Route G B r f
  hub : Route G H h j
  lh : G.Adj l h
  jr : G.Adj j r
  ah : ∀ x ∈ A, x ∉ H
  ab : ∀ x ∈ A, x ∉ B
  bh : ∀ x ∈ B, x ∉ H

namespace Arms
variable (P : Arms G H A B e l h j r f)
omit [DecidableEq V] in
include P in
theorem flip : Arms G H B A f r j h l e :=
  ⟨P.right.rev,P.left.rev,P.hub.rev,P.jr.symm,P.lh.symm,P.bh,
    fun x hx hx' => P.ab x hx' hx,P.ah⟩

include P in
theorem oriented (m : Omitted G H (A ∪ H ∪ B) D)
    (small : OutsideSmall G H) (J : Route G H h k) (tk : Touch G D k)
    (ha : a ∈ A ∪ B) (ta : Touch G D a) : a = l := by
  by_contra ne
  have cut : ∃ u, u ∉ H ∧ (Split G A e l a u ∨ Split G B r f a u) := by
    rcases Finset.mem_union.mp ha with ha|ha
    · obtain ⟨u,X,Y,cov,sep,L,au,R⟩ := P.left.splitAt ha ne
      have hu : u ∈ A := cov ▸ Finset.mem_union_right X R.start
      exact ⟨u,P.ah u hu,.inl ⟨X,Y,cov,sep,L,au,R⟩⟩
    · have F := (Piece.outer P.left P.ah).join (.hub P.hub) P.lh P.ah
      have E := F.join (.outer P.right P.bh) P.jr (by
        intro x hx xb
        exact (Finset.mem_union.mp hx).elim (fun xa => P.ab x xa xb) (P.bh x xb))
      have nf : a ≠ f := by rintro rfl; exact m.endFree E.rev ta
      obtain ⟨u,X,Y,cov,sep,L,au,R⟩ := P.right.splitAt ha nf
      have hu : u ∈ B := cov ▸ Finset.mem_union_right X R.start
      exact ⟨u,P.bh u hu,.inr ⟨X,Y,cov,sep,L,au,R⟩⟩
  obtain ⟨u,hu,hu'⟩ := cut
  obtain ⟨d,hd,_⟩ := (show Touch G D a from ta)
  exact small e r u d (P.ah _ P.left.start) (P.bh _ P.right.start) hu
    (fun h => m.away d hd (m.covered h))
    (virtualContact m P.left P.hub P.right P.ah P.ab P.bh P.lh P.jr J tk ta hu' hd)

include P in
/-- If there is at least one arm contact and at least three contacts in total,
a connected omitted component cannot touch the hub. Only internal hub routes
from one of its old terminals to a contact are used. -/
theorem noHubContact (m : Omitted G H (A ∪ H ∪ B) D)
    (small : OutsideSmall G H) (diff : h ≠ j)
    (exits : ∀ x y : V, ∃ z ∈ A ∪ H ∪ B, z ≠ x ∧ z ≠ y ∧ Touch G D z)
    (arm : ∃ a ∈ A ∪ B, Touch G D a)
    (reroute : ∀ k ∈ H, Touch G D k →
      (h ≠ k → Route G H h k) ∧ (j ≠ k → Route G H j k)) :
    ∀ k ∈ H, ¬ Touch G D k := by
  have flipM : Omitted G H (B ∪ H ∪ A) D := by
    rw [show B ∪ H ∪ A = A ∪ H ∪ B by ext; grind]
    exact m
  have leftLimit (k) (hk : k ∈ H) (tk : Touch G D k) (hne : h ≠ k)
      (a) (ha : a ∈ A ∪ B) (ta : Touch G D a) : a = l :=
    P.oriented m small ((reroute k hk tk).1 hne) tk ha ta
  have rightLimit (k) (hk : k ∈ H) (tk : Touch G D k) (jne : j ≠ k)
      (a) (ha : a ∈ A ∪ B) (ta : Touch G D a) : a = r :=
    P.flip.oriented flipM small ((reroute k hk tk).2 jne) tk (by rw [Finset.union_comm]; exact ha) ta
  obtain ⟨a,ha,ta⟩ := arm
  have lr : l ≠ r := by
    intro eq
    exact P.ab l P.left.finish (eq.symm ▸ P.right.start)
  intro k hk tk
  by_cases hne : h ≠ k
  · have al := leftLimit k hk tk hne a ha ta
    obtain ⟨z,hz,zk,zl,tz⟩ := exits k l
    have zh : z ∈ H := by
      by_contra bad
      exact zl (leftLimit k hk tk hne z (by grind) tz)
    have jk : j = k := by
      by_contra bad
      exact lr (al.symm.trans (rightLimit k hk tk bad a ha ta))
    exact lr (al.symm.trans (rightLimit z zh tz (by grind) a ha ta))
  · have jne : j ≠ k := by grind
    have ar := rightLimit k hk tk jne a ha ta
    obtain ⟨z,hz,zk,zr,tz⟩ := exits k r
    have zh : z ∈ H := by
      by_contra bad
      exact zr (rightLimit k hk tk jne z (by grind) tz)
    exact lr ((leftLimit z zh tz (by grind) a ha ta).symm.trans ar)
end Arms
end Islands

