import ConflictRight
namespace Wow199.Last
open SimpleGraph Islands Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 4700000
set_option linter.unusedSectionVars false

namespace Deck
variable (m : Deck (adjBool G) a b d c p q r t)

theorem narrowPath (on : m.tog)
    (hu : m.Z u = .D ∨ m.Z u = .Fl) (hv : m.Z v = .D ∨ m.Z v = .Fr)
    (uv : u ≠ v) (ut : G.Adj u t) (vt : G.Adj v t)
    (cover : ∀ i, m.Z i = .D → i = u ∨ i = v) : Traceable G := by
  obtain ⟨_,hb,hd,_,_,_,_,ht⟩ := m.marks
  have cl : CliqueSet G (fun i => m.Z i = .Bl) :=
    fun _ _ h k n => (adjBool_eq_true G _ _).mp (m.edgeBlBl (m.byTag h) (m.byTag k) n)
  have cr : CliqueSet G (fun i => m.Z i = .Br) :=
    fun _ _ h k n => (adjBool_eq_true G _ _).mp (m.edgeBrBr (m.byTag h) (m.byTag k) n)
  obtain ⟨x,X⟩ := Run.clique cl hb
  obtain ⟨y,Y⟩ := Run.clique cr hd
  have xu : G.Adj x u := by
    have k := X.last
    rcases hu with h|h
    · exact m.lowerEdge (.inr (.inl k)) h
    · exact ((adjBool_eq_true G _ _).mp (m.edgeFlBl (m.byTag h) (m.byTag k) (by grind))).symm
  have vy : G.Adj v y := by
    have k := Y.last
    rcases hv with h|h
    · exact (m.lowerEdge (.inr (.inr (.inl k))) h).symm
    · exact (adjBool_eq_true G _ _).mp (m.edgeFrBr (m.byTag h) (m.byTag k) (by grind))
  have A := X.join (Run.singleton G u) xu (by grind)
  have H := A.join (Run.singleton G t) ut (by grind)
  have I := H.join (Run.singleton G v) vt.symm (by grind)
  have J := I.join Y.rev vy (by grind)
  let O := fun i => (i = u ∨ i = v) ∧ Switch (m.Z i)
  refine m.combine (y:=d) O (fun _ h => h.2) ?_ ((adjBool_eq_true G _ _).mp m.f.cb)
  apply J.change
  intro i
  have right : m.rhs i ↔ i = t := ⟨m.rightT on,fun n => n.symm ▸ m.there⟩
  obtain ⟨n,k,l⟩ := m.onlyB on i
  have w := cover i
  unfold rightSide O Switch SideB
  rw [right]
  grind

include m in
theorem path : Traceable G := by
  let P := fun i => m.Z i = .D
  by_cases big : TripleIn (adjBool G) a b d P t
  · exact m.bigPath big
  have on : m.tog := by
    by_contra n
    exact big (tripleOfPure m.toDocks P m.j.1 (fun _ e => m.rightSize m.there (.inr n) e))
  have all (i) (h : m.Z i = .D) : Entry (adjBool G) a b d i t := by
    obtain ⟨l,k,_⟩ := m.bdEntry (m.byTag h)
    exact m.rightT on (m.notLeft k h) ▸ k
  have hr := m.atr (m.tag r) rfl
  have rt := (adjBool_eq_true G _ _).mp m.j.2.2
  by_cases two : ∃ u, m.Z u = .D ∧ u ≠ r
  · obtain ⟨u,hu,ur⟩ := two
    refine m.narrowPath (u:=u) (v:=r) on (.inl hu) (.inl hr) ur
      ((adjBool_eq_true G _ _).mp (all _ hu).2.2) rt ?_
    intro i h
    by_contra n
    simp only [not_or] at n
    exact big ⟨u,r,i,⟨all _ hu,hu⟩,⟨m.j,hr⟩,⟨all _ h,h⟩,ur,Ne.symm n.1,Ne.symm n.2⟩
  have only (i) (h : m.Z i = .D) : i = r :=
    Classical.byContradiction (fun n => two ⟨i,h,n⟩)
  obtain ⟨w,k⟩ := (show ∃ w, Switch (m.Z w) from on)
  have wt := (adjBool_eq_true G _ _).mp (m.onSwitch k).2.2
  rcases k with s|s
  · exact m.narrowPath (u:=w) (v:=r) on (.inr s) (.inl hr) (by grind) wt rt
      (fun i h => .inr (only _ h))
  · exact m.narrowPath (u:=r) (v:=w) on (.inl hr) (.inr s) (by grind) rt wt
      (fun i h => .inl (only _ h))

#print axioms narrowPath
#print axioms path
end Deck
end Wow199.Last
