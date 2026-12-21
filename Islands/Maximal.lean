import Islands.Frame
import Islands.Boundary

open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H K S D A B : Finset V} {e f h j : V}

structure Joinable (G : SimpleGraph V) (H K : Finset V) : Prop where
  inside : K ⊆ H
  size : 2 ≤ K.card
  port : ∀ a ∈ H, ∀ x ∉ H, G.Adj a x → a ∈ K
  path : ∀ a ∈ K, ∀ b ∈ K, a ≠ b → Route G H a b

/-- A partition of the outside into at most two components. Empty parts are allowed. -/
structure OutsideParts (G : SimpleGraph V) (H A B : Finset V) : Prop where
  cover : ∀ x ∉ H, x ∈ A ∨ x ∈ B
  ah : ∀ x ∈ A, x ∉ H
  bh : ∀ x ∈ B, x ∉ H
  sep : ∀ x ∈ A, x ∉ B
  none : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y
  ca : (G.induce (A : Set V)).Preconnected
  cb : (G.induce (B : Set V)).Preconnected

omit [DecidableEq V] in
theorem OutsideParts.flip (o : OutsideParts G H A B) : OutsideParts G H B A :=
  ⟨fun x hx => (o.cover x hx).symm,o.bh,o.ah,
    fun x hb ha => o.sep x ha hb,fun x hx y hy e => o.none y hy x hx e.symm,o.cb,o.ca⟩

def Meets (S A : Finset V) := A.Nonempty → ∃ x ∈ A, x ∈ S

/-- A maximal whole-hub piece cannot leave a connected outside component with
one arm contact and at least three attachments. -/
theorem frameObstruction (w : Frame G H S e f) (g : Joinable G H K)
    (m : Omitted G H S D) (small : OutsideSmall G H)
    (exits : ∀ x y : V, ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ Touch G D z)
    (contact : ∃ a ∈ S, a ∉ H ∧ Touch G D a) : False := by
  have can (k) (hk : k ∈ H) (tk : Touch G D k) : k ∈ K := by
    obtain ⟨d,hd,kd⟩ := tk
    exact g.port k hk d (fun h => m.away d hd (m.covered h)) kd
  obtain ⟨A,B,h,j,rfl,ah,ab,bh,L,J,R⟩ := w
  have lone (l) (lA : l ∈ A) (lh : G.Adj l h) : h ∈ K :=
    g.port h J.start l (ah l lA) lh.symm
  have rone (r) (rB : r ∈ B) (rj : G.Adj r j) : j ∈ K :=
    g.port j J.finish r (bh r rB) rj.symm
  obtain ⟨a,ha,an,ta⟩ := contact
  rcases L with ⟨rfl,rfl⟩ | ⟨l,P,lh⟩ <;> rcases R with ⟨rfl,rfl⟩ | ⟨r,Q,rj⟩
  · simp [an] at ha
  · rw [show (∅ : Finset V) ∪ H ∪ B = B ∪ H by ext; grind] at m exits
    exact oneArm m small Q J.rev rj bh exits
      (fun k hk tk => g.path _ (rone _ Q.finish rj) _ (can k hk tk))
  · rw [Finset.union_empty] at m exits
    exact oneArm m small P J lh ah exits
      (fun k hk tk => g.path _ (lone _ P.finish lh) _ (can k hk tk))
  · have arms : Arms G H A B e l h j r f :=
      ⟨P,Q.rev,J,lh,rj.symm,ah,ab,bh⟩
    exact arms.obstruction m small (J.ends_ne (g.size.trans (Finset.card_le_card g.inside)))
      exits ⟨a,by grind,ta⟩
      (fun k hk tk => ⟨g.path _ (lone _ P.finish lh) _ (can k hk tk),
        g.path _ (rone _ Q.finish rj) _ (can k hk tk)⟩)

theorem armExit (o : OutsideParts G H A B) (m : Omitted G H S D)
    (closed : ∀ t, t ∉ D → Touch G D t → t ∈ S)
    (ma : Meets S A) {d : V} (hd : d ∈ D) (da : d ∈ A) :
    ∃ a ∈ S, a ∉ H ∧ Touch G D a := by
  obtain ⟨y,ya,ys⟩ := ma ⟨d,da⟩
  obtain ⟨z,za,zd,tz⟩ := crossing o.ca da ya hd (fun h => m.away y h ys)
  exact ⟨z,closed z zd tz,o.ah z za,tz⟩

theorem maximalSpans [Fintype V] (rob : Robust G) (g : Joinable G H K)
    (o : OutsideParts G H A B) (small : OutsideSmall G H)
    (P : Piece G H S e f) (sub : H ⊆ S) (ma : Meets S A) (mb : Meets S B)
    (maximal : ∀ T, S ⊂ T → ∀ a b, ¬ Piece G H T a b) : S = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro d
  by_contra bad
  obtain ⟨D,hd,away,conn,closed⟩ := componentOutside G bad
  have m : Omitted G H S D := ⟨sub,away,conn,maximal⟩
  have ed : e ∉ D := fun eh => away _ eh P.route.start
  have exits (x y : V) : ∃ z ∈ S, z ≠ x ∧ z ≠ y ∧ Touch G D z := by
    obtain ⟨z,zd,zx,zy,tz⟩ := rob.boundary ⟨d,hd⟩ ed (m.endFree P) x y
    exact ⟨z,closed z zd tz,zx,zy,tz⟩
  rcases P.classify with out | w
  · obtain ⟨k,hk,_,_,_⟩ := Finset.one_lt_card.mp g.size
    exact out k (sub (g.inside hk)) (g.inside hk)
  apply frameObstruction w g m small exits
  rcases o.cover d (fun h => bad (sub h)) with da|db
  · exact armExit o m closed ma hd da
  · exact armExit o.flip m closed mb hd db
end Islands

