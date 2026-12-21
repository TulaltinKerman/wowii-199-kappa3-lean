import Islands.Arms
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}
  {H S D X Y Z A B C : Finset V} {a b u v e f r t l h j : V}

namespace Omitted
/-- Two forward cuts expose three independent vertices together with any point of D.
The chord u-v would reverse the middle piece and expose the two contacts. -/
theorem three (m : Omitted G H S D) (small : OutsideSmall G H)
    (P : Piece G H X e a) (Q : Piece G H Y u b) (R : Piece G H Z v f)
    (xy : ∀ x ∈ X, x ∉ Y) (xz : ∀ x ∈ X, x ∉ Z) (yz : ∀ x ∈ Y, x ∉ Z)
    (cov : X ∪ Y ∪ Z = S)
    (eh : e ∉ H) (uh : u ∉ H) (vh : v ∉ H)
    (au : G.Adj a u) (bv : G.Adj b v) (ta : Touch G D a) (tb : Touch G D b) : False := by
  subst S
  have dis : ∀ x ∈ X, x ∉ Y ∪ Z := by grind
  have M := P.join Q au xy
  have N := Q.join R bv yz
  have nte := m.endFree (M.join R bv (by grind))
  obtain ⟨ntu,eu⟩ := m.guard P N dis (by ext; grind) ta
  obtain ⟨ntv,ev⟩ := m.guard M R (by grind) rfl tb
  have uv : ¬ G.Adj u v := fun edge =>
    m.bridge P (Q.rev.join R edge yz) dis (by ext; grind) ta tb
  obtain ⟨d,hd,_⟩ := ta
  have hn := m.away d hd
  have ed : ¬ G.Adj e d := fun w => nte ⟨d,hd,w⟩
  have ud : ¬ G.Adj u d := fun w => ntu ⟨d,hd,w⟩
  have vd : ¬ G.Adj v d := fun w => ntv ⟨d,hd,w⟩
  have ex := P.route.start
  have uy := Q.route.start
  have vz := R.route.start
  apply small e u v d eh uh vh (fun w => hn (m.covered w))
  constructor
  · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil]; grind
  · simp [eu,ev,ed,uv,ud,vd]

set_option maxHeartbeats 900000 in
/-- At most one nonfinal contact on an outer arm. The adjacent pieces A and C
may be empty, and the endpoint e must lie outside H. -/
theorem uniqueOnArm (m : Omitted G H (A ∪ B ∪ C) D) (small : OutsideSmall G H)
    (P : Route G B r t) (bh : ∀ x ∈ B, x ∉ H) (eh : e ∉ H)
    (ab : ∀ x ∈ A, x ∉ B) (ac : ∀ x ∈ A, x ∉ C) (bc : ∀ x ∈ B, x ∉ C)
    (front : ∀ X ⊆ B, ∀ a, Piece G H X r a → Piece G H (A ∪ X) e a)
    (back : ∀ Z ⊆ B, ∀ v, Piece G H Z v t → Piece G H (Z ∪ C) v f)
    (ha : a ∈ B) (hb : b ∈ B) (at' : a ≠ t) (bt : b ≠ t)
    (ta : Touch G D a) (tb : Touch G D b) : a = b := by
  have impossible : ∀ (X Y Z : Finset V) (a b u v : V),
      X ∪ Y ∪ Z = B → (∀ x ∈ X, x ∉ Y) → (∀ x ∈ X, x ∉ Z) → (∀ x ∈ Y, x ∉ Z) →
      Route G X r a → Route G Y u b → Route G Z v t →
      G.Adj a u → G.Adj b v → Touch G D a → Touch G D b → False := by
    intro X Y Z a' b' u v cov xy xz yz PX PY PZ au bv ta' tb'
    subst B
    have hy := PY.start
    have hz := PZ.start
    have U := front X (by grind) a' (.outer PX (by grind))
    have W := back Z (by grind) v (.outer PZ (by grind))
    have M : Piece G H Y u b' := .outer PY (by grind)
    exact m.three small U M W (by grind) (by grind) (by grind) (by ext; grind)
      eh (bh u (by grind)) (bh v (by grind)) au bv ta' tb'
  by_contra ne
  obtain ⟨u,X,Y,rfl,sep,L,au,R⟩ := P.splitAt ha at'
  rcases Finset.mem_union.mp hb with hb|hb
  · obtain ⟨v,U,W,rfl,uw,U',bv,W'⟩ := L.splitAt hb (Ne.symm ne)
    exact impossible U W Y b a v u rfl uw (by grind) (by grind) U' W' R bv au tb ta
  · obtain ⟨v,U,W,rfl,uw,U',bv,W'⟩ := R.splitAt hb bt
    exact impossible X U W a b u v (by ext; grind) (by grind) (by grind) uw L U' W' au bv ta tb
end Omitted

namespace Arms
variable (P : Arms G H A B e l h j r f)
include P in
theorem rightUnique (m : Omitted G H (A ∪ H ∪ B) D) (small : OutsideSmall G H)
    (ha : a ∈ B) (hb : b ∈ B) (ta : Touch G D a) (tb : Touch G D b) : a = b := by
  have ab := P.ab
  have bh := P.bh
  have F := (Piece.outer P.left P.ah).join (.hub P.hub) P.lh P.ah
  have dis : ∀ x ∈ A ∪ H, x ∉ B := by grind
  have nf := m.endFree (F.join (.outer P.right P.bh) P.jr dis).rev
  have M : Omitted G H (A ∪ H ∪ B ∪ ∅) D := by simpa using m
  exact M.uniqueOnArm (f := f) small P.right P.bh (P.ah e P.left.start) dis
    (by simp) (by simp) (fun X sub a W => F.join W P.jr (by grind))
    (fun _ _ _ W => by simpa using W) ha hb (by rintro rfl; exact nf ta)
    (by rintro rfl; exact nf tb) ta tb

include P in
/-- Full two-arm obstruction, including the case with no contact in H. -/
theorem obstruction (m : Omitted G H (A ∪ H ∪ B) D) (small : OutsideSmall G H)
    (diff : h ≠ j)
    (exits : ∀ x y : V, ∃ z ∈ A ∪ H ∪ B, z ≠ x ∧ z ≠ y ∧ Touch G D z)
    (arm : ∃ a ∈ A ∪ B, Touch G D a)
    (reroute : ∀ k ∈ H, Touch G D k →
      (h ≠ k → Route G H h k) ∧ (j ≠ k → Route G H j k)) : False := by
  have nh := P.noHubContact m small diff exits arm reroute
  have flipM : Omitted G H (B ∪ H ∪ A) D := by
    rw [show B ∪ H ∪ A = A ∪ H ∪ B by ext; grind]
    exact m
  have loc (x) (hx : x ∈ A ∪ H ∪ B) (tx : Touch G D x) : x ∈ A ∨ x ∈ B := by
    have := fun h => nh x h tx
    grind
  have sameL := fun a b ha hb ta tb => P.flip.rightUnique flipM small (a := a) (b := b) ha hb ta tb
  have sameR := fun a b ha hb ta tb => P.rightUnique m small (a := a) (b := b) ha hb ta tb
  obtain ⟨x,hx,_,_,tx⟩ := exits e e
  obtain ⟨y,hy,yx,_,ty⟩ := exits x x
  obtain ⟨z,hz,zx,zy,tz⟩ := exits x y
  have ox := loc x hx tx
  have oy := loc y hy ty
  have oz := loc z hz tz
  grind
end Arms

/-- The one-arm case. The only possible hub contact is its attached end,
in which case the adjacent arm vertex cannot be a contact. -/
theorem oneArm (m : Omitted G H (A ∪ H) D) (small : OutsideSmall G H)
    (P : Route G A e l) (J : Route G H h j) (lh : G.Adj l h)
    (ah : ∀ x ∈ A, x ∉ H)
    (exits : ∀ x y : V, ∃ z ∈ A ∪ H, z ≠ x ∧ z ≠ y ∧ Touch G D z)
    (reroute : ∀ k ∈ H, Touch G D k → h ≠ k → Route G H h k) : False := by
  have W : Piece G H A e l := .outer P ah
  have loc (x) (hx : x ∈ A ∪ H) (tx : Touch G D x) : x ∈ A ∨ x = h := by
    rcases Finset.mem_union.mp hx with hx|hx
    · exact Or.inl hx
    by_cases ne : h = x
    · exact Or.inr ne.symm
    exact (m.endFree (W.join (.hub (reroute x hx tx ne)) lh ah).rev tx).elim
  have M : Omitted G H (∅ ∪ A ∪ H) D := by simpa using m
  have unique (a b) (ha : a ∈ A) (hb : b ∈ A) (na : a ≠ l) (nb : b ≠ l)
      (ta : Touch G D a) (tb : Touch G D b) : a = b :=
    M.uniqueOnArm (f := j) small P ah (ah _ P.start) (by simp) (by simp) ah
      (fun _ _ _ Y => by simpa using Y)
      (fun Z sub _ Y => Y.join (.hub J) lh (fun x hx => ah x (sub hx)))
      ha hb na nb ta tb
  obtain ⟨x,hx,xh,xl,tx⟩ := exits h l
  have xa := (loc x hx tx).resolve_right xh
  by_cases ht : Touch G D h
  · have nl : ¬ Touch G D l := fun tl => m.bridge W (.hub J) ah rfl tl ht
    obtain ⟨y,hy,yh,yx,ty⟩ := exits h x
    exact yx (unique y x ((loc y hy ty).resolve_right yh) xa (by rintro rfl; contradiction) xl ty tx)
  · obtain ⟨y,hy,yl,yx,ty⟩ := exits l x
    have ya := (loc y hy ty).resolve_right (by rintro rfl; contradiction)
    exact yx (unique y x ya xa yl xl ty tx)
end Islands

