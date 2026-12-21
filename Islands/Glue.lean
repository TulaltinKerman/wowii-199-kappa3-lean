import Islands.Maximal
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
  {H K A B S : Finset V}

/-- A whole-hub path meeting every nonempty part. -/
def Candidate (G : SimpleGraph V) (H A B S : Finset V) : Prop :=
  H ⊆ S ∧ Meets S A ∧ Meets S B ∧ ∃ e f, Piece G H S e f

omit [Fintype V] in
theorem firstEdge (rob : Robust G) (g : Joinable G H K)
    (o : OutsideParts G H A B) (ha : A.Nonempty) :
    ∃ a ∈ A, ∃ k ∈ K, G.Adj a k := by
  obtain ⟨x,hx⟩ := ha
  obtain ⟨y,hy,_,_,_⟩ := Finset.one_lt_card.mp g.size
  have conn : (G.induce (Set.univ : Set V)).Preconnected := by
    have empty : (↑(∅ : Finset V) : Set V)ᶜ = Set.univ := by ext; simp
    rw [← empty]
    exact rob ∅ (by simp)
  obtain ⟨z,_,za,a,ap,za'⟩ := crossing conn (Set.mem_univ x) (Set.mem_univ y)
    hx (fun t => o.ah y t (g.inside hy))
  have zh : z ∈ H := by
    by_contra bad
    exact o.none a ap z ((o.cover z bad).resolve_left za) za'.symm
  exact ⟨a,ap,z,g.port z zh a (o.ah a ap) za',za'.symm⟩

omit [Fintype V] in
theorem seedOne (rob : Robust G) (g : Joinable G H K)
    (o : OutsideParts G H A B) (ha : A.Nonempty) (hb : ¬ B.Nonempty) :
    ∃ S, Candidate G H A B S := by
  obtain ⟨a,aa,k,hk,ak⟩ := firstEdge rob g o ha
  obtain ⟨j,hj,jk⟩ := Finset.exists_mem_ne g.size k
  have dis : ∀ x ∈ ({a} : Finset V), x ∉ H := by simpa using o.ah a aa
  have L : Piece G H {a} a a := .outer (.single G _) dis
  exact ⟨{a} ∪ H, by grind, fun _ => ⟨a,aa,by simp⟩,fun h => (hb h).elim,
    a,j,L.join (.hub (g.path k hk j hj jk.symm)) ak dis⟩

omit [Fintype V] in
theorem seed (rob : Robust G) (g : Joinable G H K) (o : OutsideParts G H A B) :
    ∃ S, Candidate G H A B S := by
  by_cases ha : A.Nonempty
  · by_cases hb : B.Nonempty
    · obtain ⟨a,aa,k,hk,ak⟩ := firstEdge rob g o ha
      have an : ¬ Touch G B a := by
        rintro ⟨b,bb,ab⟩
        exact o.none a aa b bb ab
      obtain ⟨j,jb,jk,_,b,bb,jb'⟩ := rob.boundary hb (o.sep a aa) an k k
      have jh : j ∈ H := by
        by_contra bad
        exact o.none j ((o.cover j bad).resolve_right jb) b bb jb'
      have aj : a ≠ b := fun eq => o.sep a aa (eq.symm ▸ bb)
      have ad : ∀ x ∈ ({a} : Finset V), x ∉ H := by simpa using o.ah a aa
      have bd : ∀ x ∈ ({b} : Finset V), x ∉ H := by simpa using o.bh b bb
      have L : Piece G H {a} a a := .outer (.single G _) ad
      have R : Piece G H {b} b b := .outer (.single G _) bd
      have J := g.path k hk j (g.port j jh b (o.bh b bb) jb') jk.symm
      exact ⟨{a} ∪ H ∪ {b},by grind,fun _ => ⟨a,aa,by simp⟩,fun _ => ⟨b,bb,by simp⟩,
        a,b,(L.join (.hub J) ak ad).join R jb' (by grind)⟩
    exact seedOne rob g o ha hb
  · by_cases hb : B.Nonempty
    · obtain ⟨T,sub,mb,ma,p⟩ := seedOne rob g o.flip hb ha
      exact ⟨T,sub,ma,mb,p⟩
    obtain ⟨a,ka,b,kb,ne⟩ := Finset.one_lt_card.mp g.size
    exact ⟨H,Finset.Subset.refl _,fun h => (ha h).elim,fun h => (hb h).elim,
      a,b,.hub (g.path a ka b kb ne)⟩

/-- General longest-path gluing theorem. The two parts may be empty.
The only prescribed traversals are internal to the hub H. -/
theorem glue (rob : Robust G) (g : Joinable G H K) (o : OutsideParts G H A B)
    (small : OutsideSmall G H) :
    ∃ e f, ∃ p : G.Walk e f, p.IsHamiltonian := by
  classical
  let F := (Finset.univ : Finset (Finset V)).filter (Candidate G H A B)
  obtain ⟨T,init⟩ := seed rob g o
  obtain ⟨S,hS,m⟩ := Finset.exists_max_image F Finset.card
    ⟨T,Finset.mem_filter.mpr ⟨Finset.mem_univ _,init⟩⟩
  obtain ⟨sub,ma,mb,e,f,P⟩ := (Finset.mem_filter.mp hS).2
  have maximal (Y : Finset V) (ss : S ⊂ Y) (a b : V) (Q : Piece G H Y a b) : False := by
    have sy := (Finset.ssubset_def.mp ss).1
    have mono (X : Finset V) (h : Meets S X) : Meets Y X := by
      intro nx
      obtain ⟨x,hx,xs⟩ := h nx
      exact ⟨x,hx,sy xs⟩
    have mem : Y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun _ hx => sy (sub hx),mono A ma,mono B mb,a,b,Q⟩
    exact (Finset.card_lt_card ss).not_ge (m Y mem)
  have span := maximalSpans rob g o small P sub ma mb maximal
  subst S
  exact ⟨e,f,P.route.hamilton⟩
end Islands

