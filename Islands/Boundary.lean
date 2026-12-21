import Islands.Ordinary
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {D A S : Finset V}
  {x y : V}

/-- Deleting any set of at most two vertices leaves a preconnected graph. -/
def Robust (G : SimpleGraph V) : Prop :=
  ∀ T : Finset V, T.card ≤ 2 → (G.induce (↑T : Set V)ᶜ).Preconnected

omit [DecidableEq V] in
theorem acrossWalk {W : Type*} {F : SimpleGraph W} (P : W → Prop)
    {a b : W} (w : F.Walk a b) (pa : P a) (pb : ¬ P b) :
    ∃ t, P t ∧ ∃ z, ¬ P z ∧ F.Adj t z := by
  classical
  induction w with
  | nil => contradiction
  | @cons u v w e _ ih =>
    by_cases h : P v
    · exact ih h pb
    exact ⟨u,pa,v,h,e⟩

omit [DecidableEq V] in
theorem crossing {T : Set V} (conn : (G.induce T).Preconnected)
    (hx : x ∈ T) (hy : y ∈ T) (xd : x ∈ D) (yd : y ∉ D) :
    ∃ z ∈ T, z ∉ D ∧ Touch G D z := by
  obtain ⟨w⟩ := conn ⟨x,hx⟩ ⟨y,hy⟩
  obtain ⟨u,hu,v,hv,e⟩ := acrossWalk (fun t : T => t.val ∈ D) w xd yd
  exact ⟨v.val,v.property,hv,u.val,hu,e.symm⟩

omit [DecidableEq V] in
theorem Robust.boundary (rob : Robust G) (ne : D.Nonempty)
    (yx : y ∉ D) (yn : ¬ Touch G D y) (a b : V) :
    ∃ z, z ∉ D ∧ z ≠ a ∧ z ≠ b ∧ Touch G D z := by
  classical
  let T := ({a,b} : Finset V).filter (fun x => x ∉ D ∧ Touch G D x)
  have sz : T.card ≤ 2 := (Finset.card_filter_le _ _).trans Finset.card_le_two
  obtain ⟨x,xd⟩ := ne
  obtain ⟨z,hz,zd,tz⟩ := crossing (rob T sz) (x := x) (y := y)
    (by simp [T,xd]) (by simp [T,yn]) xd yx
  have nz : z ≠ a ∧ z ≠ b := by simpa [T,zd,tz] using hz
  exact ⟨z,zd,nz.1,nz.2,tz⟩

theorem connectedInsert (conn : (G.induce (D : Set V)).Connected) (touch : Touch G D x) :
    (G.induce (↑(insert x D) : Set V)).Connected := by
  obtain ⟨y,hy,xy⟩ := touch
  let U : Set V := ↑(insert x D)
  have sub : (D : Set V) ⊆ U := by intro t ht; exact Finset.mem_insert_of_mem ht
  let i := (induceHomOfLE G sub).toHom
  refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨y,sub hy⟩,?_⟩
  rintro ⟨z,hz⟩
  rcases Finset.mem_insert.mp hz with rfl|h
  · exact (show (G.induce U).Adj ⟨y,sub hy⟩ ⟨_,hz⟩ from xy.symm).reachable
  · exact (conn.preconnected ⟨y,hy⟩ ⟨z,h⟩).map i

theorem componentOutside [Fintype V] (G : SimpleGraph V) (hx : x ∉ S) :
    ∃ D : Finset V, x ∈ D ∧ (∀ t ∈ D, t ∉ S) ∧ (G.induce (D : Set V)).Connected ∧
      ∀ t, t ∉ D → Touch G D t → t ∈ S := by
  classical
  let F := (Finset.univ : Finset (Finset V)).filter fun (D : Finset V) =>
    x ∈ D ∧ (∀ t ∈ D, t ∉ S) ∧ (G.induce (D : Set V)).Connected
  have h1 : (G.induce (↑({x} : Finset V) : Set V)).Connected := by
    refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨x,by simp⟩,?_⟩
    rintro ⟨z,hz⟩
    obtain rfl := Finset.mem_singleton.mp hz
    exact .rfl
  obtain ⟨D,hD,m⟩ := Finset.exists_max_image F Finset.card
    ⟨{x},Finset.mem_filter.mpr ⟨Finset.mem_univ _,by simp,by simpa using hx,h1⟩⟩
  obtain ⟨xd,away,conn⟩ := (Finset.mem_filter.mp hD).2
  refine ⟨D,xd,away,conn,?_⟩
  intro t td tt
  by_contra ts
  have mem : insert t D ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,by simp [xd],by grind,connectedInsert conn tt⟩
  have := m (insert t D) mem
  simp [Finset.card_insert_of_notMem td] at this
end Islands

