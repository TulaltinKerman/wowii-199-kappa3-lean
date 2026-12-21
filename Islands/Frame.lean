import Islands.Ordinary
open SimpleGraph
namespace Islands
variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} {S H A B X Y : Finset V}
  {a b c d e f l r h j : V}

/-- Optional outside arm running from the outer endpoint to a neighbour of h. -/
def Side (G : SimpleGraph V) (A : Finset V) (e h : V) : Prop :=
  (A = ∅ ∧ e = h) ∨ ∃ l, Route G A e l ∧ G.Adj l h

def Frame (G : SimpleGraph V) (H S : Finset V) (e f : V) : Prop :=
  ∃ A B h j, S = A ∪ H ∪ B ∧ (∀ x ∈ A, x ∉ H) ∧ (∀ x ∈ A, x ∉ B) ∧
    (∀ x ∈ B, x ∉ H) ∧ Side G A e h ∧ Route G H h j ∧ Side G B f j

theorem Side.add (W : Side G A c h) (P : Route G X a b) (bc : G.Adj b c)
    (sep : ∀ x ∈ X, x ∉ A) : Side G (X ∪ A) a h := by
  rcases W with ⟨rfl,rfl⟩ | ⟨l,Q,lh⟩
  · exact Or.inr ⟨b,by simpa using P,bc⟩
  exact Or.inr ⟨l,P.join Q bc sep,lh⟩

theorem Frame.rev (W : Frame G H S e f) : Frame G H S f e := by
  obtain ⟨A,B,h,j,rfl,ah,ab,bh,L,J,R⟩ := W
  exact ⟨B,A,j,h,by ext; grind,bh,by grind,ah,R,J.rev,L⟩

theorem Frame.extend (W : Frame G H Y c d) (P : Route G X a b) (bc : G.Adj b c)
    (xh : ∀ x ∈ X, x ∉ H) (sep : ∀ x ∈ X, x ∉ Y) : Frame G H (X ∪ Y) a d := by
  obtain ⟨A,B,h,j,rfl,ah,ab,bh,L,J,R⟩ := W
  exact ⟨X ∪ A,B,h,j,by ext; grind,by grind,by grind,bh,L.add P bc (by grind),J,R⟩

/-- A recursively joined piece either avoids H or contains it as one traversal. -/
theorem Piece.classify (P : Piece G H S e f) :
    (∀ x ∈ S, x ∉ H) ∨ Frame G H S e f := by
  induction P with
  | outer _ sep => exact Or.inl sep
  | hub J => exact Or.inr ⟨∅,∅,_,_,by simp,by simp,by simp,by simp,
      Or.inl ⟨rfl,rfl⟩,J,Or.inl ⟨rfl,rfl⟩⟩
  | join L R bc sep ihL ihR =>
    rcases ihL with lh | F
    · rcases ihR with rh | W
      · exact Or.inl (by grind)
      exact Or.inr (W.extend L.route bc lh sep)
    · rcases ihR with rh | W
      · right
        rw [Finset.union_comm]
        exact (F.rev.extend R.route.rev bc.symm rh (by grind)).rev
      obtain ⟨_,_,_,_,rfl,_,_,_,_,J,_⟩ := F
      obtain ⟨_,_,_,_,rfl,_⟩ := W
      have hn := J.start
      grind

omit [DecidableEq V] in
theorem Route.ends_ne (P : Route G H h j) (sz : 2 ≤ H.card) : h ≠ j := by
  rintro rfl
  obtain ⟨p,hp,cov⟩ := P
  have eq := (Walk.isPath_iff_nil.mp hp).eq_nil
  have hs : H = {h} := by ext; rw [← cov,eq]; simp
  simp [hs] at sz
end Islands

