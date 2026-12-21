import Mathlib.Data.Finset.Max

namespace Islands

/-- A least-size row is empty when no column covers all the other groups. -/
theorem commonMiss {A I W : Type*} (L : Finset A) (hne : L.Nonempty)
    (group : A → I) (row : A → Finset W)
    (cross : ∀ a ∈ L, ∀ b ∈ L, group a ≠ group b →
      row a ⊆ row b ∨ row b ⊆ row a)
    (missing : ∀ a ∈ L, ∀ w ∈ row a, ∃ b ∈ L, group a ≠ group b ∧ w ∉ row b) :
    ∃ a ∈ L, row a = ∅ := by
  obtain ⟨a, ha, hmin⟩ := L.exists_min_image (fun t => (row t).card) hne
  refine ⟨a, ha, Finset.eq_empty_of_forall_notMem ?_⟩
  intro w hw
  obtain ⟨b, hb, hne', hwb⟩ := missing a ha w hw
  apply hwb
  rcases cross a ha b hb hne' with h | h
  · exact h hw
  · exact (Finset.eq_of_subset_of_card_le h (hmin b hb)) ▸ hw

end Islands
