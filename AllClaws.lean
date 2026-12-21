import WowJoining
namespace Wow199.Isle
open SimpleGraph Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five Wow199.MathlibBridge
variable {V : Type} {G : SimpleGraph V} {B : V → V → Bool}
variable {a b c d p q r s t u v w x y z : V}
set_option maxHeartbeats 2300000


def IsolatedRemote (B : V → V → Bool) (a b d : V) :=
  ∀ x y, Quiet B a b d x → Quiet B a b d y → B x y = false

def AllIsolated (B : V → V → Bool) :=
  ∀ c a b d r s, Frame B c a b d r s →
    (∀ x, Quiet B a b d x → Regular B a b d x) → IsolatedRemote B a b d

/-- The same obstruction holds simultaneously for every eligible choice of claw.
    At least one such choice exists. -/
def Stuck (B : V → V → Bool) :=
  Ground B ∧ Clean B ∧ ∀ c a b d r s, Frame B c a b d r s →
    (∀ x, Quiet B a b d x → Regular B a b d x) →
      Docks B c a b d ∧ Pending B c a b d ∧ ¬ Covered B c a b d

theorem Docks.cleanAgain (m : Docks B c a b d) : Clean B := by
  obtain ⟨q,t,u,v,n⟩ := m.two
  refine ⟨c,a,b,d,q,t,m.g.framing m.f u v (fun h => n (m.same h)),?_⟩
  intro x _
  constructor
  · intro i j h k ne
    exact (ne ((m.same h).symm.trans (m.same k))).elim
  · rintro p ⟨y,s,e⟩ z l
    have eq : y = z := (m.same s).symm.trans (m.same l)
    exact eq ▸ e.2.2

theorem underEveryClaw [Fintype V] [DecidableEq V] (g : Ground (adjBool G))
    (cl : Clean (adjBool G)) (bad : ¬ Traceable G) (short : AllIsolated (adjBool G)) :
    Stuck (adjBool G) := by
  refine ⟨g,cl,?_⟩
  intro c a b d r s fr reg
  have rs : r ≠ s := fun eq => fr.diff (eq ▸ (show Section (adjBool G) a b d r r from .refl _ fr.first))
  have m : Docks (adjBool G) c a b d :=
    ⟨g,fr.fork,⟨r,s,fr.first,fr.second,rs⟩,short _ _ _ _ _ _ fr reg⟩
  exact ⟨m,m.pending bad,fun h => bad (covered_lift g fr reg h)⟩

theorem fewer (G : SimpleGraph V) [Fintype V] {K : Set V} [Fintype K]
    (sel : Selection (adjBool G) a b d K) (fail : ¬ IsolatedRemote (adjBool G) a b d) :
    Fintype.card K < Fintype.card V := by
  apply Fintype.card_lt_of_injective_not_surjective (Subtype.val : K → V) Subtype.val_injective
  intro all
  apply fail
  intro x y u v
  obtain ⟨i,rfl⟩ := all x
  obtain ⟨j,rfl⟩ := all y
  apply Bool.eq_false_iff.mpr
  intro e
  have eq := sel.2 _ _ (.step (.refl _ u) v e) i.property j.property
  exact ((adjBool_eq_true G _ _).mp e).ne eq

/-- A copy of an induced subgraph. The vertex map preserves edges and nonedges. -/
def Remnant (G : SimpleGraph V) :=
  ∃ (W : Type) (_ : Fintype W) (dec : DecidableEq W) (H : SimpleGraph W) (f : W → V),
    Function.Injective f ∧ (∀ x y, H.Adj x y ↔ G.Adj (f x) (f y)) ∧
    ¬ @Traceable W dec H ∧ Stuck (adjBool H)

theorem descend (n : Nat) :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V ≤ n → Ground (adjBool G) → Clean (adjBool G) → ¬ Traceable G → Remnant G := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V inst dec G size g cl bad
    by_cases short : AllIsolated (adjBool G)
    · exact ⟨V,inst,dec,G,id,Function.injective_id,fun _ _ => Iff.rfl,bad,underEveryClaw g cl bad short⟩
    unfold AllIsolated at short
    push Not at short
    obtain ⟨c,a,b,d,r,s,fr,reg,fail⟩ := short
    obtain ⟨K,k⟩ := (show ∃ K : Set V, Selection (adjBool G) a b d K from g.select a b d)
    have smaller := lt_of_lt_of_le (fewer G (K:=K) k fail) size
    obtain ⟨C,A,D,E,_,_,_,_,m⟩ := reduceDocks g fr reg (K:=K) k
    have nopath : ¬ Traceable (G.induce K) := fun h => bad (traceable_of_retained G g reg K k.1 h)
    obtain ⟨W,t,e,H,f,inj,adj,bad',stuck⟩ :=
      ih _ smaller K (G.induce K) le_rfl m.g m.cleanAgain nopath
    exact ⟨W,t,e,H,fun w => (f w).val,Subtype.val_injective.comp inj,adj,bad',stuck⟩

#print axioms descend
end Wow199.Isle

namespace Wow199.MathlibBridge
open SimpleGraph Wow199.ZeroBridge Wow199.Splice Wow199.Five Wow199.Isle
variable {V : Type} [Fintype V] [DecidableEq V]

theorem residual_all_claws (G : SimpleGraph V)
    (hk : G.vertexConnectivity = 3)
    (hTree : G.largestInducedTreeSize - 2 ≤ G.vertexConnectivity) :
    (∃ x y, ∃ p : G.Walk x y, p.IsHamiltonian) ∨ Remnant G := by
  by_cases ok : Traceable G
  · exact .inl ok
  rcases residual_isles G hk hTree with t|⟨no,c,a,b,d,r,s,_,_,_,_,fr,reg⟩
  · exact .inl t
  have g : Ground (adjBool G) := ⟨adjBool_symm G,adjBool_loop G,
    sixTreeFree_of_largest_le_five G (by omega),
    fun y l k => no y l ((isStar_bool_iff G y l 4).mp k),
    avoidTwo_of_induced_connected G (small_delete_of_vertexConnectivity_three G hk)⟩
  exact .inr (descend _ V G le_rfl g ⟨c,a,b,d,r,s,fr,reg⟩ ok)

#print axioms residual_all_claws
end Wow199.MathlibBridge
