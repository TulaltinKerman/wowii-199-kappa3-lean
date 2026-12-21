import WowEdge

namespace Wow199.Claw
open Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.ZeroMask
variable {V : Type} {B : V → V → Bool}
set_option maxHeartbeats 1400000

theorem chordless (sym : ∀ x y, B x y = B y x) (loop : ∀ x, B x x = false) (free : SixTreeFree B)
    {a b c d e f : V}
    (hab : B a b = true) (hac : B a c = false) (had : B a d = false) (hae : B a e = false) (haf : B a f = false) (hbc : B b c = true) (hbd : B b d = false) (hbe : B b e = false) (hbf : B b f = false) (hcd : B c d = true) (hce : B c e = false) (hcf : B c f = false) (hde : B d e = true) (hdf : B d f = false) (hef : B e f = true) : False := by
  have hba := (sym b a).trans hab
  have hca := (sym c a).trans hac
  have hda := (sym d a).trans had
  have hea := (sym e a).trans hae
  have hfa := (sym f a).trans haf
  have hcb := (sym c b).trans hbc
  have hdb := (sym d b).trans hbd
  have heb := (sym e b).trans hbe
  have hfb := (sym f b).trans hbf
  have hdc := (sym d c).trans hcd
  have hec := (sym e c).trans hce
  have hfc := (sym f c).trans hcf
  have hed := (sym e d).trans hde
  have hfd := (sym f d).trans hdf
  have hfe := (sym f e).trans hef
  have ne {x y} (h : B x y = true) : x ≠ y := fun eq => by subst y; rw [loop] at h; contradiction
  have sep {x y z} (h : B x z = true) (g : B y z = false) : x ≠ y := by
    intro e; subst y; rw [g] at h; contradiction
  have nd : [a,b,c,d,e,f].Nodup := by simp [ne hab,(sep hcd had).symm,sep hab hdb,sep hab heb,sep hab hfb,ne hbc,sep hba hda,sep hba hea,sep hba hfa,ne hcd,sep hcb heb,sep hcb hfb,ne hde,sep hdc hfc,ne hef]
  let T := fun i : Nat => [a,b,c,d,e,f][i]?.getD a
  let w := [0,1,2,3,4,5]
  let mat := fun i j : Nat => ([2,5,10,20,40,16][i]?.getD 0 : Nat).testBit j
  have ok : Wow199.K14.treeOn mat w = true := by decide
  have no := free T w rfl nd
  have eq : ∀ i ∈ w, ∀ j ∈ w, B (T i) (T j) = mat i j := by
    intro i hi j hj
    simp only [w,List.mem_cons,List.not_mem_nil,or_false] at hi hj
    rcases hi with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hj with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [T,loop,hab,hba,hac,hca,had,hda,hae,hea,haf,hfa,hbc,hcb,hbd,hdb,hbe,heb,hbf,hfb,hcd,hdc,hce,hec,hcf,hfc,hde,hed,hdf,hfd,hef,hfe] <;> rfl
  rw [treeOn_congr _ mat w (by simp [w]) eq,ok] at no
  contradiction

def hits (B : V → V → Bool) (a b d z : V) :=
  (B a z).toNat + (B b z).toNat + (B d z).toNat

theorem count (a b d : V) (D : List V) (m : Nat) (h : ∀ z ∈ D, m ≤ hits B a b d z) :
    m * D.length ≤ (D.filter (B a)).length + (D.filter (B b)).length + (D.filter (B d)).length := by
  induction D with
  | nil => simp
  | cons u t ih =>
    specialize ih (fun x hx => h x (by simp [hx]))
    have k := h u (by simp)
    simp only [List.filter_cons,List.length_cons,Nat.mul_succ]
    unfold hits at k
    cases e : B a u <;> cases f : B b u <;> cases g : B d u <;>
      simp [e,f,g] at k ⊢ <;> omega

theorem tight {m n p q r x y z : Nat}
    (size : m+n = 5) (bd : m ≤ 3)
    (sum : 2*n ≤ x+y+z)
    (one : p+x ≤ 3 ∧ x+m ≤ 3+p)
    (two : q+y ≤ 3 ∧ y+m ≤ 3+q)
    (three : r+z ≤ 3 ∧ z+m ≤ 3+r) :
    m=2 ∧ n=3 ∧ x=2 ∧ y=2 ∧ z=2 ∧ p+q+r=3 := by
  have h : m=0 ∨ m=1 ∨ m=2 ∨ m=3 := by omega
  rcases h with h|h|h|h <;> omega

theorem privateChoice {P : List V} (a b d : V) (m : P.length = 2)
    (pos : ∀ z ∈ P, 1 ≤ hits B a b d z)
    (sum : (P.filter (B a)).length + (P.filter (B b)).length + (P.filter (B d)).length = 3) :
    ∃ z ∈ P, hits B a b d z = 1 := by
  by_contra bad
  have bound (z) (hz : z ∈ P) : 2 ≤ hits B a b d z := by
    have h := pos z hz
    have ne : hits B a b d z ≠ 1 := fun e => bad ⟨z,hz,e⟩
    omega
  have t := count a b d P 2 bound
  omega

end Wow199.Claw
