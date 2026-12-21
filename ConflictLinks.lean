import ConflictMark
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y i j u v w z : V}
set_option maxHeartbeats 9000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
namespace Board
variable (m : Board B a b d c p q r t)
include m

theorem edgeAA (hx : Mark B a b d c p q r t x .A) (hy : Mark B a b d c p q r t y .A)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z0 =>
    cases hy with
    | z0 => exact (n rfl).elim
    | z8 k _ => exact m.g.flip k.ea
  | z8 h _ =>
    cases hy with
    | z0 => exact h.ea
    | z8 k _ => exact m.collision h k n

theorem edgeAS (hx : Mark B a b d c p q r t x .A) (hy : Mark B a b d c p q r t y .S)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z0 =>
    cases hy with
    | z4 => exact m.host.eap
    | z11 k _ => exact m.g.flip k.ea
    | z20 k _ => exact m.g.flip k.ea
  | z8 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n

theorem edgeSS (hx : Mark B a b d c p q r t x .S) (hy : Mark B a b d c p q r t y .S)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z4 =>
    cases hy with
    | z4 => exact (n rfl).elim
    | z11 k _ => exact m.g.flip k.ep
    | z20 k _ => exact m.g.flip k.ep
  | z11 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n
  | z20 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n

theorem edgeA0A0 (hx : Mark B a b d c p q r t x .A0) (hy : Mark B a b d c p q r t y .A0)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z6 h _ =>
    cases hy with
    | z6 k _ => exact m.collision h k n

theorem edgeB0B0 (hx : Mark B a b d c p q r t x .B0) (hy : Mark B a b d c p q r t y .B0)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z7 h _ =>
    cases hy with
    | z7 k _ => exact m.collision h k n

theorem edgeBlBl (hx : Mark B a b d c p q r t x .Bl) (hy : Mark B a b d c p q r t y .Bl)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z1 =>
    cases hy with
    | z1 => exact (n rfl).elim
    | z9 k _ => exact m.g.flip k.eb
  | z9 h _ =>
    cases hy with
    | z1 => exact h.eb
    | z9 k _ => exact m.collision h k n

theorem edgeBrBr (hx : Mark B a b d c p q r t x .Br) (hy : Mark B a b d c p q r t y .Br)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z2 =>
    cases hy with
    | z2 => exact (n rfl).elim
    | z10 k _ => exact m.g.flip k.ed
  | z10 h _ =>
    cases hy with
    | z2 => exact h.ed
    | z10 k _ => exact m.collision h k n

theorem edgeFlBl (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .Bl)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z1 => exact h.eb
    | z9 k _ => exact m.collision h k n

theorem edgeFrBr (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .Br)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z2 => exact h.ed
    | z10 k _ => exact m.collision h k n

theorem edgeMD (hx : Mark B a b d c p q r t x .M) (hy : Mark B a b d c p q r t y .D)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z19 h _ =>
    cases hy with
    | z5 => exact h.er
    | z13 k _ => exact m.collision h k n
    | z15 k _ => exact m.collision h k n
    | z21 k _ => exact m.collision h k n

theorem edgeUA (hx : Mark B a b d c p q r t x .U) (hy : Mark B a b d c p q r t y .A)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z3 =>
    cases hy with
    | z0 => exact (m.g.flip m.host.eac)
    | z8 k _ => exact m.g.flip k.ec
  | z14 h _ =>
    cases hy with
    | z0 => exact h.ea
    | z8 k _ => exact m.collision h k n
  | z16 h _ =>
    cases hy with
    | z0 => exact h.ea
    | z8 k _ => exact m.collision h k n

theorem edgeUS (hx : Mark B a b d c p q r t x .U) (hy : Mark B a b d c p q r t y .S)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z3 =>
    cases hy with
    | z4 => exact m.host.ecp
    | z11 k _ => exact m.g.flip k.ec
    | z20 k _ => exact m.g.flip k.ec
  | z14 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n
  | z16 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n

theorem edgeFlA (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .A)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z0 => exact h.ea
    | z8 k _ => exact m.collision h k n

theorem edgeFlS (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .S)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n

theorem edgeFrA (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .A)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z0 => exact h.ea
    | z8 k _ => exact m.collision h k n

theorem edgeFrS (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .S)
    (n : x ≠ y) : B x y = true := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z4 => exact h.ep
    | z11 k _ => exact m.collision h k n
    | z20 k _ => exact m.collision h k n

theorem noFlB0 (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .B0)
    (n : x ≠ y) : False := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z7 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noFlBm (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .Bm)
    (n : x ≠ y) : False := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z12 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noFlM (hx : Mark B a b d c p q r t x .Fl) (hy : Mark B a b d c p q r t y .M)
    (n : x ≠ y) : False := by
  cases hx with
  | z17 h _ =>
    cases hy with
    | z19 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noFrB0 (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .B0)
    (n : x ≠ y) : False := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z7 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noFrBm (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .Bm)
    (n : x ≠ y) : False := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z12 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noFrM (hx : Mark B a b d c p q r t x .Fr) (hy : Mark B a b d c p q r t y .M)
    (n : x ≠ y) : False := by
  cases hx with
  | z18 h _ =>
    cases hy with
    | z19 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem noA0M (hx : Mark B a b d c p q r t x .A0) (hy : Mark B a b d c p q r t y .M)
    (n : x ≠ y) : False := by
  cases hx with
  | z6 h _ =>
    cases hy with
    | z19 k _ => exact Bool.eq_false_iff.mp (show false = false from rfl) (m.collision h k n)

theorem A0a (hx : Mark B a b d c p q r t x .A0) : B x a = true := by
  cases hx with
  | z6 h _ => exact h.ea

theorem B0b (hx : Mark B a b d c p q r t x .B0) : B x b = true := by
  cases hx with
  | z7 h _ => exact h.eb

theorem Sa (hx : Mark B a b d c p q r t x .S) : B x a = true := by
  cases hx with
  | z4 => exact (m.g.flip m.host.eap)
  | z11 h _ => exact h.ea
  | z20 h _ => exact h.ea

theorem Sb (hx : Mark B a b d c p q r t x .S) : B x b = false := by
  cases hx with
  | z4 => exact (m.g.flip m.host.ebp)
  | z11 h _ => exact h.eb
  | z20 h _ => exact h.eb

theorem Sd (hx : Mark B a b d c p q r t x .S) : B x d = false := by
  cases hx with
  | z4 => exact (m.g.flip m.host.edp)
  | z11 h _ => exact h.ed
  | z20 h _ => exact h.ed

theorem St (hx : Mark B a b d c p q r t x .S) : B x t = false := by
  cases hx with
  | z4 => exact m.host.ept
  | z11 h _ => exact h.et
  | z20 h _ => exact h.et

theorem Dq (hx : Mark B a b d c p q r t x .D) : B x q = false := by
  cases hx with
  | z5 => exact (m.g.flip m.host.eqr)
  | z13 h _ => exact h.eq
  | z15 h _ => exact h.eq
  | z21 h _ => exact h.eq

theorem Da (hx : Mark B a b d c p q r t x .D) : B x a = false := by
  cases hx with
  | z5 => exact (m.g.flip m.host.ear)
  | z13 h _ => exact h.ea
  | z15 h _ => exact h.ea
  | z21 h _ => exact h.ea

theorem Db (hx : Mark B a b d c p q r t x .D) : B x b = true := by
  cases hx with
  | z5 => exact (m.g.flip m.host.ebr)
  | z13 h _ => exact h.eb
  | z15 h _ => exact h.eb
  | z21 h _ => exact h.eb

theorem Dd (hx : Mark B a b d c p q r t x .D) : B x d = true := by
  cases hx with
  | z5 => exact (m.g.flip m.host.edr)
  | z13 h _ => exact h.ed
  | z15 h _ => exact h.ed
  | z21 h _ => exact h.ed

theorem Ma (hx : Mark B a b d c p q r t x .M) : B x a = false := by
  cases hx with
  | z19 h _ => exact h.ea

theorem Mb (hx : Mark B a b d c p q r t x .M) : B x b = true := by
  cases hx with
  | z19 h _ => exact h.eb

theorem Md (hx : Mark B a b d c p q r t x .M) : B x d = true := by
  cases hx with
  | z19 h _ => exact h.ed

theorem Mq (hx : Mark B a b d c p q r t x .M) : B x q = true := by
  cases hx with
  | z19 h _ => exact h.eq

theorem Mt (hx : Mark B a b d c p q r t x .M) : B x t = false := by
  cases hx with
  | z19 h _ => exact h.et

theorem Fla (hx : Mark B a b d c p q r t x .Fl) : B x a = true := by
  cases hx with
  | z17 h _ => exact h.ea

theorem Flb (hx : Mark B a b d c p q r t x .Fl) : B x b = true := by
  cases hx with
  | z17 h _ => exact h.eb

theorem Flt (hx : Mark B a b d c p q r t x .Fl) : B x t = true := by
  cases hx with
  | z17 h _ => exact h.et

theorem Flq (hx : Mark B a b d c p q r t x .Fl) : B x q = false := by
  cases hx with
  | z17 h _ => exact h.eq

theorem Fra (hx : Mark B a b d c p q r t x .Fr) : B x a = true := by
  cases hx with
  | z18 h _ => exact h.ea

theorem Frd (hx : Mark B a b d c p q r t x .Fr) : B x d = true := by
  cases hx with
  | z18 h _ => exact h.ed

theorem Frt (hx : Mark B a b d c p q r t x .Fr) : B x t = true := by
  cases hx with
  | z18 h _ => exact h.et

theorem Frq (hx : Mark B a b d c p q r t x .Fr) : B x q = false := by
  cases hx with
  | z18 h _ => exact h.eq

theorem Uq (hx : Mark B a b d c p q r t x .U) : B x q = false := by
  cases hx with
  | z3 => exact m.host.ecq
  | z14 h _ => exact h.eq
  | z16 h _ => exact h.eq

theorem Up (hx : Mark B a b d c p q r t x .U) : B x p = true := by
  cases hx with
  | z3 => exact m.host.ecp
  | z14 h _ => exact h.ep
  | z16 h _ => exact h.ep

theorem Flp (hx : Mark B a b d c p q r t x .Fl) : B x p = true := by
  cases hx with
  | z17 h _ => exact h.ep

theorem Frp (hx : Mark B a b d c p q r t x .Fr) : B x p = true := by
  cases hx with
  | z18 h _ => exact h.ep

theorem Blc (hx : Mark B a b d c p q r t x .Bl) : B x c = true := by
  cases hx with
  | z1 => exact m.host.ebc
  | z9 h _ => exact h.ec

theorem Brc (hx : Mark B a b d c p q r t x .Br) : B x c = true := by
  cases hx with
  | z2 => exact m.host.edc
  | z10 h _ => exact h.ec

theorem Bmc (hx : Mark B a b d c p q r t x .Bm) : B x c = true := by
  cases hx with
  | z12 h _ => exact h.ec

theorem ata {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = a) : s = .A := by
  cases hx with
  | remote h => exact ((m.starOut (x:=a) (by simp)).1 (n ▸ h)).elim
  | z0 => exact rfl
  | z1 => exact (m.host.nab.symm n).elim
  | z2 => exact (m.host.nad.symm n).elim
  | z3 => exact (m.host.nac.symm n).elim
  | z4 => exact (m.host.nap.symm n).elim
  | z5 => exact (m.host.nar.symm n).elim
  | z6 h _ => exact (h.na n).elim
  | z7 h _ => exact (h.na n).elim
  | z8 h _ => exact rfl
  | z9 h _ => exact (h.na n).elim
  | z10 h _ => exact (h.na n).elim
  | z11 h _ => exact (h.na n).elim
  | z12 h _ => exact (h.na n).elim
  | z13 h _ => exact (h.na n).elim
  | z14 h _ => exact (h.na n).elim
  | z15 h _ => exact (h.na n).elim
  | z16 h _ => exact (h.na n).elim
  | z17 h _ => exact (h.na n).elim
  | z18 h _ => exact (h.na n).elim
  | z19 h _ => exact (h.na n).elim
  | z20 h _ => exact (h.na n).elim
  | z21 h _ => exact (h.na n).elim

theorem atb {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = b) : s = .Bl := by
  cases hx with
  | remote h => exact ((m.starOut (x:=b) (by simp)).1 (n ▸ h)).elim
  | z0 => exact (m.host.nab n).elim
  | z1 => exact rfl
  | z2 => exact (m.host.nbd.symm n).elim
  | z3 => exact (m.host.nbc.symm n).elim
  | z4 => exact (m.host.nbp.symm n).elim
  | z5 => exact (m.host.nbr.symm n).elim
  | z6 h _ => exact (h.nb n).elim
  | z7 h _ => exact (h.nb n).elim
  | z8 h _ => exact (h.nb n).elim
  | z9 h _ => exact rfl
  | z10 h _ => exact (h.nb n).elim
  | z11 h _ => exact (h.nb n).elim
  | z12 h _ => exact (h.nb n).elim
  | z13 h _ => exact (h.nb n).elim
  | z14 h _ => exact (h.nb n).elim
  | z15 h _ => exact (h.nb n).elim
  | z16 h _ => exact (h.nb n).elim
  | z17 h _ => exact (h.nb n).elim
  | z18 h _ => exact (h.nb n).elim
  | z19 h _ => exact (h.nb n).elim
  | z20 h _ => exact (h.nb n).elim
  | z21 h _ => exact (h.nb n).elim

theorem atd {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = d) : s = .Br := by
  cases hx with
  | remote h => exact ((m.starOut (x:=d) (by simp)).1 (n ▸ h)).elim
  | z0 => exact (m.host.nad n).elim
  | z1 => exact (m.host.nbd n).elim
  | z2 => exact rfl
  | z3 => exact (m.host.ndc.symm n).elim
  | z4 => exact (m.host.ndp.symm n).elim
  | z5 => exact (m.host.ndr.symm n).elim
  | z6 h _ => exact (h.nd n).elim
  | z7 h _ => exact (h.nd n).elim
  | z8 h _ => exact (h.nd n).elim
  | z9 h _ => exact (h.nd n).elim
  | z10 h _ => exact rfl
  | z11 h _ => exact (h.nd n).elim
  | z12 h _ => exact (h.nd n).elim
  | z13 h _ => exact (h.nd n).elim
  | z14 h _ => exact (h.nd n).elim
  | z15 h _ => exact (h.nd n).elim
  | z16 h _ => exact (h.nd n).elim
  | z17 h _ => exact (h.nd n).elim
  | z18 h _ => exact (h.nd n).elim
  | z19 h _ => exact (h.nd n).elim
  | z20 h _ => exact (h.nd n).elim
  | z21 h _ => exact (h.nd n).elim

theorem atc {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = c) : s = .U := by
  cases hx with
  | remote h => exact ((m.starOut (x:=c) (by simp)).1 (n ▸ h)).elim
  | z0 => exact (m.host.nac n).elim
  | z1 => exact (m.host.nbc n).elim
  | z2 => exact (m.host.ndc n).elim
  | z3 => exact rfl
  | z4 => exact (m.host.ncp.symm n).elim
  | z5 => exact (m.host.ncr.symm n).elim
  | z6 h _ => exact (h.nc n).elim
  | z7 h _ => exact (h.nc n).elim
  | z8 h _ => exact (h.nc n).elim
  | z9 h _ => exact (h.nc n).elim
  | z10 h _ => exact (h.nc n).elim
  | z11 h _ => exact (h.nc n).elim
  | z12 h _ => exact (h.nc n).elim
  | z13 h _ => exact (h.nc n).elim
  | z14 h _ => exact rfl
  | z15 h _ => exact (h.nc n).elim
  | z16 h _ => exact rfl
  | z17 h _ => exact (h.nc n).elim
  | z18 h _ => exact (h.nc n).elim
  | z19 h _ => exact (h.nc n).elim
  | z20 h _ => exact (h.nc n).elim
  | z21 h _ => exact (h.nc n).elim

theorem atp {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = p) : s = .S := by
  cases hx with
  | remote h => exact (m.g.bright m.i (n ▸ h)).elim
  | z0 => exact (m.host.nap n).elim
  | z1 => exact (m.host.nbp n).elim
  | z2 => exact (m.host.ndp n).elim
  | z3 => exact (m.host.ncp n).elim
  | z4 => exact rfl
  | z5 => exact (m.host.npr.symm n).elim
  | z6 h _ => exact (h.np n).elim
  | z7 h _ => exact (h.np n).elim
  | z8 h _ => exact (h.np n).elim
  | z9 h _ => exact (h.np n).elim
  | z10 h _ => exact (h.np n).elim
  | z11 h _ => exact rfl
  | z12 h _ => exact (h.np n).elim
  | z13 h _ => exact (h.np n).elim
  | z14 h _ => exact (h.np n).elim
  | z15 h _ => exact (h.np n).elim
  | z16 h _ => exact (h.np n).elim
  | z17 h _ => exact (h.np n).elim
  | z18 h _ => exact (h.np n).elim
  | z19 h _ => exact (h.np n).elim
  | z20 h _ => exact rfl
  | z21 h _ => exact (h.np n).elim

theorem atr {s : Zone} (hx : Mark B a b d c p q r t x s) (n : x = r) : s = .D := by
  cases hx with
  | remote h => exact (m.g.bright m.j (n ▸ h)).elim
  | z0 => exact (m.host.nar n).elim
  | z1 => exact (m.host.nbr n).elim
  | z2 => exact (m.host.ndr n).elim
  | z3 => exact (m.host.ncr n).elim
  | z4 => exact (m.host.npr n).elim
  | z5 => exact rfl
  | z6 h _ => exact (h.nr n).elim
  | z7 h _ => exact (h.nr n).elim
  | z8 h _ => exact (h.nr n).elim
  | z9 h _ => exact (h.nr n).elim
  | z10 h _ => exact (h.nr n).elim
  | z11 h _ => exact (h.nr n).elim
  | z12 h _ => exact (h.nr n).elim
  | z13 h _ => exact rfl
  | z14 h _ => exact (h.nr n).elim
  | z15 h _ => exact rfl
  | z16 h _ => exact (h.nr n).elim
  | z17 h _ => exact (h.nr n).elim
  | z18 h _ => exact (h.nr n).elim
  | z19 h _ => exact (h.nr n).elim
  | z20 h _ => exact (h.nr n).elim
  | z21 h _ => exact rfl

#print axioms edgeAS
#print axioms edgeMD
#print axioms noFlBm
end Board
end Wow199.Last
