import AllConflicts
namespace Wow199.Last
open Wow199.Isle Wow199.Splice Wow199.K14 Wow199.ZeroBridge Wow199.Five
variable {V : Type} {B : V → V → Bool}
variable {a b d c p q r t x y : V}
set_option maxHeartbeats 19000000
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

inductive Kind where
  | k0 | k1 | k2 | k3 | k4 | k5 | k6 | k7 | k8 | k9 | k10 | k11 | k12 | k13
  deriving DecidableEq, Repr

def Kind.sa : Kind → Bool
  | .k0 => true
  | .k1 => false
  | .k2 => true
  | .k3 => false
  | .k4 => false
  | .k5 => true
  | .k6 => false
  | .k7 => false
  | .k8 => true
  | .k9 => false
  | .k10 => true
  | .k11 => true
  | .k12 => true
  | .k13 => false

def Kind.sb : Kind → Bool
  | .k0 => false
  | .k1 => true
  | .k2 => false
  | .k3 => true
  | .k4 => false
  | .k5 => false
  | .k6 => true
  | .k7 => true
  | .k8 => true
  | .k9 => true
  | .k10 => true
  | .k11 => true
  | .k12 => false
  | .k13 => true

def Kind.sd : Kind → Bool
  | .k0 => false
  | .k1 => true
  | .k2 => false
  | .k3 => false
  | .k4 => true
  | .k5 => false
  | .k6 => true
  | .k7 => true
  | .k8 => true
  | .k9 => true
  | .k10 => true
  | .k11 => false
  | .k12 => true
  | .k13 => true

def Kind.sc : Kind → Bool
  | .k0 => false
  | .k1 => false
  | .k2 => true
  | .k3 => true
  | .k4 => true
  | .k5 => true
  | .k6 => true
  | .k7 => true
  | .k8 => false
  | .k9 => true
  | .k10 => true
  | .k11 => true
  | .k12 => true
  | .k13 => true

def Kind.sp : Kind → Bool
  | .k0 => false
  | .k1 => false
  | .k2 => true
  | .k3 => false
  | .k4 => false
  | .k5 => true
  | .k6 => false
  | .k7 => false
  | .k8 => true
  | .k9 => false
  | .k10 => true
  | .k11 => true
  | .k12 => true
  | .k13 => true

def Kind.sq : Kind → Bool
  | .k0 => false
  | .k1 => false
  | .k2 => false
  | .k3 => false
  | .k4 => false
  | .k5 => true
  | .k6 => false
  | .k7 => false
  | .k8 => false
  | .k9 => false
  | .k10 => false
  | .k11 => false
  | .k12 => false
  | .k13 => true

def Kind.sr : Kind → Bool
  | .k0 => false
  | .k1 => false
  | .k2 => false
  | .k3 => true
  | .k4 => true
  | .k5 => false
  | .k6 => true
  | .k7 => false
  | .k8 => true
  | .k9 => true
  | .k10 => true
  | .k11 => true
  | .k12 => true
  | .k13 => true

def Kind.st : Kind → Bool
  | .k0 => false
  | .k1 => false
  | .k2 => false
  | .k3 => false
  | .k4 => false
  | .k5 => false
  | .k6 => false
  | .k7 => true
  | .k8 => false
  | .k9 => true
  | .k10 => false
  | .k11 => true
  | .k12 => true
  | .k13 => false

structure Frame8 (B : V → V → Bool) (a b d c p q r t : V) : Prop where
  g : Ground B
  nab : a ≠ b
  eab : B a b = false
  nad : a ≠ d
  ead : B a d = false
  nac : a ≠ c
  eac : B a c = true
  nap : a ≠ p
  eap : B a p = true
  naq : a ≠ q
  eaq : B a q = false
  nar : a ≠ r
  ear : B a r = false
  nat : a ≠ t
  eat : B a t = false
  nbd : b ≠ d
  ebd : B b d = false
  nbc : b ≠ c
  ebc : B b c = true
  nbp : b ≠ p
  ebp : B b p = false
  nbq : b ≠ q
  ebq : B b q = false
  nbr : b ≠ r
  ebr : B b r = true
  nbt : b ≠ t
  ebt : B b t = false
  ndc : d ≠ c
  edc : B d c = true
  ndp : d ≠ p
  edp : B d p = false
  ndq : d ≠ q
  edq : B d q = false
  ndr : d ≠ r
  edr : B d r = true
  ndt : d ≠ t
  edt : B d t = false
  ncp : c ≠ p
  ecp : B c p = true
  ncq : c ≠ q
  ecq : B c q = false
  ncr : c ≠ r
  ecr : B c r = true
  nct : c ≠ t
  ect : B c t = false
  npq : p ≠ q
  epq : B p q = true
  npr : p ≠ r
  epr : B p r = false
  npt : p ≠ t
  ept : B p t = false
  nqr : q ≠ r
  eqr : B q r = false
  nqt : q ≠ t
  eqt : B q t = false
  nrt : r ≠ t
  ert : B r t = true

structure Extra (a b d c p q r t x : V) : Prop where
  na : x ≠ a
  nb : x ≠ b
  nd : x ≠ d
  nc : x ≠ c
  np : x ≠ p
  nq : x ≠ q
  nr : x ≠ r
  nt : x ≠ t

structure Row (B : V → V → Bool) (a b d c p q r t x : V) (i : Kind) : Prop extends Extra a b d c p q r t x where
  ea : B x a = i.sa
  eb : B x b = i.sb
  ed : B x d = i.sd
  ec : B x c = i.sc
  ep : B x p = i.sp
  eq : B x q = i.sq
  er : B x r = i.sr
  et : B x t = i.st

/-- The allowed truth values of the edge between two extra vertices. -/
def legal : Kind → Kind → Bool → Bool
  | .k0, .k0, e => e
  | .k0, .k1, e => !e
  | .k0, .k2, e => true
  | .k0, .k3, e => !e
  | .k0, .k4, e => !e
  | .k0, .k5, e => !e
  | .k0, .k6, e => !e
  | .k0, .k7, e => !e
  | .k0, .k8, e => !e
  | .k0, .k9, e => !e
  | .k0, .k10, e => !e
  | .k0, .k11, e => !e
  | .k0, .k12, e => !e
  | .k0, .k13, e => false
  | .k1, .k0, e => !e
  | .k1, .k1, e => e
  | .k1, .k2, e => !e
  | .k1, .k3, e => e
  | .k1, .k4, e => e
  | .k1, .k5, e => !e
  | .k1, .k6, e => true
  | .k1, .k7, e => !e
  | .k1, .k8, e => !e
  | .k1, .k9, e => !e
  | .k1, .k10, e => !e
  | .k1, .k11, e => false
  | .k1, .k12, e => false
  | .k1, .k13, e => !e
  | .k2, .k0, e => true
  | .k2, .k1, e => !e
  | .k2, .k2, e => e
  | .k2, .k3, e => !e
  | .k2, .k4, e => !e
  | .k2, .k5, e => e
  | .k2, .k6, e => !e
  | .k2, .k7, e => !e
  | .k2, .k8, e => e
  | .k2, .k9, e => !e
  | .k2, .k10, e => e
  | .k2, .k11, e => e
  | .k2, .k12, e => e
  | .k2, .k13, e => !e
  | .k3, .k0, e => !e
  | .k3, .k1, e => e
  | .k3, .k2, e => !e
  | .k3, .k3, e => e
  | .k3, .k4, e => true
  | .k3, .k5, e => !e
  | .k3, .k6, e => true
  | .k3, .k7, e => e
  | .k3, .k8, e => e
  | .k3, .k9, e => e
  | .k3, .k10, e => e
  | .k3, .k11, e => e
  | .k3, .k12, e => !e
  | .k3, .k13, e => e
  | .k4, .k0, e => !e
  | .k4, .k1, e => e
  | .k4, .k2, e => !e
  | .k4, .k3, e => true
  | .k4, .k4, e => e
  | .k4, .k5, e => !e
  | .k4, .k6, e => true
  | .k4, .k7, e => e
  | .k4, .k8, e => e
  | .k4, .k9, e => e
  | .k4, .k10, e => e
  | .k4, .k11, e => !e
  | .k4, .k12, e => e
  | .k4, .k13, e => e
  | .k5, .k0, e => !e
  | .k5, .k1, e => !e
  | .k5, .k2, e => e
  | .k5, .k3, e => !e
  | .k5, .k4, e => !e
  | .k5, .k5, e => e
  | .k5, .k6, e => !e
  | .k5, .k7, e => !e
  | .k5, .k8, e => e
  | .k5, .k9, e => !e
  | .k5, .k10, e => e
  | .k5, .k11, e => e
  | .k5, .k12, e => e
  | .k5, .k13, e => e
  | .k6, .k0, e => !e
  | .k6, .k1, e => true
  | .k6, .k2, e => !e
  | .k6, .k3, e => true
  | .k6, .k4, e => true
  | .k6, .k5, e => !e
  | .k6, .k6, e => true
  | .k6, .k7, e => e
  | .k6, .k8, e => e
  | .k6, .k9, e => e
  | .k6, .k10, e => e
  | .k6, .k11, e => false
  | .k6, .k12, e => false
  | .k6, .k13, e => e
  | .k7, .k0, e => !e
  | .k7, .k1, e => !e
  | .k7, .k2, e => !e
  | .k7, .k3, e => e
  | .k7, .k4, e => e
  | .k7, .k5, e => !e
  | .k7, .k6, e => e
  | .k7, .k7, e => e
  | .k7, .k8, e => e
  | .k7, .k9, e => true
  | .k7, .k10, e => e
  | .k7, .k11, e => e
  | .k7, .k12, e => e
  | .k7, .k13, e => e
  | .k8, .k0, e => !e
  | .k8, .k1, e => !e
  | .k8, .k2, e => e
  | .k8, .k3, e => e
  | .k8, .k4, e => e
  | .k8, .k5, e => e
  | .k8, .k6, e => e
  | .k8, .k7, e => e
  | .k8, .k8, e => e
  | .k8, .k9, e => e
  | .k8, .k10, e => true
  | .k8, .k11, e => e
  | .k8, .k12, e => e
  | .k8, .k13, e => e
  | .k9, .k0, e => !e
  | .k9, .k1, e => !e
  | .k9, .k2, e => !e
  | .k9, .k3, e => e
  | .k9, .k4, e => e
  | .k9, .k5, e => !e
  | .k9, .k6, e => e
  | .k9, .k7, e => true
  | .k9, .k8, e => e
  | .k9, .k9, e => true
  | .k9, .k10, e => e
  | .k9, .k11, e => e
  | .k9, .k12, e => e
  | .k9, .k13, e => e
  | .k10, .k0, e => !e
  | .k10, .k1, e => !e
  | .k10, .k2, e => e
  | .k10, .k3, e => e
  | .k10, .k4, e => e
  | .k10, .k5, e => e
  | .k10, .k6, e => e
  | .k10, .k7, e => e
  | .k10, .k8, e => true
  | .k10, .k9, e => e
  | .k10, .k10, e => true
  | .k10, .k11, e => e
  | .k10, .k12, e => e
  | .k10, .k13, e => e
  | .k11, .k0, e => !e
  | .k11, .k1, e => false
  | .k11, .k2, e => e
  | .k11, .k3, e => e
  | .k11, .k4, e => !e
  | .k11, .k5, e => e
  | .k11, .k6, e => false
  | .k11, .k7, e => e
  | .k11, .k8, e => e
  | .k11, .k9, e => e
  | .k11, .k10, e => e
  | .k11, .k11, e => true
  | .k11, .k12, e => e
  | .k11, .k13, e => false
  | .k12, .k0, e => !e
  | .k12, .k1, e => false
  | .k12, .k2, e => e
  | .k12, .k3, e => !e
  | .k12, .k4, e => e
  | .k12, .k5, e => e
  | .k12, .k6, e => false
  | .k12, .k7, e => e
  | .k12, .k8, e => e
  | .k12, .k9, e => e
  | .k12, .k10, e => e
  | .k12, .k11, e => e
  | .k12, .k12, e => true
  | .k12, .k13, e => false
  | .k13, .k0, e => false
  | .k13, .k1, e => !e
  | .k13, .k2, e => !e
  | .k13, .k3, e => e
  | .k13, .k4, e => e
  | .k13, .k5, e => e
  | .k13, .k6, e => e
  | .k13, .k7, e => e
  | .k13, .k8, e => e
  | .k13, .k9, e => e
  | .k13, .k10, e => e
  | .k13, .k11, e => false
  | .k13, .k12, e => false
  | .k13, .k13, e => true
end Wow199.Last
