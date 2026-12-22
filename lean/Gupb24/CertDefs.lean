/-!
Pure Lean-4 (`Init`-only) data structures and kernel-reducible checkers for the
three-ququart 24-vector GUPB certificates.
No `Mathlib` import is needed here so all certificate modules compile rapidly in parallel.
-/

namespace Gupb24

structure Vec4Z where
  x0 : Int
  x1 : Int
  x2 : Int
  x3 : Int
  deriving DecidableEq

structure Vec4N where
  x0 : Nat
  x1 : Nat
  x2 : Nat
  x3 : Nat
  deriving DecidableEq

structure Vec16 where
  v0 : Nat
  v1 : Nat
  v2 : Nat
  v3 : Nat
  v4 : Nat
  v5 : Nat
  v6 : Nat
  v7 : Nat
  v8 : Nat
  v9 : Nat
  v10 : Nat
  v11 : Nat
  v12 : Nat
  v13 : Nat
  v14 : Nat
  v15 : Nat
  deriving DecidableEq

def vec4ZGet (v : Vec4Z) (i : Fin 4) : Int :=
  match i.val with
  | 0 => v.x0
  | 1 => v.x1
  | 2 => v.x2
  | _ => v.x3

def vec16Get (v : Vec16) (i : Fin 16) : Nat :=
  match i.val with
  | 0 => v.v0
  | 1 => v.v1
  | 2 => v.v2
  | 3 => v.v3
  | 4 => v.v4
  | 5 => v.v5
  | 6 => v.v6
  | 7 => v.v7
  | 8 => v.v8
  | 9 => v.v9
  | 10 => v.v10
  | 11 => v.v11
  | 12 => v.v12
  | 13 => v.v13
  | 14 => v.v14
  | _ => v.v15

def dot4Z (a b : Vec4Z) : Int :=
  a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3

def det3Z (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Int) : Int :=
  a0 * (b1 * c2 - b2 * c1) - a1 * (b0 * c2 - b2 * c0) + a2 * (b0 * c1 - b1 * c0)

def cross4Z (u v w : Vec4Z) : Vec4Z :=
  ⟨det3Z u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 w.x1 w.x2 w.x3,
   -det3Z u.x0 u.x2 u.x3 v.x0 v.x2 v.x3 w.x0 w.x2 w.x3,
   det3Z u.x0 u.x1 u.x3 v.x0 v.x1 v.x3 w.x0 w.x1 w.x3,
   -det3Z u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2⟩

def isZero4Z (v : Vec4Z) : Bool :=
  (v.x0 == 0) && (v.x1 == 0) && (v.x2 == 0) && (v.x3 == 0)

def det4Z (r0 r1 r2 r3 : Vec4Z) : Int :=
  dot4Z (cross4Z r1 r2 r3) r0

/-- Modulus `Q = 65537` for fast pure-`Nat` cross-product / dot-product non-vanishing checks. -/
abbrev Q : Nat := 65537

def intToQ (z : Int) : Nat := (z % (Q : Int)).toNat

def vec4ZToQ (v : Vec4Z) : Vec4N :=
  ⟨intToQ v.x0, intToQ v.x1, intToQ v.x2, intToQ v.x3⟩

def dot4Q (a b : Vec4N) : Nat :=
  (a.x0 * b.x0 + a.x1 * b.x1 + a.x2 * b.x2 + a.x3 * b.x3) % Q

def det3Q (a0 a1 a2 b0 b1 b2 c0 c1 c2 : Nat) : Nat :=
  let p1 := a0 * (b1 * c2 + Q * Q - b2 * c1)
  let p2 := a1 * (b2 * c0 + Q * Q - b0 * c2)
  let p3 := a2 * (b0 * c1 + Q * Q - b1 * c0)
  (p1 + p2 + p3) % Q

def negQ (x : Nat) : Nat := (Q - x % Q) % Q

def cross4Q (u v w : Vec4N) : Vec4N :=
  ⟨det3Q u.x1 u.x2 u.x3 v.x1 v.x2 v.x3 w.x1 w.x2 w.x3,
   negQ (det3Q u.x0 u.x2 u.x3 v.x0 v.x2 v.x3 w.x0 w.x2 w.x3),
   det3Q u.x0 u.x1 u.x3 v.x0 v.x1 v.x3 w.x0 w.x1 w.x3,
   negQ (det3Q u.x0 u.x1 u.x2 v.x0 v.x1 v.x2 w.x0 w.x1 w.x2)⟩

/-- Modulus `P = 23` for `16×16` matrix right-inverse certificates. -/
abbrev P : Nat := 23

def intToP (z : Int) : Nat := (z % (P : Int)).toNat

def tensor2Vec16ModP (y z : Vec4Z) : Vec16 :=
  ⟨intToP (y.x0 * z.x0), intToP (y.x0 * z.x1), intToP (y.x0 * z.x2), intToP (y.x0 * z.x3),
   intToP (y.x1 * z.x0), intToP (y.x1 * z.x1), intToP (y.x1 * z.x2), intToP (y.x1 * z.x3),
   intToP (y.x2 * z.x0), intToP (y.x2 * z.x1), intToP (y.x2 * z.x2), intToP (y.x2 * z.x3),
   intToP (y.x3 * z.x0), intToP (y.x3 * z.x1), intToP (y.x3 * z.x2), intToP (y.x3 * z.x3)⟩

def dot16 (a b : Vec16) : Nat :=
  (a.v0 * b.v0 + a.v1 * b.v1 + a.v2 * b.v2 + a.v3 * b.v3 +
   a.v4 * b.v4 + a.v5 * b.v5 + a.v6 * b.v6 + a.v7 * b.v7 +
   a.v8 * b.v8 + a.v9 * b.v9 + a.v10 * b.v10 + a.v11 * b.v11 +
   a.v12 * b.v12 + a.v13 * b.v13 + a.v14 * b.v14 + a.v15 * b.v15) % P

def checkRow (r : Nat) (row : Vec16) : List Vec16 → Nat → Bool
  | [], _ => true
  | col :: rest, c =>
    (dot16 row col == if r == c then 1 else 0) && checkRow r row rest (c + 1)

def checkMat (cols : List Vec16) : List Vec16 → Nat → Bool
  | [], _ => true
  | row :: rest, r =>
    checkRow r row cols 0 && checkMat cols rest (r + 1)

def checkIndices : List Nat → Bool
  | [] => true
  | i :: rest => (i < 24) && checkIndices rest

def checkCert (rowYZ : Nat → Vec16) (p : List Nat) (cols : List Vec16) : Bool :=
  (p.length == 16) && (cols.length == 16) && checkIndices p &&
  checkMat cols (p.map rowYZ) 0

def checkCertList (rowYZ : Nat → Vec16) : List (List Nat × List Vec16) → Bool
  | [] => true
  | (p, cols) :: rest => checkCert rowYZ p cols && checkCertList rowYZ rest

def checkSubsetsMatch (subsets : Nat → List Nat) : List (List Nat × List Vec16) → Nat → Bool
  | [], _ => true
  | (p, _) :: rest, k => (subsets k == p) && checkSubsetsMatch subsets rest (k + 1)

def checkSubsetQ (vecQ : Nat → Vec4N) (n : Vec4N) : List Nat → Bool
  | [] => true
  | i :: rest => (dot4Q n (vecQ i) != 0) && checkSubsetQ vecQ n rest

def checkOne (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 i3 k : Nat) : Bool :=
  if k == 255 then
    isZero4Z (cross4Z (vecZ i1) (vecZ i2) (vecZ i3))
  else
    (k < K) && checkSubsetQ vecQ (cross4Q (vecQ i1) (vecQ i2) (vecQ i3)) (subsets k)

def checkLoop3 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 i3 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, k :: ks =>
    let ok := checkOne vecZ vecQ subsets K i1 i2 i3 k
    let (ok2, ks2) := checkLoop3 vecZ vecQ subsets K i1 i2 (i3 + 1) fuel ks
    (ok && ok2, ks2)
  | _ + 1, [] => (false, [])

def checkLoop2 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 i2 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, ks =>
    let (ok1, ks1) := checkLoop3 vecZ vecQ subsets K i1 i2 (i2 + 1) (fuel + 1) ks
    let (ok2, ks2) := checkLoop2 vecZ vecQ subsets K i1 (i2 + 1) fuel ks1
    (ok1 && ok2, ks2)

def checkLoop1 (vecZ : Nat → Vec4Z) (vecQ : Nat → Vec4N) (subsets : Nat → List Nat) (K : Nat)
    (i1 : Nat) : Nat → List Nat → Bool × List Nat
  | 0, ks => (true, ks)
  | fuel + 1, ks =>
    let (ok1, ks1) := checkLoop2 vecZ vecQ subsets K i1 (i1 + 1) (fuel + 1) ks
    let (ok2, ks2) := checkLoop1 vecZ vecQ subsets K (i1 + 1) fuel ks1
    (ok1 && ok2, ks2)

end Gupb24
