/-
  D4GlobalCosetGapPositivstellensatz.lean
  100% Standalone Zero-Import Lean 4.36.0 Formalization (Cycle #10 · ARR-2026-3CR3AT82KJ841821)
  Author: Lluis Eriksson
  Zero external imports, zero sorry, zero native_decide, zero warnings.
-/

namespace D4GlobalCosetGapPositivstellensatz
set_option maxRecDepth 8192
set_option maxHeartbeats 800000

-- Core integer & Nat utilities (zero Mathlib imports)
private theorem int_mul_self_nonneg (a : Int) : 0 ≤ a * a := by
  have h : a * a = ((a.natAbs * a.natAbs : Nat) : Int) := by
    cases a with
    | ofNat n => simp [Int.natAbs]
    | negSucc n => simp [Int.natAbs, Int.negSucc_eq, Int.neg_mul, Int.mul_neg]
  rw [h]; exact Int.natCast_nonneg _

def allNat (n : Nat) (p : Nat → Bool) : Bool :=
  match n with
  | 0 => true
  | m + 1 => if p m then allNat m p else false
theorem allNat_true {n : Nat} {p : Nat → Bool} (h : allNat n p = true) : ∀ k, k < n → p k = true := by
  induction n with
  | zero => intro k hk; omega
  | succ m ih =>
    intro k hk; unfold allNat at h
    cases hpm : p m
    · simp [hpm] at h
    · simp only [hpm, ite_true] at h
      by_cases hkm : k = m
      · subst hkm; exact hpm
      · exact ih h k (by omega)
def all120 (p : Nat → Bool) : Bool := allNat 12 (fun b => allNat 10 (fun m => p (b * 10 + m)))
theorem all120_true {p : Nat → Bool} (h : all120 p = true) : ∀ k, k < 120 → p k = true := by
  intro k hk
  have hb := allNat_true h (k / 10) (by omega)
  have hm := allNat_true hb (k % 10) (by omega)
  have heq : k / 10 * 10 + k % 10 = k := by omega
  rw [heq] at hm; exact hm

-- 4D integer vector arithmetic & O(4) dot product
abbrev Vec4 := Int × Int × Int × Int
def vAdd (a b : Vec4) : Vec4 := (a.1 + b.1, a.2.1 + b.2.1, a.2.2.1 + b.2.2.1, a.2.2.2 + b.2.2.2)
def vSub (a b : Vec4) : Vec4 := (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2)
def vNeg (a : Vec4) : Vec4 := (-a.1, -a.2.1, -a.2.2.1, -a.2.2.2)
def vDot (a b : Vec4) : Int := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2.1 * b.2.2.1 + a.2.2.2 * b.2.2.2
def isEvenSum (a : Vec4) : Prop := (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) % 2 = 0
def isEvenSumB (a : Vec4) : Bool := (a.1 + a.2.1 + a.2.2.1 + a.2.2.2) % 2 == 0

theorem vDot_comm (a b : Vec4) : vDot a b = vDot b a := by
  unfold vDot; rw [Int.mul_comm a.1 b.1, Int.mul_comm a.2.1 b.2.1, Int.mul_comm a.2.2.1 b.2.2.1, Int.mul_comm a.2.2.2 b.2.2.2]
theorem vDot_neg_left (a b : Vec4) : vDot (vNeg a) b = -vDot a b := by
  unfold vDot vNeg; simp only [Int.neg_mul]; omega
theorem vDot_neg_right (a b : Vec4) : vDot a (vNeg b) = -vDot a b := by
  rw [vDot_comm, vDot_neg_left, vDot_comm]
theorem int_neg_sq (x : Int) : (-x) * (-x) = x * x := by simp [Int.neg_mul, Int.mul_neg]

def posRootsList : List Vec4 := [
  (1, 1, 0, 0),
  (1, -1, 0, 0),
  (0, 0, 1, 1),
  (0, 0, 1, -1),
  (1, 0, 1, 0),
  (1, 0, -1, 0),
  (0, 1, 0, 1),
  (0, 1, 0, -1),
  (1, 0, 0, 1),
  (1, 0, 0, -1),
  (0, 1, 1, 0),
  (0, 1, -1, 0),
]
def posRoot (i : Nat) : Vec4 := (cond (Nat.ble 6 i) (cond (Nat.ble 9 i) (cond (Nat.ble 10 i) (cond (Nat.ble 11 i) (0, 1, -1, 0) (0, 1, 1, 0)) (1, 0, 0, -1)) (cond (Nat.ble 7 i) (cond (Nat.ble 8 i) (1, 0, 0, 1) (0, 1, 0, -1)) (0, 1, 0, 1))) (cond (Nat.ble 3 i) (cond (Nat.ble 4 i) (cond (Nat.ble 5 i) (1, 0, -1, 0) (1, 0, 1, 0)) (0, 0, 1, -1)) (cond (Nat.ble 1 i) (cond (Nat.ble 2 i) (0, 0, 1, 1) (1, -1, 0, 0)) (1, 1, 0, 0))))
def allRootsList : List Vec4 := posRootsList ++ posRootsList.map vNeg
def findPosRoot (v : Vec4) : Option Nat :=
  let rec go (i : Nat) (l : List Vec4) : Option Nat :=
    match l with | [] => none | r :: tl => if r == v then some i else go (i + 1) tl
  go 0 posRootsList
def vLt (a b : Vec4) : Bool :=
  if a.1 != b.1 then a.1 < b.1 else if a.2.1 != b.2.1 then a.2.1 < b.2.1 else
  if a.2.2.1 != b.2.2.1 then a.2.2.1 < b.2.2.1 else a.2.2.2 < b.2.2.2
def insVec4 (x : Vec4) : List Vec4 → List Vec4
  | [] => [x] | y :: ys => if vLt x y then x :: y :: ys else y :: insVec4 x ys
def sortVec4 : List Vec4 → List Vec4 | [] => [] | x :: xs => insVec4 x (sortVec4 xs)
def dedupLists : List (List Vec4) → List (List Vec4)
  | [] => [] | x :: xs => let r := dedupLists xs; if r.contains x then r else x :: r
def isRoot (v : Vec4) : Bool := allRootsList.contains v
def k4List : List (List Vec4) :=
  let roots := allRootsList
  let rec loop1 (l1 : List Vec4) (acc : List (List Vec4)) : List (List Vec4) :=
    match l1 with
    | [] => acc
    | u :: t1 =>
      let rec loop2 (l2 : List Vec4) (a2 : List (List Vec4)) : List (List Vec4) :=
        match l2 with
        | [] => a2
        | v :: t2 =>
          if !isRoot (vSub u v) then loop2 t2 a2 else
          let rec loop3 (l3 : List Vec4) (a3 : List (List Vec4)) : List (List Vec4) :=
            match l3 with
            | [] => a3
            | wv :: t3 =>
              if isRoot (vSub u wv) && isRoot (vSub v wv) then
                let verts := sortVec4 [(0,0,0,0), u, v, wv]
                let mn := verts.headD (0,0,0,0)
                let tet := sortVec4 (verts.map (fun x => vSub x mn))
                loop3 t3 (tet :: a3)
              else loop3 t3 a3
          loop2 t2 (loop3 t2 a2)
      loop1 t1 (loop2 t1 acc)
  dedupLists (loop1 roots [])
def petrieCyclesFrom (k4s : List (List Vec4)) : List (Vec4 × Vec4 × Vec4 × Vec4) :=
  k4s.flatMap (fun tet => match tet with
    | [v0, v1, v2, v3] => [(v0, v1, v2, v3), (v0, v1, v3, v2), (v0, v2, v1, v3)] | _ => [])
def petrieCycles : List (Vec4 × Vec4 × Vec4 × Vec4) := petrieCyclesFrom k4List

def b120List : List (Nat × Vec4) := [
  (0, (0, 0, 0, 0)),
  (0, (-1, -1, 0, 0)),
  (0, (-1, 0, -1, 0)),
  (0, (-1, 0, 1, 0)),
  (0, (0, -1, 0, -1)),
  (0, (0, -1, 0, 1)),
  (0, (-1, 0, 0, -1)),
  (0, (-1, 0, 0, 1)),
  (0, (0, -1, -1, 0)),
  (0, (0, -1, 1, 0)),
  (1, (0, 0, 0, 0)),
  (1, (-1, 1, 0, 0)),
  (1, (0, 1, 0, 1)),
  (1, (0, 1, 0, -1)),
  (1, (0, 1, 1, 0)),
  (1, (0, 1, -1, 0)),
  (1, (-1, 0, -1, 0)),
  (1, (-1, 0, 1, 0)),
  (1, (-1, 0, 0, -1)),
  (1, (-1, 0, 0, 1)),
  (2, (0, 0, 0, 0)),
  (2, (0, 0, -1, -1)),
  (2, (1, 0, -1, 0)),
  (2, (0, 1, 0, -1)),
  (2, (1, 0, 0, -1)),
  (2, (0, 1, -1, 0)),
  (2, (-1, 0, -1, 0)),
  (2, (0, -1, 0, -1)),
  (2, (-1, 0, 0, -1)),
  (2, (0, -1, -1, 0)),
  (3, (0, 0, 0, 0)),
  (3, (0, 0, -1, 1)),
  (3, (1, 0, -1, 0)),
  (3, (0, 1, 0, 1)),
  (3, (1, 0, 0, 1)),
  (3, (0, 1, -1, 0)),
  (3, (-1, 0, -1, 0)),
  (3, (0, -1, 0, 1)),
  (3, (-1, 0, 0, 1)),
  (3, (0, -1, -1, 0)),
  (4, (0, 0, 0, 0)),
  (4, (-1, 0, -1, 0)),
  (4, (0, 1, -1, 0)),
  (4, (-1, -1, 0, 0)),
  (4, (-1, 1, 0, 0)),
  (4, (0, 0, -1, -1)),
  (4, (0, 0, -1, 1)),
  (4, (-1, 0, 0, -1)),
  (4, (-1, 0, 0, 1)),
  (4, (0, -1, -1, 0)),
  (5, (0, 0, 0, 0)),
  (5, (-1, 0, 1, 0)),
  (5, (0, 0, 1, 1)),
  (5, (0, 0, 1, -1)),
  (5, (0, 1, 1, 0)),
  (5, (-1, -1, 0, 0)),
  (5, (-1, 1, 0, 0)),
  (5, (-1, 0, 0, -1)),
  (5, (-1, 0, 0, 1)),
  (5, (0, -1, 1, 0)),
  (6, (0, 0, 0, 0)),
  (6, (0, -1, 0, -1)),
  (6, (1, -1, 0, 0)),
  (6, (0, 0, 1, -1)),
  (6, (1, 0, 0, -1)),
  (6, (-1, -1, 0, 0)),
  (6, (0, 0, -1, -1)),
  (6, (-1, 0, 0, -1)),
  (6, (0, -1, -1, 0)),
  (6, (0, -1, 1, 0)),
  (7, (0, 0, 0, 0)),
  (7, (0, -1, 0, 1)),
  (7, (1, -1, 0, 0)),
  (7, (0, 0, 1, 1)),
  (7, (1, 0, 0, 1)),
  (7, (-1, -1, 0, 0)),
  (7, (0, 0, -1, 1)),
  (7, (-1, 0, 0, 1)),
  (7, (0, -1, -1, 0)),
  (7, (0, -1, 1, 0)),
  (8, (0, 0, 0, 0)),
  (8, (-1, 0, 0, -1)),
  (8, (0, 0, 1, -1)),
  (8, (0, 1, 0, -1)),
  (8, (-1, -1, 0, 0)),
  (8, (-1, 1, 0, 0)),
  (8, (0, 0, -1, -1)),
  (8, (-1, 0, -1, 0)),
  (8, (-1, 0, 1, 0)),
  (8, (0, -1, 0, -1)),
  (9, (0, 0, 0, 0)),
  (9, (-1, 0, 0, 1)),
  (9, (0, 0, 1, 1)),
  (9, (0, 1, 0, 1)),
  (9, (-1, -1, 0, 0)),
  (9, (-1, 1, 0, 0)),
  (9, (0, 0, -1, 1)),
  (9, (-1, 0, -1, 0)),
  (9, (-1, 0, 1, 0)),
  (9, (0, -1, 0, 1)),
  (10, (0, 0, 0, 0)),
  (10, (0, -1, -1, 0)),
  (10, (1, -1, 0, 0)),
  (10, (1, 0, -1, 0)),
  (10, (-1, -1, 0, 0)),
  (10, (0, 0, -1, -1)),
  (10, (0, 0, -1, 1)),
  (10, (-1, 0, -1, 0)),
  (10, (0, -1, 0, -1)),
  (10, (0, -1, 0, 1)),
  (11, (0, 0, 0, 0)),
  (11, (0, -1, 1, 0)),
  (11, (1, -1, 0, 0)),
  (11, (0, 0, 1, 1)),
  (11, (0, 0, 1, -1)),
  (11, (1, 0, 1, 0)),
  (11, (-1, -1, 0, 0)),
  (11, (-1, 0, 1, 0)),
  (11, (0, -1, 0, -1)),
  (11, (0, -1, 0, 1)),
]
private def b120Blk0 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (0, (0, -1, 1, 0)) (0, (0, -1, -1, 0))) (0, (-1, 0, 0, 1))) (cond (Nat.ble 6 m) (0, (-1, 0, 0, -1)) (0, (0, -1, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (0, (0, -1, 0, -1)) (0, (-1, 0, 1, 0))) (0, (-1, 0, -1, 0))) (cond (Nat.ble 1 m) (0, (-1, -1, 0, 0)) (0, (0, 0, 0, 0)))))
private def b120Blk1 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (1, (-1, 0, 0, 1)) (1, (-1, 0, 0, -1))) (1, (-1, 0, 1, 0))) (cond (Nat.ble 6 m) (1, (-1, 0, -1, 0)) (1, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (1, (0, 1, 1, 0)) (1, (0, 1, 0, -1))) (1, (0, 1, 0, 1))) (cond (Nat.ble 1 m) (1, (-1, 1, 0, 0)) (1, (0, 0, 0, 0)))))
private def b120Blk2 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (2, (0, -1, -1, 0)) (2, (-1, 0, 0, -1))) (2, (0, -1, 0, -1))) (cond (Nat.ble 6 m) (2, (-1, 0, -1, 0)) (2, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (2, (1, 0, 0, -1)) (2, (0, 1, 0, -1))) (2, (1, 0, -1, 0))) (cond (Nat.ble 1 m) (2, (0, 0, -1, -1)) (2, (0, 0, 0, 0)))))
private def b120Blk3 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (3, (0, -1, -1, 0)) (3, (-1, 0, 0, 1))) (3, (0, -1, 0, 1))) (cond (Nat.ble 6 m) (3, (-1, 0, -1, 0)) (3, (0, 1, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (3, (1, 0, 0, 1)) (3, (0, 1, 0, 1))) (3, (1, 0, -1, 0))) (cond (Nat.ble 1 m) (3, (0, 0, -1, 1)) (3, (0, 0, 0, 0)))))
private def b120Blk4 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (4, (0, -1, -1, 0)) (4, (-1, 0, 0, 1))) (4, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (4, (0, 0, -1, 1)) (4, (0, 0, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (4, (-1, 1, 0, 0)) (4, (-1, -1, 0, 0))) (4, (0, 1, -1, 0))) (cond (Nat.ble 1 m) (4, (-1, 0, -1, 0)) (4, (0, 0, 0, 0)))))
private def b120Blk5 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (5, (0, -1, 1, 0)) (5, (-1, 0, 0, 1))) (5, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (5, (-1, 1, 0, 0)) (5, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (5, (0, 1, 1, 0)) (5, (0, 0, 1, -1))) (5, (0, 0, 1, 1))) (cond (Nat.ble 1 m) (5, (-1, 0, 1, 0)) (5, (0, 0, 0, 0)))))
private def b120Blk6 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (6, (0, -1, 1, 0)) (6, (0, -1, -1, 0))) (6, (-1, 0, 0, -1))) (cond (Nat.ble 6 m) (6, (0, 0, -1, -1)) (6, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (6, (1, 0, 0, -1)) (6, (0, 0, 1, -1))) (6, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (6, (0, -1, 0, -1)) (6, (0, 0, 0, 0)))))
private def b120Blk7 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (7, (0, -1, 1, 0)) (7, (0, -1, -1, 0))) (7, (-1, 0, 0, 1))) (cond (Nat.ble 6 m) (7, (0, 0, -1, 1)) (7, (-1, -1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (7, (1, 0, 0, 1)) (7, (0, 0, 1, 1))) (7, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (7, (0, -1, 0, 1)) (7, (0, 0, 0, 0)))))
private def b120Blk8 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (8, (0, -1, 0, -1)) (8, (-1, 0, 1, 0))) (8, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (8, (0, 0, -1, -1)) (8, (-1, 1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (8, (-1, -1, 0, 0)) (8, (0, 1, 0, -1))) (8, (0, 0, 1, -1))) (cond (Nat.ble 1 m) (8, (-1, 0, 0, -1)) (8, (0, 0, 0, 0)))))
private def b120Blk9 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (9, (0, -1, 0, 1)) (9, (-1, 0, 1, 0))) (9, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (9, (0, 0, -1, 1)) (9, (-1, 1, 0, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (9, (-1, -1, 0, 0)) (9, (0, 1, 0, 1))) (9, (0, 0, 1, 1))) (cond (Nat.ble 1 m) (9, (-1, 0, 0, 1)) (9, (0, 0, 0, 0)))))
private def b120Blk10 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (10, (0, -1, 0, 1)) (10, (0, -1, 0, -1))) (10, (-1, 0, -1, 0))) (cond (Nat.ble 6 m) (10, (0, 0, -1, 1)) (10, (0, 0, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (10, (-1, -1, 0, 0)) (10, (1, 0, -1, 0))) (10, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (10, (0, -1, -1, 0)) (10, (0, 0, 0, 0)))))
private def b120Blk11 (m : Nat) : Nat × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) (11, (0, -1, 0, 1)) (11, (0, -1, 0, -1))) (11, (-1, 0, 1, 0))) (cond (Nat.ble 6 m) (11, (-1, -1, 0, 0)) (11, (1, 0, 1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) (11, (0, 0, 1, -1)) (11, (0, 0, 1, 1))) (11, (1, -1, 0, 0))) (cond (Nat.ble 1 m) (11, (0, -1, 1, 0)) (11, (0, 0, 0, 0)))))
def b120Elem (k : Nat) : Nat × Vec4 := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (b120Blk11 m) (b120Blk10 m)) (b120Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (b120Blk8 m) (b120Blk7 m)) (b120Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (b120Blk5 m) (b120Blk4 m)) (b120Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (b120Blk2 m) (b120Blk1 m)) (b120Blk0 m))))
private def emBlk0 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 1, 0, 0), (1, -1, 2, 0)) ((1, 1, 0, 0), (1, -1, -2, 0))) ((1, 1, 0, 0), (-1, 1, 0, 2))) (cond (Nat.ble 6 m) ((1, 1, 0, 0), (-1, 1, 0, -2)) ((1, 1, 0, 0), (1, -1, 0, 2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 1, 0, 0), (1, -1, 0, -2)) ((1, 1, 0, 0), (-1, 1, 2, 0))) ((1, 1, 0, 0), (-1, 1, -2, 0))) (cond (Nat.ble 1 m) ((1, 1, 0, 0), (-1, -1, 0, 0)) ((1, 1, 0, 0), (1, 1, 0, 0)))))
private def emBlk1 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, -1, 0, 0), (-1, -1, 0, 2)) ((1, -1, 0, 0), (-1, -1, 0, -2))) ((1, -1, 0, 0), (-1, -1, 2, 0))) (cond (Nat.ble 6 m) ((1, -1, 0, 0), (-1, -1, -2, 0)) ((1, -1, 0, 0), (1, 1, -2, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, -1, 0, 0), (1, 1, 2, 0)) ((1, -1, 0, 0), (1, 1, 0, -2))) ((1, -1, 0, 0), (1, 1, 0, 2))) (cond (Nat.ble 1 m) ((1, -1, 0, 0), (-1, 1, 0, 0)) ((1, -1, 0, 0), (1, -1, 0, 0)))))
private def emBlk2 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 0, 1, 1), (0, -2, -1, 1)) ((0, 0, 1, 1), (-2, 0, 1, -1))) ((0, 0, 1, 1), (0, -2, 1, -1))) (cond (Nat.ble 6 m) ((0, 0, 1, 1), (-2, 0, -1, 1)) ((0, 0, 1, 1), (0, 2, -1, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 0, 1, 1), (2, 0, 1, -1)) ((0, 0, 1, 1), (0, 2, 1, -1))) ((0, 0, 1, 1), (2, 0, -1, 1))) (cond (Nat.ble 1 m) ((0, 0, 1, 1), (0, 0, -1, -1)) ((0, 0, 1, 1), (0, 0, 1, 1)))))
private def emBlk3 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 0, 1, -1), (0, -2, -1, -1)) ((0, 0, 1, -1), (-2, 0, 1, 1))) ((0, 0, 1, -1), (0, -2, 1, 1))) (cond (Nat.ble 6 m) ((0, 0, 1, -1), (-2, 0, -1, -1)) ((0, 0, 1, -1), (0, 2, -1, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 0, 1, -1), (2, 0, 1, 1)) ((0, 0, 1, -1), (0, 2, 1, 1))) ((0, 0, 1, -1), (2, 0, -1, -1))) (cond (Nat.ble 1 m) ((0, 0, 1, -1), (0, 0, -1, 1)) ((0, 0, 1, -1), (0, 0, 1, -1)))))
private def emBlk4 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 1, 0), (1, -2, -1, 0)) ((1, 0, 1, 0), (-1, 0, 1, 2))) ((1, 0, 1, 0), (-1, 0, 1, -2))) (cond (Nat.ble 6 m) ((1, 0, 1, 0), (1, 0, -1, 2)) ((1, 0, 1, 0), (1, 0, -1, -2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 1, 0), (-1, 2, 1, 0)) ((1, 0, 1, 0), (-1, -2, 1, 0))) ((1, 0, 1, 0), (1, 2, -1, 0))) (cond (Nat.ble 1 m) ((1, 0, 1, 0), (-1, 0, -1, 0)) ((1, 0, 1, 0), (1, 0, 1, 0)))))
private def emBlk5 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, -1, 0), (1, -2, 1, 0)) ((1, 0, -1, 0), (-1, 0, -1, 2))) ((1, 0, -1, 0), (-1, 0, -1, -2))) (cond (Nat.ble 6 m) ((1, 0, -1, 0), (-1, 2, -1, 0)) ((1, 0, -1, 0), (-1, -2, -1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, -1, 0), (1, 2, 1, 0)) ((1, 0, -1, 0), (1, 0, 1, -2))) ((1, 0, -1, 0), (1, 0, 1, 2))) (cond (Nat.ble 1 m) ((1, 0, -1, 0), (-1, 0, 1, 0)) ((1, 0, -1, 0), (1, 0, -1, 0)))))
private def emBlk6 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 0, 1), (0, -1, 2, 1)) ((0, 1, 0, 1), (0, -1, -2, 1))) ((0, 1, 0, 1), (-2, 1, 0, -1))) (cond (Nat.ble 6 m) ((0, 1, 0, 1), (0, 1, -2, -1)) ((0, 1, 0, 1), (-2, -1, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 0, 1), (2, 1, 0, -1)) ((0, 1, 0, 1), (0, 1, 2, -1))) ((0, 1, 0, 1), (2, -1, 0, 1))) (cond (Nat.ble 1 m) ((0, 1, 0, 1), (0, -1, 0, -1)) ((0, 1, 0, 1), (0, 1, 0, 1)))))
private def emBlk7 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 0, -1), (0, -1, 2, -1)) ((0, 1, 0, -1), (0, -1, -2, -1))) ((0, 1, 0, -1), (-2, 1, 0, 1))) (cond (Nat.ble 6 m) ((0, 1, 0, -1), (0, 1, -2, 1)) ((0, 1, 0, -1), (-2, -1, 0, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 0, -1), (2, 1, 0, 1)) ((0, 1, 0, -1), (0, 1, 2, 1))) ((0, 1, 0, -1), (2, -1, 0, -1))) (cond (Nat.ble 1 m) ((0, 1, 0, -1), (0, -1, 0, 1)) ((0, 1, 0, -1), (0, 1, 0, -1)))))
private def emBlk8 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 0, 1), (1, -2, 0, -1)) ((1, 0, 0, 1), (-1, 0, 2, 1))) ((1, 0, 0, 1), (-1, 0, -2, 1))) (cond (Nat.ble 6 m) ((1, 0, 0, 1), (1, 0, -2, -1)) ((1, 0, 0, 1), (-1, 2, 0, 1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 0, 1), (-1, -2, 0, 1)) ((1, 0, 0, 1), (1, 2, 0, -1))) ((1, 0, 0, 1), (1, 0, 2, -1))) (cond (Nat.ble 1 m) ((1, 0, 0, 1), (-1, 0, 0, -1)) ((1, 0, 0, 1), (1, 0, 0, 1)))))
private def emBlk9 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((1, 0, 0, -1), (1, -2, 0, 1)) ((1, 0, 0, -1), (-1, 0, 2, -1))) ((1, 0, 0, -1), (-1, 0, -2, -1))) (cond (Nat.ble 6 m) ((1, 0, 0, -1), (1, 0, -2, 1)) ((1, 0, 0, -1), (-1, 2, 0, -1)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((1, 0, 0, -1), (-1, -2, 0, -1)) ((1, 0, 0, -1), (1, 2, 0, 1))) ((1, 0, 0, -1), (1, 0, 2, 1))) (cond (Nat.ble 1 m) ((1, 0, 0, -1), (-1, 0, 0, 1)) ((1, 0, 0, -1), (1, 0, 0, -1)))))
private def emBlk10 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, 1, 0), (0, -1, 1, 2)) ((0, 1, 1, 0), (0, -1, 1, -2))) ((0, 1, 1, 0), (-2, 1, -1, 0))) (cond (Nat.ble 6 m) ((0, 1, 1, 0), (0, 1, -1, 2)) ((0, 1, 1, 0), (0, 1, -1, -2)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, 1, 0), (-2, -1, 1, 0)) ((0, 1, 1, 0), (2, 1, -1, 0))) ((0, 1, 1, 0), (2, -1, 1, 0))) (cond (Nat.ble 1 m) ((0, 1, 1, 0), (0, -1, -1, 0)) ((0, 1, 1, 0), (0, 1, 1, 0)))))
private def emBlk11 (m : Nat) : Vec4 × Vec4 :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ((0, 1, -1, 0), (0, -1, -1, 2)) ((0, 1, -1, 0), (0, -1, -1, -2))) ((0, 1, -1, 0), (-2, 1, 1, 0))) (cond (Nat.ble 6 m) ((0, 1, -1, 0), (-2, -1, -1, 0)) ((0, 1, -1, 0), (2, 1, 1, 0)))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ((0, 1, -1, 0), (0, 1, 1, -2)) ((0, 1, -1, 0), (0, 1, 1, 2))) ((0, 1, -1, 0), (2, -1, -1, 0))) (cond (Nat.ble 1 m) ((0, 1, -1, 0), (0, -1, 1, 0)) ((0, 1, -1, 0), (0, 1, -1, 0)))))
def emElem (k : Nat) : Vec4 × Vec4 := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (emBlk11 m) (emBlk10 m)) (emBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (emBlk8 m) (emBlk7 m)) (emBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (emBlk5 m) (emBlk4 m)) (emBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (emBlk2 m) (emBlk1 m)) (emBlk0 m))))
def checkB120MatchesDerived : Bool :=
  all120 (fun k =>
    let (i, s) := b120Elem k; let ei := posRoot i
    let m := vAdd (vAdd s s) ei
    (b120List[k]? == some (i, s)) && (emElem k == (ei, m)) &&
    let d2 := vDot m m; (d2 == 2 || d2 == 6))

def applyGen2 (g : Nat) (v : Vec4) : Vec4 :=
  let (x0, x1, x2, x3) := v
  match g with
  | 0 => (x1, x0, x2, x3) | 1 => (x1, x2, x3, x0) | 2 => (-x0, x1, x2, x3)
  | _ => ((x0 + x1 + x2 + x3) / 2, (x0 + x1 - x2 - x3) / 2, (x0 - x1 + x2 - x3) / 2, (x0 - x1 - x2 + x3) / 2)
def applyGenB120 (g : Nat) (e : Nat × Vec4) : Option (Nat × Vec4) :=
  let ge := applyGen2 g (posRoot e.1); let gs := applyGen2 g e.2
  match findPosRoot ge with
  | some j => some (j, gs)
  | none =>
    match findPosRoot (vNeg ge) with
    | some j => some (j, vAdd gs ge)
    | none => none

theorem vDot_applyGen2 (g : Fin 4) (u v : Vec4) (hu : isEvenSum u) (hv : isEvenSum v) :
    vDot (applyGen2 g.val u) (applyGen2 g.val v) = vDot u v := by
  rcases u with ⟨u0, u1, u2, u3⟩; rcases v with ⟨v0, v1, v2, v3⟩; rcases g with ⟨gv, hgv⟩
  match gv, hgv with
  | 0, _ => simp only [applyGen2, vDot]; omega
  | 1, _ => simp only [applyGen2, vDot]; omega
  | 2, _ => simp only [applyGen2, vDot, Int.neg_mul, Int.mul_neg, Int.neg_neg]
  | 3, _ =>
    unfold isEvenSum at hu hv; dsimp only at hu hv; simp only [applyGen2, vDot]
    let a0 := u0 + u1 + u2 + u3; let a1 := u0 + u1 - u2 - u3; let a2 := u0 - u1 + u2 - u3; let a3 := u0 - u1 - u2 + u3
    let b0 := v0 + v1 + v2 + v3; let b1 := v0 + v1 - v2 - v3; let b2 := v0 - v1 + v2 - v3; let b3 := v0 - v1 - v2 + v3
    have ha0 : 2 * (a0 / 2) = a0 := by omega
    have ha1 : 2 * (a1 / 2) = a1 := by omega
    have ha2 : 2 * (a2 / 2) = a2 := by omega
    have ha3 : 2 * (a3 / 2) = a3 := by omega
    have hb0 : 2 * (b0 / 2) = b0 := by omega
    have hb1 : 2 * (b1 / 2) = b1 := by omega
    have hb2 : 2 * (b2 / 2) = b2 := by omega
    have hb3 : 2 * (b3 / 2) = b3 := by omega
    have hmul : ∀ x y : Int, 4 * ((x / 2) * (y / 2)) = (2 * (x / 2)) * (2 * (y / 2)) := by
      intro x y
      have h1 : (2 * (x / 2)) * (2 * (y / 2)) = 2 * ((x / 2) * (2 * (y / 2))) := Int.mul_assoc 2 (x / 2) (2 * (y / 2))
      have h2 : (x / 2) * (2 * (y / 2)) = 2 * ((x / 2) * (y / 2)) := by
        rw [← Int.mul_assoc, Int.mul_comm (x / 2) 2, Int.mul_assoc]
      rw [h1, h2, ← Int.mul_assoc 2 2]; rfl
    have h4lhs : 4 * (a0 / 2 * (b0 / 2) + a1 / 2 * (b1 / 2) + a2 / 2 * (b2 / 2) + a3 / 2 * (b3 / 2)) =
        a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 := by
      simp only [Int.mul_add, hmul, ha0, ha1, ha2, ha3, hb0, hb1, hb2, hb3]
    have h4rhs : a0 * b0 + a1 * b1 + a2 * b2 + a3 * b3 = 4 * (u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3) := by
      dsimp only [a0, a1, a2, a3, b0, b1, b2, b3]
      simp only [Int.add_mul, Int.sub_mul, Int.mul_add, Int.mul_sub]; omega
    change a0 / 2 * (b0 / 2) + a1 / 2 * (b1 / 2) + a2 / 2 * (b2 / 2) + a3 / 2 * (b3 / 2) = u0 * v0 + u1 * v1 + u2 * v2 + u3 * v3
    omega

private def gp0Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 3 2) 5) (cond (Nat.ble 6 m) 4 7)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 6 9) 8) (cond (Nat.ble 1 m) 1 0)))
private def gp0Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 19 18) 17) (cond (Nat.ble 6 m) 16 15)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 14 13) 12) (cond (Nat.ble 1 m) 10 11)))
private def gp0Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 26 27) 28) (cond (Nat.ble 6 m) 29 22)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 23 24) 25) (cond (Nat.ble 1 m) 21 20)))
private def gp0Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 36 37) 38) (cond (Nat.ble 6 m) 39 32)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 33 34) 35) (cond (Nat.ble 1 m) 31 30)))
private def gp0Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 107 109) 108) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 102 104) 103) (cond (Nat.ble 1 m) 101 100)))
private def gp0Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 117 119) 118) (cond (Nat.ble 6 m) 112 116)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 115 114) 113) (cond (Nat.ble 1 m) 111 110)))
private def gp0Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 88 87) 89) (cond (Nat.ble 6 m) 86 84)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 83 82) 85) (cond (Nat.ble 1 m) 81 80)))
private def gp0Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 98 97) 99) (cond (Nat.ble 6 m) 96 94)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 93 92) 95) (cond (Nat.ble 1 m) 91 90)))
private def gp0Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 67 69) 68) (cond (Nat.ble 6 m) 66 62)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 65 64) 63) (cond (Nat.ble 1 m) 61 60)))
private def gp0Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 77 79) 78) (cond (Nat.ble 6 m) 76 72)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 75 74) 73) (cond (Nat.ble 1 m) 71 70)))
private def gp0Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 48 47) 49) (cond (Nat.ble 6 m) 46 45)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 43 42) 44) (cond (Nat.ble 1 m) 41 40)))
private def gp0Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 58 57) 59) (cond (Nat.ble 6 m) 55 54)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 53 52) 56) (cond (Nat.ble 1 m) 51 50)))
private def genP0Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp0Blk11 m) (gp0Blk10 m)) (gp0Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp0Blk8 m) (gp0Blk7 m)) (gp0Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp0Blk5 m) (gp0Blk4 m)) (gp0Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp0Blk2 m) (gp0Blk1 m)) (gp0Blk0 m))))
private def gp1Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 85 84) 82) (cond (Nat.ble 6 m) 86 88)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 87 83) 89) (cond (Nat.ble 1 m) 81 80)))
private def gp1Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 98 97) 95) (cond (Nat.ble 6 m) 94 99)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 93 96) 92) (cond (Nat.ble 1 m) 90 91)))
private def gp1Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 104 105) 107) (cond (Nat.ble 6 m) 108 102)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 106 103) 109) (cond (Nat.ble 1 m) 101 100)))
private def gp1Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 116 114) 117) (cond (Nat.ble 6 m) 118 112)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 113 115) 119) (cond (Nat.ble 1 m) 111 110)))
private def gp1Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 65 63) 66) (cond (Nat.ble 6 m) 69 68)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 64 67) 62) (cond (Nat.ble 1 m) 61 60)))
private def gp1Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 77 79) 78) (cond (Nat.ble 6 m) 72 75)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 74 76) 73) (cond (Nat.ble 1 m) 70 71)))
private def gp1Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 44 43) 45) (cond (Nat.ble 6 m) 49 47)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 46 42) 48) (cond (Nat.ble 1 m) 41 40)))
private def gp1Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 56 55) 53) (cond (Nat.ble 6 m) 59 57)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 52 54) 58) (cond (Nat.ble 1 m) 51 50)))
private def gp1Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 26 23) 27) (cond (Nat.ble 6 m) 29 24)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 28 22) 25) (cond (Nat.ble 1 m) 21 20)))
private def gp1Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 38 35) 39) (cond (Nat.ble 6 m) 37 32)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 36 34) 33) (cond (Nat.ble 1 m) 30 31)))
private def gp1Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 3 2) 4) (cond (Nat.ble 6 m) 9 8)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 6 5) 7) (cond (Nat.ble 1 m) 1 0)))
private def gp1Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 17 16) 13) (cond (Nat.ble 6 m) 18 12)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 15 14) 19) (cond (Nat.ble 1 m) 11 10)))
private def genP1Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp1Blk11 m) (gp1Blk10 m)) (gp1Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp1Blk8 m) (gp1Blk7 m)) (gp1Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp1Blk5 m) (gp1Blk4 m)) (gp1Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp1Blk2 m) (gp1Blk1 m)) (gp1Blk0 m))))
private def gp2Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 17 16) 12) (cond (Nat.ble 6 m) 13 19)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 18 14) 15) (cond (Nat.ble 1 m) 10 11)))
private def gp2Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 5 4) 9) (cond (Nat.ble 6 m) 8 2)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 3 6) 7) (cond (Nat.ble 1 m) 0 1)))
private def gp2Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 29 24) 27) (cond (Nat.ble 6 m) 22 25)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 28 23) 26) (cond (Nat.ble 1 m) 21 20)))
private def gp2Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 39 34) 37) (cond (Nat.ble 6 m) 32 35)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 38 33) 36) (cond (Nat.ble 1 m) 31 30)))
private def gp2Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 55 52) 53) (cond (Nat.ble 6 m) 58 57)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 54 59) 56) (cond (Nat.ble 1 m) 50 51)))
private def gp2Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 43 46) 45) (cond (Nat.ble 6 m) 42 49)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 44 47) 48) (cond (Nat.ble 1 m) 40 41)))
private def gp2Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 69 68) 64) (cond (Nat.ble 6 m) 66 62)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 67 63) 65) (cond (Nat.ble 1 m) 61 60)))
private def gp2Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 79 78) 74) (cond (Nat.ble 6 m) 76 72)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 77 73) 75) (cond (Nat.ble 1 m) 71 70)))
private def gp2Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 94 92) 96) (cond (Nat.ble 6 m) 97 93)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 99 95) 98) (cond (Nat.ble 1 m) 90 91)))
private def gp2Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 84 82) 86) (cond (Nat.ble 6 m) 87 83)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 89 85) 88) (cond (Nat.ble 1 m) 80 81)))
private def gp2Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 109 108) 103) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 102 107) 104) (cond (Nat.ble 1 m) 101 100)))
private def gp2Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 119 118) 115) (cond (Nat.ble 6 m) 112 117)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 114 113) 116) (cond (Nat.ble 1 m) 111 110)))
private def genP2Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp2Blk11 m) (gp2Blk10 m)) (gp2Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp2Blk8 m) (gp2Blk7 m)) (gp2Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp2Blk5 m) (gp2Blk4 m)) (gp2Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp2Blk2 m) (gp2Blk1 m)) (gp2Blk0 m))))
private def gp3Blk0 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 9 7) 8) (cond (Nat.ble 6 m) 6 5)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 3 4) 2) (cond (Nat.ble 1 m) 1 0)))
private def gp3Blk1 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 29 28) 27) (cond (Nat.ble 6 m) 26 25)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 24 23) 22) (cond (Nat.ble 1 m) 21 20)))
private def gp3Blk2 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 19 18) 17) (cond (Nat.ble 6 m) 16 15)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 14 13) 12) (cond (Nat.ble 1 m) 11 10)))
private def gp3Blk3 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 38 39) 37) (cond (Nat.ble 6 m) 36 35)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 34 32) 33) (cond (Nat.ble 1 m) 31 30)))
private def gp3Blk4 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 48 49) 47) (cond (Nat.ble 6 m) 46 44)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 45 43) 42) (cond (Nat.ble 1 m) 41 40)))
private def gp3Blk5 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 69 68) 67) (cond (Nat.ble 6 m) 66 65)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 64 63) 62) (cond (Nat.ble 1 m) 61 60)))
private def gp3Blk6 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 59 58) 57) (cond (Nat.ble 6 m) 56 55)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 54 53) 52) (cond (Nat.ble 1 m) 51 50)))
private def gp3Blk7 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 79 77) 78) (cond (Nat.ble 6 m) 76 75)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 74 72) 73) (cond (Nat.ble 1 m) 71 70)))
private def gp3Blk8 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 88 89) 87) (cond (Nat.ble 6 m) 85 86)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 84 83) 82) (cond (Nat.ble 1 m) 81 80)))
private def gp3Blk9 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 109 108) 107) (cond (Nat.ble 6 m) 106 105)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 104 103) 102) (cond (Nat.ble 1 m) 101 100)))
private def gp3Blk10 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 99 98) 97) (cond (Nat.ble 6 m) 96 95)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 94 93) 92) (cond (Nat.ble 1 m) 91 90)))
private def gp3Blk11 (m : Nat) : Nat := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) 119 117) 118) (cond (Nat.ble 6 m) 116 115)) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) 114 112) 113) (cond (Nat.ble 1 m) 111 110)))
private def genP3Nat (k : Nat) : Nat := let q := k / 10; let m := k % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (gp3Blk11 m) (gp3Blk10 m)) (gp3Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (gp3Blk8 m) (gp3Blk7 m)) (gp3Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (gp3Blk5 m) (gp3Blk4 m)) (gp3Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (gp3Blk2 m) (gp3Blk1 m)) (gp3Blk0 m))))
def genPNat (g k : Nat) : Nat := match g with | 0 => genP0Nat k | 1 => genP1Nat k | 2 => genP2Nat k | _ => genP3Nat k
private theorem genPNat_lt_chk : allNat 4 (fun g => all120 (fun k => Nat.ble (genPNat g k) 119)) = true := rfl
theorem genPNat_lt (g : Fin 4) (k : Fin 120) : genPNat g.val k.val < 120 := by
  have h := Nat.le_of_ble_eq_true (all120_true (allNat_true genPNat_lt_chk g.val g.isLt) k.val k.isLt); omega
def genP (g : Fin 4) (k : Fin 120) : Fin 120 := ⟨genPNat g.val k.val, genPNat_lt g k⟩

-- 4-polynomial O(4)-invariant orbit classifier (exact 27-orbit separation, zero collisions!)
def sigKey (ea ma eb mb : Vec4) : Int :=
  let s0 := vDot ma ma + vDot mb mb
  let s1 := vDot ma mb
  let eab := vDot ea eb; let maeb := vDot ma eb; let mbea := vDot mb ea
  s0 * 1000000 + (s1 + 20) * 10000 + (eab * eab) * 100 + (maeb * maeb + mbea * mbea)
def oidOfNatKey (k : Nat) : Nat := (cond (Nat.ble 12150102 k) (cond (Nat.ble 12210110 k) (cond (Nat.ble 12230118 k) (cond (Nat.ble 12250102 k) (cond (Nat.ble 12260400 k) 12 24) (cond (Nat.ble 12240008 k) 18 19)) (cond (Nat.ble 12220400 k) (cond (Nat.ble 12230102 k) 25 14) 21)) (cond (Nat.ble 12170118 k) (cond (Nat.ble 12190110 k) (cond (Nat.ble 12200008 k) 16 22) (cond (Nat.ble 12180400 k) 13 20)) (cond (Nat.ble 12160008 k) (cond (Nat.ble 12170102 k) 23 17) 26))) (cond (Nat.ble 8180004 k) (cond (Nat.ble 8210102 k) (cond (Nat.ble 8230110 k) (cond (Nat.ble 12140400 k) 15 8) (cond (Nat.ble 8220004 k) 4 10)) (cond (Nat.ble 8190102 k) (cond (Nat.ble 8200404 k) 2 11) 5)) (cond (Nat.ble 4210102 k) (cond (Nat.ble 4220408 k) (cond (Nat.ble 8170110 k) 9 0) 6) (cond (Nat.ble 4190102 k) (cond (Nat.ble 4200000 k) 3 7) 1))))
def symOidNat (r c : Nat) : Nat := let p := emElem r; let q := emElem c; oidOfNatKey (sigKey p.1 p.2 q.1 q.2).toNat

private theorem cond_lt {b : Bool} {x y n : Nat} (hx : x < n) (hy : y < n) : cond b x y < n := by cases b <;> assumption
private theorem int_mul_eq (a b : Int) : Int.mul a b = a * b := rfl
private theorem int_add_eq (a b : Int) : Int.add a b = a + b := rfl
private theorem int_mul_one_left (a : Int) : Int.mul 1 a = a := Int.one_mul a
private theorem cond_scale2 {b : Bool} {s x y : Int} : cond b (s * x) (s * y) = s * cond b x y := by cases b <;> rfl
private theorem cond_add2 {b : Bool} {a1 a2 b1 b2 : Int} : cond b (a1 + b1) (a2 + b2) = cond b a1 a2 + cond b b1 b2 := by cases b <;> rfl
private theorem cond_zero {b : Bool} : cond b (0 : Int) 0 = 0 := by cases b <;> rfl
private theorem oidOfNatKey_lt (k : Nat) : oidOfNatKey k < 27 := by
  unfold oidOfNatKey; repeat' apply cond_lt
  all_goals decide
theorem symOidNat_lt (r c : Fin 120) : symOidNat r.val c.val < 27 := oidOfNatKey_lt _

theorem sigKey_symm (ea ma eb mb : Vec4) : sigKey ea ma eb mb = sigKey eb mb ea ma := by
  unfold sigKey; dsimp only
  have h1 : vDot ma ma + vDot mb mb = vDot mb mb + vDot ma ma := Int.add_comm _ _
  have h2 : vDot ma mb = vDot mb ma := vDot_comm ma mb
  have h3 : vDot ea eb = vDot eb ea := vDot_comm ea eb
  have h4 : vDot ma eb * vDot ma eb + vDot mb ea * vDot mb ea = vDot mb ea * vDot mb ea + vDot ma eb * vDot ma eb := Int.add_comm _ _
  rw [h1, h2, h3, h4]
theorem symOid_symm (r c : Fin 120) : symOidNat r.val c.val = symOidNat c.val r.val := by
  unfold symOidNat; dsimp only; rw [sigKey_symm]

private theorem emElem_even_chk : all120 (fun k => isEvenSumB (emElem k).1 && isEvenSumB (emElem k).2) = true := rfl
theorem emElem_even (k : Fin 120) : isEvenSum (emElem k.val).1 ∧ isEvenSum (emElem k.val).2 := by
  have h := all120_true emElem_even_chk k.val k.isLt; simp only [Bool.and_eq_true, isEvenSumB, beq_iff_eq] at h; exact h
private theorem genP_matches_action_chk :
    allNat 4 (fun g => all120 (fun k => applyGenB120 g (b120Elem k) == some (b120Elem (genPNat g k)))) = true := rfl
theorem genP_matches_action (g : Fin 4) (k : Fin 120) :
    applyGenB120 g.val (b120Elem k.val) = some (b120Elem (genP g k).val) :=
  beq_iff_eq.mp (all120_true (allNat_true genP_matches_action_chk g.val g.isLt) k.val k.isLt)
private theorem genP_em_action_chk :
    allNat 4 (fun g => all120 (fun k =>
      let (e, m) := emElem k; let (e', m') := emElem (genPNat g k)
      let ge := applyGen2 g e; let gm := applyGen2 g m
      (m' == gm) && ((e' == ge) || (e' == vNeg ge)))) = true := rfl
theorem genP_em_action (g : Fin 4) (k : Fin 120) :
    (emElem (genP g k).val).2 = applyGen2 g.val (emElem k.val).2 ∧
    ((emElem (genP g k).val).1 = applyGen2 g.val (emElem k.val).1 ∨
     (emElem (genP g k).val).1 = vNeg (applyGen2 g.val (emElem k.val).1)) := by
  have h := all120_true (allNat_true genP_em_action_chk g.val g.isLt) k.val k.isLt
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h; exact h

theorem symOid_wf4_inv (g : Fin 4) (r c : Fin 120) : symOidNat (genP g r).val (genP g c).val = symOidNat r.val c.val := by
  unfold symOidNat; dsimp only; congr 2
  have ⟨hmr, her⟩ := genP_em_action g r; have ⟨hmc, hec⟩ := genP_em_action g c
  have ⟨herEv, hmrEv⟩ := emElem_even r; have ⟨hecEv, hmcEv⟩ := emElem_even c
  unfold sigKey; dsimp only; rw [hmr, hmc]
  have dmm1 : vDot (applyGen2 g.val (emElem r.val).2) (applyGen2 g.val (emElem r.val).2) = vDot (emElem r.val).2 (emElem r.val).2 := vDot_applyGen2 g _ _ hmrEv hmrEv
  have dmm2 : vDot (applyGen2 g.val (emElem c.val).2) (applyGen2 g.val (emElem c.val).2) = vDot (emElem c.val).2 (emElem c.val).2 := vDot_applyGen2 g _ _ hmcEv hmcEv
  have dmm12 : vDot (applyGen2 g.val (emElem r.val).2) (applyGen2 g.val (emElem c.val).2) = vDot (emElem r.val).2 (emElem c.val).2 := vDot_applyGen2 g _ _ hmrEv hmcEv
  have deab_sq : vDot (emElem (genP g r).val).1 (emElem (genP g c).val).1 * vDot (emElem (genP g r).val).1 (emElem (genP g c).val).1 =
      vDot (emElem r.val).1 (emElem c.val).1 * vDot (emElem r.val).1 (emElem c.val).1 := by
    rcases her with hr | hr <;> rcases hec with hc | hc <;> rw [hr, hc] <;>
      simp only [vDot_neg_left, vDot_neg_right, Int.neg_neg, int_neg_sq, vDot_applyGen2 g _ _ herEv hecEv]
  have dmaeb_sq : vDot (applyGen2 g.val (emElem r.val).2) (emElem (genP g c).val).1 * vDot (applyGen2 g.val (emElem r.val).2) (emElem (genP g c).val).1 =
      vDot (emElem r.val).2 (emElem c.val).1 * vDot (emElem r.val).2 (emElem c.val).1 := by
    rcases hec with hc | hc <;> rw [hc] <;> simp only [vDot_neg_right, int_neg_sq, vDot_applyGen2 g _ _ hmrEv hecEv]
  have dmbea_sq : vDot (applyGen2 g.val (emElem c.val).2) (emElem (genP g r).val).1 * vDot (applyGen2 g.val (emElem c.val).2) (emElem (genP g r).val).1 =
      vDot (emElem c.val).2 (emElem r.val).1 * vDot (emElem c.val).2 (emElem r.val).1 := by
    rcases her with hr | hr <;> rw [hr] <;> simp only [vDot_neg_right, int_neg_sq, vDot_applyGen2 g _ _ hmcEv herEv]
  rw [dmm1, dmm2, dmm12, deab_sq, dmaeb_sq, dmbea_sq]

def orbRepNat (o : Nat) : Nat × Nat := (cond (Nat.ble 13 o) (cond (Nat.ble 20 o) (cond (Nat.ble 23 o) (cond (Nat.ble 25 o) (cond (Nat.ble 26 o) (2, 59) (2, 57)) (cond (Nat.ble 24 o) (2, 56) (2, 52))) (cond (Nat.ble 21 o) (cond (Nat.ble 22 o) (2, 47) (2, 44)) (2, 43))) (cond (Nat.ble 16 o) (cond (Nat.ble 18 o) (cond (Nat.ble 19 o) (2, 42) (2, 15)) (cond (Nat.ble 17 o) (2, 14) (2, 12))) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) (2, 9) (2, 6)) (2, 3)))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) (2, 2) (0, 47)) (cond (Nat.ble 10 o) (0, 44) (0, 43))) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) (0, 42) (0, 41)) (0, 40))) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) (0, 16) (0, 12)) (0, 10)) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) (0, 2) (0, 1)) (0, 0)))))
private theorem orbRepNat_lt_chk : allNat 27 (fun o => Nat.ble (orbRepNat o).1 119 && Nat.ble (orbRepNat o).2 119) = true := rfl
theorem orbRepNat_lt (o : Nat) (ho : o < 27) : (orbRepNat o).1 < 120 ∧ (orbRepNat o).2 < 120 := by
  have h := allNat_true orbRepNat_lt_chk o ho; simp only [Bool.and_eq_true] at h
  have h1 := Nat.le_of_ble_eq_true h.1; have h2 := Nat.le_of_ble_eq_true h.2; omega
def orbRep (o : Fin 27) : Fin 120 × Fin 120 :=
  (⟨(orbRepNat o.val).1, (orbRepNat_lt o.val o.isLt).1⟩, ⟨(orbRepNat o.val).2, (orbRepNat_lt o.val o.isLt).2⟩)

-- 2-stage explicit W(F_4) generator-word transitivity (120 Stage-1 + 240 Stage-2 = 360 checks)
def applyWordNat : List Nat → Nat → Nat | [], k => k | g :: tl, k => applyWordNat tl (genPNat g k)
def applyWord : List (Fin 4) → Fin 120 → Fin 120 | [], k => k | g :: tl, k => applyWord tl (genP g k)
private theorem applyWord_val (wd : List (Fin 4)) (k : Fin 120) :
    (applyWord wd k).val = applyWordNat (wd.map Fin.val) k.val := by
  induction wd generalizing k with
  | nil => rfl
  | cons g tl ih => simp only [applyWord, applyWordNat, List.map_cons]; exact ih (genP g k)

private def w1Blk0 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩]) [⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) []) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] [])))
private def w1Blk1 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨2, by decide⟩, ⟨0, by decide⟩] [⟨2, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩])))
private def w1Blk2 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨2, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨3, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk3 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩])))
private def w1Blk4 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk5 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk6 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk7 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩] [⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk8 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩]) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩] [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk9 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩])))
private def w1Blk10 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩]) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩])))
private def w1Blk11 (m : Nat) : List (Fin 4) := (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩]) (cond (Nat.ble 6 m) [⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩] [⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩])) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) [⟨1, by decide⟩, ⟨2, by decide⟩] [⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) [⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩]) (cond (Nat.ble 1 m) [⟨1, by decide⟩, ⟨2, by decide⟩] [⟨1, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩])))
def word1 (r : Nat) : List (Fin 4) := let q := r / 10; let m := r % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w1Blk11 m) (w1Blk10 m)) (w1Blk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w1Blk8 m) (w1Blk7 m)) (w1Blk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w1Blk5 m) (w1Blk4 m)) (w1Blk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w1Blk2 m) (w1Blk1 m)) (w1Blk0 m))))
private def w2InBlk0 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([], false) ([], false))))
private def w2InBlk1 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩], false) ([], false))))
private def w2InBlk2 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨3, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩], false))))
private def w2InBlk3 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false))))
private def w2InBlk4 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([], false) ([], false))))
private def w2InBlk5 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2InBlk6 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2InBlk7 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], false))))
private def w2InBlk8 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
private def w2InBlk9 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨3, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩, ⟨0, by decide⟩], false))))
private def w2InBlk10 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false)) ([⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩], false) ([⟨0, by decide⟩], false))))
private def w2InBlk11 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], false))))
def w2In (c : Nat) : List (Fin 4) × Bool := let q := c / 10; let m := c % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w2InBlk11 m) (w2InBlk10 m)) (w2InBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w2InBlk8 m) (w2InBlk7 m)) (w2InBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w2InBlk5 m) (w2InBlk4 m)) (w2InBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w2InBlk2 m) (w2InBlk1 m)) (w2InBlk0 m))))
private def w2OutBlk0 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], true)) (cond (Nat.ble 6 m) ([], false) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], true) ([], true))))
private def w2OutBlk1 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩], true) ([], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩], true) ([⟨0, by decide⟩, ⟨2, by decide⟩], true))))
private def w2OutBlk2 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩], true) ([⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], true))))
private def w2OutBlk3 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩], true) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], true))))
private def w2OutBlk4 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([], false) ([], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk5 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 6 m) ([], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩], false)) ([], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2OutBlk6 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩], false) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true))))
private def w2OutBlk7 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true)) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true)) (cond (Nat.ble 6 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk8 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true)) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk9 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true)) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨0, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨1, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk10 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true) ([⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], true))))
private def w2OutBlk11 (m : Nat) : List (Fin 4) × Bool :=
  (cond (Nat.ble 5 m) (cond (Nat.ble 7 m) (cond (Nat.ble 8 m) (cond (Nat.ble 9 m) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false) ([⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false)) (cond (Nat.ble 6 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false))) (cond (Nat.ble 2 m) (cond (Nat.ble 3 m) (cond (Nat.ble 4 m) ([⟨2, by decide⟩, ⟨0, by decide⟩, ⟨2, by decide⟩], false) ([⟨0, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩], false)) ([⟨1, by decide⟩, ⟨1, by decide⟩, ⟨3, by decide⟩, ⟨2, by decide⟩, ⟨0, by decide⟩], false)) (cond (Nat.ble 1 m) ([⟨1, by decide⟩, ⟨2, by decide⟩, ⟨3, by decide⟩, ⟨0, by decide⟩], true) ([⟨1, by decide⟩, ⟨3, by decide⟩, ⟨1, by decide⟩, ⟨1, by decide⟩, ⟨0, by decide⟩], true))))
def w2Out (c : Nat) : List (Fin 4) × Bool := let q := c / 10; let m := c % 10; (cond (Nat.ble 6 q) (cond (Nat.ble 9 q) (cond (Nat.ble 10 q) (cond (Nat.ble 11 q) (w2OutBlk11 m) (w2OutBlk10 m)) (w2OutBlk9 m)) (cond (Nat.ble 7 q) (cond (Nat.ble 8 q) (w2OutBlk8 m) (w2OutBlk7 m)) (w2OutBlk6 m))) (cond (Nat.ble 3 q) (cond (Nat.ble 4 q) (cond (Nat.ble 5 q) (w2OutBlk5 m) (w2OutBlk4 m)) (w2OutBlk3 m)) (cond (Nat.ble 1 q) (cond (Nat.ble 2 q) (w2OutBlk2 m) (w2OutBlk1 m)) (w2OutBlk0 m))))

private theorem stage1_chk : all120 (fun r => let u := applyWordNat ((word1 r).map Fin.val) r; u == 0 || u == 2) = true := rfl
theorem stage1_to_base (r : Fin 120) : applyWord (word1 r.val) r = ⟨0, by decide⟩ ∨ applyWord (word1 r.val) r = ⟨2, by decide⟩ := by
  have h := all120_true stage1_chk r.val r.isLt; simp only [Bool.or_eq_true, beq_iff_eq] at h
  rw [← applyWord_val] at h; rcases h with h0 | h2
  · left; exact Fin.ext h0
  · right; exact Fin.ext h2
private theorem stage2_in_chk : all120 (fun c =>
    let (wd, fl) := w2In c; let ws := wd.map Fin.val
    let r' := applyWordNat ws 0; let c' := applyWordNat ws c
    let rep := orbRepNat (symOidNat 0 c)
    if fl then (c' == rep.1) && (r' == rep.2) else (r' == rep.1) && (c' == rep.2)) = true := rfl
private theorem stage2_out_chk : all120 (fun c =>
    let (wd, fl) := w2Out c; let ws := wd.map Fin.val
    let r' := applyWordNat ws 2; let c' := applyWordNat ws c
    let rep := orbRepNat (symOidNat 2 c)
    if fl then (c' == rep.1) && (r' == rep.2) else (r' == rep.1) && (c' == rep.2)) = true := rfl

-- Full 120 x 120 integer matrix algebra & O(1)-projection Vec27 commutant algebra
def sumFin120 (f : Fin 120 → Int) : Int := (List.finRange 120).foldl (fun acc k => acc + f k) 0
def matOf27 (v : Nat → Int) (r c : Fin 120) : Int := v (symOidNat r.val c.val)
def matMul120 (A B : Fin 120 → Fin 120 → Int) (r c : Fin 120) : Int := sumFin120 (fun k => A r k * B k c)
def quadForm120 (M : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) : Int :=
  sumFin120 (fun r => x r * sumFin120 (fun c => M r c * x c))

structure Vec27 where
  f0 : Int
  f1 : Int
  f2 : Int
  f3 : Int
  f4 : Int
  f5 : Int
  f6 : Int
  f7 : Int
  f8 : Int
  f9 : Int
  f10 : Int
  f11 : Int
  f12 : Int
  f13 : Int
  f14 : Int
  f15 : Int
  f16 : Int
  f17 : Int
  f18 : Int
  f19 : Int
  f20 : Int
  f21 : Int
  f22 : Int
  f23 : Int
  f24 : Int
  f25 : Int
  f26 : Int
deriving DecidableEq
def v2fn (v : Vec27) (o : Nat) : Int :=
  (cond (Nat.ble 13 o) (cond (Nat.ble 20 o) (cond (Nat.ble 23 o) (cond (Nat.ble 25 o) (cond (Nat.ble 26 o) v.f26 v.f25) (cond (Nat.ble 24 o) v.f24 v.f23)) (cond (Nat.ble 21 o) (cond (Nat.ble 22 o) v.f22 v.f21) v.f20)) (cond (Nat.ble 16 o) (cond (Nat.ble 18 o) (cond (Nat.ble 19 o) v.f19 v.f18) (cond (Nat.ble 17 o) v.f17 v.f16)) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) v.f15 v.f14) v.f13))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) v.f12 v.f11) (cond (Nat.ble 10 o) v.f10 v.f9)) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) v.f8 v.f7) v.f6)) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) v.f5 v.f4) v.f3) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) v.f2 v.f1) v.f0))))
def scale27V (s : Int) (v : Vec27) : Vec27 := ⟨Int.mul s v.f0, Int.mul s v.f1, Int.mul s v.f2, Int.mul s v.f3, Int.mul s v.f4, Int.mul s v.f5, Int.mul s v.f6, Int.mul s v.f7, Int.mul s v.f8, Int.mul s v.f9, Int.mul s v.f10, Int.mul s v.f11, Int.mul s v.f12, Int.mul s v.f13, Int.mul s v.f14, Int.mul s v.f15, Int.mul s v.f16, Int.mul s v.f17, Int.mul s v.f18, Int.mul s v.f19, Int.mul s v.f20, Int.mul s v.f21, Int.mul s v.f22, Int.mul s v.f23, Int.mul s v.f24, Int.mul s v.f25, Int.mul s v.f26⟩
def add27V (a b : Vec27) : Vec27 := ⟨Int.add a.f0 b.f0, Int.add a.f1 b.f1, Int.add a.f2 b.f2, Int.add a.f3 b.f3, Int.add a.f4 b.f4, Int.add a.f5 b.f5, Int.add a.f6 b.f6, Int.add a.f7 b.f7, Int.add a.f8 b.f8, Int.add a.f9 b.f9, Int.add a.f10 b.f10, Int.add a.f11 b.f11, Int.add a.f12 b.f12, Int.add a.f13 b.f13, Int.add a.f14 b.f14, Int.add a.f15 b.f15, Int.add a.f16 b.f16, Int.add a.f17 b.f17, Int.add a.f18 b.f18, Int.add a.f19 b.f19, Int.add a.f20 b.f20, Int.add a.f21 b.f21, Int.add a.f22 b.f22, Int.add a.f23 b.f23, Int.add a.f24 b.f24, Int.add a.f25 b.f25, Int.add a.f26 b.f26⟩
def zero27V : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def mulO0 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f0) (Int.add (Int.mul vA.f1 vB.f1) (Int.mul 8 (Int.mul vA.f2 vB.f2)))) (Int.add (Int.mul 6 (Int.mul vA.f3 vB.f3)) (Int.add (Int.mul 12 (Int.mul vA.f4 vB.f4)) (Int.mul 12 (Int.mul vA.f5 vB.f5))))) (Int.add (Int.add (Int.mul 8 (Int.mul vA.f6 vB.f6)) (Int.add (Int.mul 8 (Int.mul vA.f7 vB.f7)) (Int.mul 8 (Int.mul vA.f8 vB.f8)))) (Int.add (Int.mul 8 (Int.mul vA.f9 vB.f9)) (Int.add (Int.mul 24 (Int.mul vA.f10 vB.f10)) (Int.mul 24 (Int.mul vA.f11 vB.f11))))))
def mulO1 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f1) (Int.add (Int.mul vA.f1 vB.f0) (Int.mul 8 (Int.mul vA.f2 vB.f2)))) (Int.add (Int.mul 6 (Int.mul vA.f3 vB.f3)) (Int.add (Int.mul 12 (Int.mul vA.f4 vB.f5)) (Int.mul 12 (Int.mul vA.f5 vB.f4))))) (Int.add (Int.add (Int.mul 8 (Int.mul vA.f6 vB.f7)) (Int.add (Int.mul 8 (Int.mul vA.f7 vB.f6)) (Int.mul 8 (Int.mul vA.f8 vB.f9)))) (Int.add (Int.mul 8 (Int.mul vA.f9 vB.f8)) (Int.add (Int.mul 24 (Int.mul vA.f10 vB.f11)) (Int.mul 24 (Int.mul vA.f11 vB.f10))))))
def mulO2 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f2) (Int.mul vA.f1 vB.f2)) (Int.add (Int.mul vA.f2 vB.f12) (Int.add (Int.mul 3 (Int.mul vA.f2 vB.f13)) (Int.mul 3 (Int.mul vA.f2 vB.f14))))) (Int.add (Int.add (Int.mul vA.f2 vB.f15) (Int.mul 3 (Int.mul vA.f3 vB.f4))) (Int.add (Int.mul 3 (Int.mul vA.f3 vB.f5)) (Int.add (Int.mul 6 (Int.mul vA.f4 vB.f16)) (Int.mul 3 (Int.mul vA.f4 vB.f17)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f18)) (Int.mul 6 (Int.mul vA.f5 vB.f16))) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f17)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f18)) (Int.mul vA.f6 vB.f8)))) (Int.add (Int.add (Int.mul vA.f6 vB.f9) (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f10)) (Int.mul 3 (Int.mul vA.f6 vB.f11)))) (Int.add (Int.mul vA.f7 vB.f8) (Int.add (Int.mul vA.f7 vB.f9) (Int.mul 3 (Int.mul vA.f7 vB.f10))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f11)) (Int.mul vA.f8 vB.f19)) (Int.add (Int.mul vA.f8 vB.f20) (Int.add (Int.mul 3 (Int.mul vA.f8 vB.f21)) (Int.mul 3 (Int.mul vA.f8 vB.f22))))) (Int.add (Int.add (Int.mul vA.f9 vB.f19) (Int.mul vA.f9 vB.f20)) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f22)) (Int.mul 3 (Int.mul vA.f10 vB.f21)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f22)) (Int.mul 6 (Int.mul vA.f10 vB.f23))) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f24)) (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f25)) (Int.mul 3 (Int.mul vA.f10 vB.f26))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f22)) (Int.mul 6 (Int.mul vA.f11 vB.f23)))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f24)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f25)) (Int.mul 3 (Int.mul vA.f11 vB.f26))))))))
def mulO3 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f3) (Int.add (Int.mul vA.f1 vB.f3) (Int.mul 4 (Int.mul vA.f2 vB.f4)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f2 vB.f5)) (Int.mul vA.f3 vB.f0)) (Int.add (Int.mul vA.f3 vB.f1) (Int.mul 4 (Int.mul vA.f3 vB.f3))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f4 vB.f2)) (Int.add (Int.mul 4 (Int.mul vA.f4 vB.f4)) (Int.mul 4 (Int.mul vA.f4 vB.f5)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f5 vB.f2)) (Int.mul 4 (Int.mul vA.f5 vB.f4))) (Int.add (Int.mul 4 (Int.mul vA.f5 vB.f5)) (Int.mul 4 (Int.mul vA.f6 vB.f6)))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f6 vB.f7)) (Int.add (Int.mul 4 (Int.mul vA.f7 vB.f6)) (Int.mul 4 (Int.mul vA.f7 vB.f7)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f8 vB.f10)) (Int.mul 4 (Int.mul vA.f8 vB.f11))) (Int.add (Int.mul 4 (Int.mul vA.f9 vB.f10)) (Int.mul 4 (Int.mul vA.f9 vB.f11))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f8)) (Int.mul 4 (Int.mul vA.f10 vB.f9))) (Int.add (Int.mul 8 (Int.mul vA.f10 vB.f10)) (Int.mul 8 (Int.mul vA.f10 vB.f11)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f8)) (Int.mul 4 (Int.mul vA.f11 vB.f9))) (Int.add (Int.mul 8 (Int.mul vA.f11 vB.f10)) (Int.mul 8 (Int.mul vA.f11 vB.f11)))))))
def mulO4 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f4) (Int.mul vA.f1 vB.f5)) (Int.add (Int.mul 4 (Int.mul vA.f2 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f17)) (Int.mul 2 (Int.mul vA.f2 vB.f18))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f2)) (Int.mul 2 (Int.mul vA.f3 vB.f4))) (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f5)) (Int.add (Int.mul vA.f4 vB.f12) (Int.mul vA.f4 vB.f13))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f14)) (Int.mul 4 (Int.mul vA.f4 vB.f16))) (Int.add (Int.mul 4 (Int.mul vA.f4 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f13)) (Int.mul vA.f5 vB.f14)))) (Int.add (Int.add (Int.mul vA.f5 vB.f15) (Int.add (Int.mul 4 (Int.mul vA.f5 vB.f16)) (Int.mul 4 (Int.mul vA.f5 vB.f17)))) (Int.add (Int.mul 2 (Int.mul vA.f6 vB.f8)) (Int.add (Int.mul 4 (Int.mul vA.f6 vB.f10)) (Int.mul 2 (Int.mul vA.f6 vB.f11))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f7 vB.f9)) (Int.mul 2 (Int.mul vA.f7 vB.f10))) (Int.add (Int.mul 4 (Int.mul vA.f7 vB.f11)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f21)) (Int.mul 2 (Int.mul vA.f8 vB.f24))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f8 vB.f25)) (Int.mul 2 (Int.mul vA.f9 vB.f22))) (Int.add (Int.mul 4 (Int.mul vA.f9 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f26)) (Int.mul 2 (Int.mul vA.f10 vB.f19)))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f21)) (Int.mul 6 (Int.mul vA.f10 vB.f22))) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f24)) (Int.mul 4 (Int.mul vA.f10 vB.f25))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f20)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f21)) (Int.mul 4 (Int.mul vA.f11 vB.f22)))) (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f25)) (Int.mul 4 (Int.mul vA.f11 vB.f26))))))))
def mulO5 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f5) (Int.mul vA.f1 vB.f4)) (Int.add (Int.mul 4 (Int.mul vA.f2 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f17)) (Int.mul 2 (Int.mul vA.f2 vB.f18))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f2)) (Int.mul 2 (Int.mul vA.f3 vB.f4))) (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f5)) (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f13)) (Int.mul vA.f4 vB.f14))))) (Int.add (Int.add (Int.add (Int.mul vA.f4 vB.f15) (Int.mul 4 (Int.mul vA.f4 vB.f16))) (Int.add (Int.mul 4 (Int.mul vA.f4 vB.f17)) (Int.add (Int.mul vA.f5 vB.f12) (Int.mul vA.f5 vB.f13)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f14)) (Int.add (Int.mul 4 (Int.mul vA.f5 vB.f16)) (Int.mul 4 (Int.mul vA.f5 vB.f18)))) (Int.add (Int.mul 2 (Int.mul vA.f6 vB.f9)) (Int.add (Int.mul 2 (Int.mul vA.f6 vB.f10)) (Int.mul 4 (Int.mul vA.f6 vB.f11))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f7 vB.f8)) (Int.mul 4 (Int.mul vA.f7 vB.f10))) (Int.add (Int.mul 2 (Int.mul vA.f7 vB.f11)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f22)) (Int.mul 4 (Int.mul vA.f8 vB.f23))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f26)) (Int.mul 2 (Int.mul vA.f9 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f24)) (Int.add (Int.mul 4 (Int.mul vA.f9 vB.f25)) (Int.mul 2 (Int.mul vA.f10 vB.f20)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f21)) (Int.mul 4 (Int.mul vA.f10 vB.f22))) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f25)) (Int.mul 4 (Int.mul vA.f10 vB.f26))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f19)) (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f21)) (Int.mul 6 (Int.mul vA.f11 vB.f22)))) (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f24)) (Int.mul 4 (Int.mul vA.f11 vB.f25))))))))
def mulO6 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f6) (Int.mul vA.f1 vB.f7)) (Int.add (Int.mul vA.f2 vB.f8) (Int.add (Int.mul vA.f2 vB.f9) (Int.mul 3 (Int.mul vA.f2 vB.f10))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f2 vB.f11)) (Int.mul 3 (Int.mul vA.f3 vB.f6))) (Int.add (Int.mul 3 (Int.mul vA.f3 vB.f7)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f8)) (Int.mul 6 (Int.mul vA.f4 vB.f10)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f11)) (Int.mul 3 (Int.mul vA.f5 vB.f9))) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f10)) (Int.add (Int.mul 6 (Int.mul vA.f5 vB.f11)) (Int.mul vA.f6 vB.f0)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f3)) (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f6)) (Int.mul vA.f6 vB.f7))) (Int.add (Int.mul vA.f7 vB.f1) (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f3)) (Int.mul vA.f7 vB.f6)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f7)) (Int.mul vA.f8 vB.f2)) (Int.add (Int.mul 3 (Int.mul vA.f8 vB.f4)) (Int.add (Int.mul vA.f8 vB.f8) (Int.mul 3 (Int.mul vA.f8 vB.f10))))) (Int.add (Int.add (Int.mul vA.f9 vB.f2) (Int.mul 3 (Int.mul vA.f9 vB.f5))) (Int.add (Int.mul vA.f9 vB.f9) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f11)) (Int.mul 3 (Int.mul vA.f10 vB.f2)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f4)) (Int.mul 3 (Int.mul vA.f10 vB.f5))) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f8)) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f10)) (Int.mul 6 (Int.mul vA.f10 vB.f11))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f2)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f4)) (Int.mul 6 (Int.mul vA.f11 vB.f5)))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f9)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f10)) (Int.mul 3 (Int.mul vA.f11 vB.f11))))))))
def mulO7 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f7) (Int.mul vA.f1 vB.f6)) (Int.add (Int.mul vA.f2 vB.f8) (Int.add (Int.mul vA.f2 vB.f9) (Int.mul 3 (Int.mul vA.f2 vB.f10))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f2 vB.f11)) (Int.mul 3 (Int.mul vA.f3 vB.f6))) (Int.add (Int.mul 3 (Int.mul vA.f3 vB.f7)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f9)) (Int.mul 3 (Int.mul vA.f4 vB.f10)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f4 vB.f11)) (Int.mul 3 (Int.mul vA.f5 vB.f8))) (Int.add (Int.mul 6 (Int.mul vA.f5 vB.f10)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f11)) (Int.mul vA.f6 vB.f1)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f3)) (Int.add (Int.mul vA.f6 vB.f6) (Int.mul 3 (Int.mul vA.f6 vB.f7)))) (Int.add (Int.mul vA.f7 vB.f0) (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f3)) (Int.mul 3 (Int.mul vA.f7 vB.f6))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f7 vB.f7) (Int.mul vA.f8 vB.f2)) (Int.add (Int.mul 3 (Int.mul vA.f8 vB.f5)) (Int.add (Int.mul vA.f8 vB.f9) (Int.mul 3 (Int.mul vA.f8 vB.f11))))) (Int.add (Int.add (Int.mul vA.f9 vB.f2) (Int.mul 3 (Int.mul vA.f9 vB.f4))) (Int.add (Int.mul vA.f9 vB.f8) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f10)) (Int.mul 3 (Int.mul vA.f10 vB.f2)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f4)) (Int.mul 6 (Int.mul vA.f10 vB.f5))) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f9)) (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f10)) (Int.mul 3 (Int.mul vA.f10 vB.f11))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f2)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f4)) (Int.mul 3 (Int.mul vA.f11 vB.f5)))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f8)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f10)) (Int.mul 6 (Int.mul vA.f11 vB.f11))))))))
def mulO8 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f8) (Int.mul vA.f1 vB.f9)) (Int.add (Int.mul vA.f2 vB.f19) (Int.add (Int.mul vA.f2 vB.f20) (Int.mul 3 (Int.mul vA.f2 vB.f21))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f2 vB.f22)) (Int.mul 3 (Int.mul vA.f3 vB.f10))) (Int.add (Int.mul 3 (Int.mul vA.f3 vB.f11)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f21)) (Int.mul 3 (Int.mul vA.f4 vB.f24)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f4 vB.f25)) (Int.mul 3 (Int.mul vA.f5 vB.f22))) (Int.add (Int.mul 6 (Int.mul vA.f5 vB.f23)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f26)) (Int.mul vA.f6 vB.f2)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f4)) (Int.add (Int.mul vA.f6 vB.f8) (Int.mul 3 (Int.mul vA.f6 vB.f10)))) (Int.add (Int.mul vA.f7 vB.f2) (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f5)) (Int.mul vA.f7 vB.f9)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f11)) (Int.mul vA.f8 vB.f12)) (Int.add (Int.mul 3 (Int.mul vA.f8 vB.f18)) (Int.add (Int.mul vA.f8 vB.f19) (Int.mul 3 (Int.mul vA.f8 vB.f24))))) (Int.add (Int.add (Int.mul vA.f9 vB.f15) (Int.mul 3 (Int.mul vA.f9 vB.f17))) (Int.add (Int.mul vA.f9 vB.f20) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f26)) (Int.mul 3 (Int.mul vA.f10 vB.f14)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f16)) (Int.mul 3 (Int.mul vA.f10 vB.f18))) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f22)) (Int.mul 6 (Int.mul vA.f10 vB.f25))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f13)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f16)) (Int.mul 3 (Int.mul vA.f11 vB.f17)))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f22)) (Int.mul 6 (Int.mul vA.f11 vB.f23))))))))
def mulO9 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f9) (Int.mul vA.f1 vB.f8)) (Int.add (Int.mul vA.f2 vB.f19) (Int.add (Int.mul vA.f2 vB.f20) (Int.mul 3 (Int.mul vA.f2 vB.f21))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f2 vB.f22)) (Int.mul 3 (Int.mul vA.f3 vB.f10))) (Int.add (Int.mul 3 (Int.mul vA.f3 vB.f11)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f22)) (Int.mul 6 (Int.mul vA.f4 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f26)) (Int.mul 3 (Int.mul vA.f5 vB.f21))) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f24)) (Int.add (Int.mul 6 (Int.mul vA.f5 vB.f25)) (Int.mul vA.f6 vB.f2)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f6 vB.f5)) (Int.add (Int.mul vA.f6 vB.f9) (Int.mul 3 (Int.mul vA.f6 vB.f11)))) (Int.add (Int.mul vA.f7 vB.f2) (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f4)) (Int.mul vA.f7 vB.f8)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f7 vB.f10)) (Int.mul vA.f8 vB.f15)) (Int.add (Int.mul 3 (Int.mul vA.f8 vB.f17)) (Int.add (Int.mul vA.f8 vB.f20) (Int.mul 3 (Int.mul vA.f8 vB.f26))))) (Int.add (Int.add (Int.mul vA.f9 vB.f12) (Int.mul 3 (Int.mul vA.f9 vB.f18))) (Int.add (Int.mul vA.f9 vB.f19) (Int.add (Int.mul 3 (Int.mul vA.f9 vB.f24)) (Int.mul 3 (Int.mul vA.f10 vB.f13)))))) (Int.add (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f16)) (Int.mul 3 (Int.mul vA.f10 vB.f17))) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f22)) (Int.mul 6 (Int.mul vA.f10 vB.f23))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f14)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f16)) (Int.mul 3 (Int.mul vA.f11 vB.f18)))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f22)) (Int.mul 6 (Int.mul vA.f11 vB.f25))))))))
def mulO10 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f10) (Int.mul vA.f1 vB.f11)) (Int.add (Int.mul vA.f2 vB.f21) (Int.mul vA.f2 vB.f22))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f23)) (Int.mul vA.f2 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f25)) (Int.mul vA.f2 vB.f26)))) (Int.add (Int.add (Int.add (Int.mul vA.f3 vB.f8) (Int.mul vA.f3 vB.f9)) (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f10)) (Int.mul 2 (Int.mul vA.f3 vB.f11)))) (Int.add (Int.add (Int.mul vA.f4 vB.f19) (Int.mul 2 (Int.mul vA.f4 vB.f21))) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f23)) (Int.mul 2 (Int.mul vA.f4 vB.f24))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f25)) (Int.mul vA.f5 vB.f20)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f21)) (Int.mul 2 (Int.mul vA.f5 vB.f22)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f23)) (Int.mul 2 (Int.mul vA.f5 vB.f25))) (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f26)) (Int.add (Int.mul vA.f6 vB.f2) (Int.mul 2 (Int.mul vA.f6 vB.f4)))))) (Int.add (Int.add (Int.add (Int.mul vA.f6 vB.f5) (Int.mul vA.f6 vB.f8)) (Int.add (Int.mul vA.f6 vB.f10) (Int.mul 2 (Int.mul vA.f6 vB.f11)))) (Int.add (Int.add (Int.mul vA.f7 vB.f2) (Int.mul vA.f7 vB.f4)) (Int.add (Int.mul 2 (Int.mul vA.f7 vB.f5)) (Int.add (Int.mul vA.f7 vB.f9) (Int.mul 2 (Int.mul vA.f7 vB.f10)))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f7 vB.f11) (Int.mul vA.f8 vB.f14)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f16)) (Int.mul vA.f8 vB.f18))) (Int.add (Int.add (Int.mul vA.f8 vB.f21) (Int.mul vA.f8 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f25)) (Int.mul vA.f9 vB.f13)))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f16)) (Int.mul vA.f9 vB.f17)) (Int.add (Int.mul vA.f9 vB.f21) (Int.mul vA.f9 vB.f22))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f23)) (Int.mul vA.f10 vB.f12)) (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f13)) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f16)) (Int.mul 2 (Int.mul vA.f10 vB.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f18)) (Int.mul vA.f10 vB.f20)) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f21)) (Int.mul 2 (Int.mul vA.f10 vB.f23)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f24)) (Int.mul 2 (Int.mul vA.f10 vB.f25))) (Int.add (Int.mul vA.f10 vB.f26) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f14)) (Int.mul vA.f11 vB.f15))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f16)) (Int.mul 3 (Int.mul vA.f11 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f18)) (Int.mul vA.f11 vB.f19))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f22)) (Int.mul 2 (Int.mul vA.f11 vB.f23))) (Int.add (Int.mul vA.f11 vB.f24) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f25)) (Int.mul 2 (Int.mul vA.f11 vB.f26)))))))))
def mulO11 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f0 vB.f11) (Int.mul vA.f1 vB.f10)) (Int.add (Int.mul vA.f2 vB.f21) (Int.mul vA.f2 vB.f22))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f23)) (Int.mul vA.f2 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f25)) (Int.mul vA.f2 vB.f26)))) (Int.add (Int.add (Int.add (Int.mul vA.f3 vB.f8) (Int.mul vA.f3 vB.f9)) (Int.add (Int.mul 2 (Int.mul vA.f3 vB.f10)) (Int.mul 2 (Int.mul vA.f3 vB.f11)))) (Int.add (Int.add (Int.mul vA.f4 vB.f20) (Int.mul 3 (Int.mul vA.f4 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f23)) (Int.mul 2 (Int.mul vA.f4 vB.f25))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f26)) (Int.mul vA.f5 vB.f19)) (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f21)) (Int.mul 3 (Int.mul vA.f5 vB.f22)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f23)) (Int.mul 2 (Int.mul vA.f5 vB.f24))) (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f25)) (Int.add (Int.mul vA.f6 vB.f2) (Int.mul vA.f6 vB.f4))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f6 vB.f5)) (Int.mul vA.f6 vB.f9)) (Int.add (Int.mul 2 (Int.mul vA.f6 vB.f10)) (Int.mul vA.f6 vB.f11))) (Int.add (Int.add (Int.mul vA.f7 vB.f2) (Int.mul 2 (Int.mul vA.f7 vB.f4))) (Int.add (Int.mul vA.f7 vB.f5) (Int.add (Int.mul vA.f7 vB.f8) (Int.mul vA.f7 vB.f10))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f7 vB.f11)) (Int.mul vA.f8 vB.f13)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f16)) (Int.mul vA.f8 vB.f17))) (Int.add (Int.add (Int.mul vA.f8 vB.f21) (Int.mul vA.f8 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f23)) (Int.mul vA.f9 vB.f14)))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f16)) (Int.mul vA.f9 vB.f18)) (Int.add (Int.mul vA.f9 vB.f21) (Int.mul vA.f9 vB.f22))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f25)) (Int.mul 2 (Int.mul vA.f10 vB.f14))) (Int.add (Int.mul vA.f10 vB.f15) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f16)) (Int.mul 3 (Int.mul vA.f10 vB.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f18)) (Int.mul vA.f10 vB.f19)) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f22)) (Int.mul 2 (Int.mul vA.f10 vB.f23)))) (Int.add (Int.add (Int.mul vA.f10 vB.f24) (Int.mul 2 (Int.mul vA.f10 vB.f25))) (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f26)) (Int.add (Int.mul vA.f11 vB.f12) (Int.mul 2 (Int.mul vA.f11 vB.f13)))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f16)) (Int.mul 2 (Int.mul vA.f11 vB.f17))) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f18)) (Int.mul vA.f11 vB.f20))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f11 vB.f21)) (Int.mul 2 (Int.mul vA.f11 vB.f23))) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f25)) (Int.mul vA.f11 vB.f26))))))))
def mulO12 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f2)) (Int.mul 3 (Int.mul vA.f4 vB.f4))) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f5)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f8)) (Int.mul 2 (Int.mul vA.f9 vB.f9))))) (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f10)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f11)) (Int.mul vA.f12 vB.f12))) (Int.add (Int.mul 3 (Int.mul vA.f13 vB.f13)) (Int.add (Int.mul 3 (Int.mul vA.f14 vB.f14)) (Int.mul vA.f15 vB.f15))))) (Int.add (Int.add (Int.add (Int.mul 12 (Int.mul vA.f16 vB.f16)) (Int.mul 6 (Int.mul vA.f17 vB.f17))) (Int.add (Int.mul 6 (Int.mul vA.f18 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f19 vB.f19)) (Int.mul 2 (Int.mul vA.f20 vB.f20))))) (Int.add (Int.add (Int.mul 12 (Int.mul vA.f21 vB.f21)) (Int.add (Int.mul 12 (Int.mul vA.f22 vB.f22)) (Int.mul 12 (Int.mul vA.f23 vB.f23)))) (Int.add (Int.mul 6 (Int.mul vA.f24 vB.f24)) (Int.add (Int.mul 12 (Int.mul vA.f25 vB.f25)) (Int.mul 6 (Int.mul vA.f26 vB.f26)))))))
def mulO13 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f2)) (Int.mul vA.f4 vB.f4)) (Int.add (Int.mul 2 (Int.mul vA.f4 vB.f5)) (Int.add (Int.mul 2 (Int.mul vA.f5 vB.f4)) (Int.mul vA.f5 vB.f5)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f11)) (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f10)) (Int.mul 2 (Int.mul vA.f10 vB.f9)))) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f10)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f8)) (Int.mul 4 (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f13) (Int.mul vA.f13 vB.f12)) (Int.add (Int.mul 2 (Int.mul vA.f13 vB.f13)) (Int.add (Int.mul 2 (Int.mul vA.f14 vB.f14)) (Int.mul vA.f14 vB.f15)))) (Int.add (Int.add (Int.mul vA.f15 vB.f14) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f16)) (Int.mul 4 (Int.mul vA.f16 vB.f17)))) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f18)) (Int.add (Int.mul 4 (Int.mul vA.f17 vB.f16)) (Int.mul 2 (Int.mul vA.f17 vB.f18))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f18 vB.f16)) (Int.mul 2 (Int.mul vA.f18 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f19 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f20 vB.f21)) (Int.mul 2 (Int.mul vA.f21 vB.f20))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f21)) (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f23)) (Int.mul 2 (Int.mul vA.f21 vB.f24)))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f19)) (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f22)) (Int.mul 4 (Int.mul vA.f22 vB.f25)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f26)) (Int.mul 4 (Int.mul vA.f23 vB.f21))) (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f24)) (Int.mul 2 (Int.mul vA.f24 vB.f21))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f24 vB.f23)) (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f22)) (Int.mul 4 (Int.mul vA.f25 vB.f25)))) (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f26)) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f22)) (Int.mul 4 (Int.mul vA.f26 vB.f25))))))))
def mulO14 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f2)) (Int.mul 2 (Int.mul vA.f4 vB.f4))) (Int.add (Int.mul vA.f4 vB.f5) (Int.add (Int.mul vA.f5 vB.f4) (Int.mul 2 (Int.mul vA.f5 vB.f5))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f10)) (Int.add (Int.mul 2 (Int.mul vA.f9 vB.f11)) (Int.mul 2 (Int.mul vA.f10 vB.f8)))) (Int.add (Int.mul 4 (Int.mul vA.f10 vB.f11)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f9)) (Int.mul 4 (Int.mul vA.f11 vB.f10)))))) (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f14) (Int.mul 2 (Int.mul vA.f13 vB.f14))) (Int.add (Int.mul vA.f13 vB.f15) (Int.add (Int.mul vA.f14 vB.f12) (Int.mul 2 (Int.mul vA.f14 vB.f13))))) (Int.add (Int.add (Int.mul vA.f15 vB.f13) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f16)) (Int.mul 4 (Int.mul vA.f16 vB.f17)))) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f18)) (Int.add (Int.mul 4 (Int.mul vA.f17 vB.f16)) (Int.mul 2 (Int.mul vA.f17 vB.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f18 vB.f16)) (Int.mul 2 (Int.mul vA.f18 vB.f18))) (Int.add (Int.mul 2 (Int.mul vA.f19 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f20 vB.f22)) (Int.mul 2 (Int.mul vA.f21 vB.f19))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f22)) (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f25)) (Int.mul 2 (Int.mul vA.f21 vB.f26)))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f20)) (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f21)) (Int.mul 4 (Int.mul vA.f22 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f24)) (Int.mul 4 (Int.mul vA.f23 vB.f22))) (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f25)) (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f26)) (Int.mul 2 (Int.mul vA.f24 vB.f22))))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f24 vB.f25)) (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f21)) (Int.mul 4 (Int.mul vA.f25 vB.f23)))) (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f21)) (Int.mul 4 (Int.mul vA.f26 vB.f23))))))))
def mulO15 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f2 vB.f2)) (Int.mul 3 (Int.mul vA.f4 vB.f5))) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f4)) (Int.add (Int.mul 2 (Int.mul vA.f8 vB.f9)) (Int.mul 2 (Int.mul vA.f9 vB.f8))))) (Int.add (Int.add (Int.mul 6 (Int.mul vA.f10 vB.f11)) (Int.add (Int.mul 6 (Int.mul vA.f11 vB.f10)) (Int.mul vA.f12 vB.f15))) (Int.add (Int.mul 3 (Int.mul vA.f13 vB.f14)) (Int.add (Int.mul 3 (Int.mul vA.f14 vB.f13)) (Int.mul vA.f15 vB.f12))))) (Int.add (Int.add (Int.add (Int.mul 12 (Int.mul vA.f16 vB.f16)) (Int.mul 6 (Int.mul vA.f17 vB.f18))) (Int.add (Int.mul 6 (Int.mul vA.f18 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f19 vB.f20)) (Int.mul 2 (Int.mul vA.f20 vB.f19))))) (Int.add (Int.add (Int.mul 12 (Int.mul vA.f21 vB.f22)) (Int.add (Int.mul 12 (Int.mul vA.f22 vB.f21)) (Int.mul 12 (Int.mul vA.f23 vB.f25)))) (Int.add (Int.mul 6 (Int.mul vA.f24 vB.f26)) (Int.add (Int.mul 12 (Int.mul vA.f25 vB.f23)) (Int.mul 6 (Int.mul vA.f26 vB.f24)))))))
def mulO16 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f4) (Int.mul vA.f2 vB.f5)) (Int.add (Int.mul vA.f4 vB.f2) (Int.add (Int.mul vA.f4 vB.f4) (Int.mul vA.f4 vB.f5)))) (Int.add (Int.add (Int.mul vA.f5 vB.f2) (Int.mul vA.f5 vB.f4)) (Int.add (Int.mul vA.f5 vB.f5) (Int.add (Int.mul vA.f8 vB.f10) (Int.mul vA.f8 vB.f11))))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f10) (Int.mul vA.f9 vB.f11)) (Int.add (Int.mul vA.f10 vB.f8) (Int.add (Int.mul vA.f10 vB.f9) (Int.mul 2 (Int.mul vA.f10 vB.f10))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f11)) (Int.add (Int.mul vA.f11 vB.f8) (Int.mul vA.f11 vB.f9))) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f10)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f11)) (Int.mul vA.f12 vB.f16)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f13 vB.f16) (Int.mul vA.f13 vB.f17)) (Int.add (Int.mul vA.f13 vB.f18) (Int.add (Int.mul vA.f14 vB.f16) (Int.mul vA.f14 vB.f17)))) (Int.add (Int.add (Int.mul vA.f14 vB.f18) (Int.mul vA.f15 vB.f16)) (Int.add (Int.mul vA.f16 vB.f12) (Int.add (Int.mul vA.f16 vB.f13) (Int.mul vA.f16 vB.f14))))) (Int.add (Int.add (Int.add (Int.mul vA.f16 vB.f15) (Int.mul 4 (Int.mul vA.f16 vB.f16))) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f18)) (Int.mul vA.f17 vB.f13)))) (Int.add (Int.add (Int.mul vA.f17 vB.f14) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f16)) (Int.mul vA.f17 vB.f17))) (Int.add (Int.mul vA.f17 vB.f18) (Int.add (Int.mul vA.f18 vB.f13) (Int.mul vA.f18 vB.f14))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f16)) (Int.mul vA.f18 vB.f17)) (Int.add (Int.mul vA.f18 vB.f18) (Int.add (Int.mul vA.f19 vB.f23) (Int.mul vA.f19 vB.f25)))) (Int.add (Int.add (Int.mul vA.f20 vB.f23) (Int.mul vA.f20 vB.f25)) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f22)) (Int.mul 2 (Int.mul vA.f21 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f24)) (Int.mul 2 (Int.mul vA.f21 vB.f25))) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f26)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f21)) (Int.mul 2 (Int.mul vA.f22 vB.f22))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f24)) (Int.mul 2 (Int.mul vA.f22 vB.f25)))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f26)) (Int.add (Int.mul vA.f23 vB.f19) (Int.mul vA.f23 vB.f20)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f21)) (Int.mul 2 (Int.mul vA.f23 vB.f22))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f23)) (Int.add (Int.mul vA.f23 vB.f24) (Int.mul 2 (Int.mul vA.f23 vB.f25))))) (Int.add (Int.add (Int.mul vA.f23 vB.f26) (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f21)) (Int.mul 2 (Int.mul vA.f24 vB.f22)))) (Int.add (Int.mul vA.f24 vB.f23) (Int.add (Int.mul vA.f24 vB.f25) (Int.mul vA.f25 vB.f19))))) (Int.add (Int.add (Int.add (Int.mul vA.f25 vB.f20) (Int.mul 2 (Int.mul vA.f25 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f23)) (Int.mul vA.f25 vB.f24)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f25)) (Int.add (Int.mul vA.f25 vB.f26) (Int.mul 2 (Int.mul vA.f26 vB.f21)))) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f22)) (Int.add (Int.mul vA.f26 vB.f23) (Int.mul vA.f26 vB.f25))))))))
def mulO17 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f4) (Int.mul vA.f2 vB.f5)) (Int.add (Int.mul vA.f4 vB.f2) (Int.mul 2 (Int.mul vA.f4 vB.f5)))) (Int.add (Int.add (Int.mul vA.f5 vB.f2) (Int.mul 2 (Int.mul vA.f5 vB.f4))) (Int.add (Int.mul vA.f8 vB.f9) (Int.mul vA.f8 vB.f11)))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f8) (Int.mul vA.f9 vB.f10)) (Int.add (Int.mul vA.f10 vB.f9) (Int.mul 2 (Int.mul vA.f10 vB.f10)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f11)) (Int.mul vA.f11 vB.f8)) (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f10)) (Int.mul 2 (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f17) (Int.mul 2 (Int.mul vA.f13 vB.f16))) (Int.add (Int.mul vA.f13 vB.f18) (Int.mul 2 (Int.mul vA.f14 vB.f16)))) (Int.add (Int.add (Int.mul vA.f14 vB.f17) (Int.mul vA.f15 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f13)) (Int.mul 2 (Int.mul vA.f16 vB.f14))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f16)) (Int.mul 2 (Int.mul vA.f16 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f18)) (Int.mul vA.f17 vB.f12))) (Int.add (Int.add (Int.mul vA.f17 vB.f14) (Int.mul 2 (Int.mul vA.f17 vB.f16))) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f18)) (Int.add (Int.mul vA.f18 vB.f13) (Int.mul vA.f18 vB.f15))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f16)) (Int.mul 2 (Int.mul vA.f18 vB.f17))) (Int.add (Int.mul vA.f19 vB.f21) (Int.mul vA.f19 vB.f26))) (Int.add (Int.add (Int.mul vA.f20 vB.f22) (Int.mul vA.f20 vB.f24)) (Int.add (Int.mul vA.f21 vB.f19) (Int.mul 2 (Int.mul vA.f21 vB.f21))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f22)) (Int.mul 4 (Int.mul vA.f21 vB.f23))) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f25)) (Int.mul vA.f21 vB.f26))) (Int.add (Int.add (Int.mul vA.f22 vB.f20) (Int.mul 2 (Int.mul vA.f22 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f23)) (Int.mul vA.f22 vB.f24)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f25)) (Int.mul 4 (Int.mul vA.f23 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f22)) (Int.mul 2 (Int.mul vA.f23 vB.f24)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f25)) (Int.mul vA.f24 vB.f20)) (Int.add (Int.mul vA.f24 vB.f22) (Int.mul 2 (Int.mul vA.f24 vB.f23))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f26)) (Int.mul 2 (Int.mul vA.f25 vB.f21))) (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f22)) (Int.mul 4 (Int.mul vA.f25 vB.f23)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f26)) (Int.mul vA.f26 vB.f19)) (Int.add (Int.mul vA.f26 vB.f21) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f24)) (Int.mul 2 (Int.mul vA.f26 vB.f25)))))))))
def mulO18 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f4) (Int.mul vA.f2 vB.f5)) (Int.add (Int.mul vA.f4 vB.f2) (Int.mul 2 (Int.mul vA.f4 vB.f4)))) (Int.add (Int.add (Int.mul vA.f5 vB.f2) (Int.mul 2 (Int.mul vA.f5 vB.f5))) (Int.add (Int.mul vA.f8 vB.f8) (Int.mul vA.f8 vB.f10)))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f9) (Int.mul vA.f9 vB.f11)) (Int.add (Int.mul vA.f10 vB.f8) (Int.mul 3 (Int.mul vA.f10 vB.f10)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f11)) (Int.mul vA.f11 vB.f9)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f10)) (Int.mul 3 (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f18) (Int.mul 2 (Int.mul vA.f13 vB.f16))) (Int.add (Int.mul vA.f13 vB.f17) (Int.mul 2 (Int.mul vA.f14 vB.f16)))) (Int.add (Int.add (Int.mul vA.f14 vB.f18) (Int.mul vA.f15 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f13)) (Int.mul 2 (Int.mul vA.f16 vB.f14))))) (Int.add (Int.add (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f16)) (Int.mul 2 (Int.mul vA.f16 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f18)) (Int.mul vA.f17 vB.f13))) (Int.add (Int.add (Int.mul vA.f17 vB.f15) (Int.mul 2 (Int.mul vA.f17 vB.f16))) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f17)) (Int.add (Int.mul vA.f18 vB.f12) (Int.mul vA.f18 vB.f14))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f16)) (Int.mul 2 (Int.mul vA.f18 vB.f18))) (Int.add (Int.mul vA.f19 vB.f22) (Int.mul vA.f19 vB.f24))) (Int.add (Int.add (Int.mul vA.f20 vB.f21) (Int.mul vA.f20 vB.f26)) (Int.add (Int.mul vA.f21 vB.f20) (Int.mul 2 (Int.mul vA.f21 vB.f21))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f22)) (Int.mul 2 (Int.mul vA.f21 vB.f23))) (Int.add (Int.mul vA.f21 vB.f24) (Int.mul 4 (Int.mul vA.f21 vB.f25)))) (Int.add (Int.add (Int.mul vA.f22 vB.f19) (Int.mul 2 (Int.mul vA.f22 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f22)) (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f23)) (Int.mul 2 (Int.mul vA.f22 vB.f25))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f22 vB.f26) (Int.mul 2 (Int.mul vA.f23 vB.f21))) (Int.add (Int.mul 4 (Int.mul vA.f23 vB.f22)) (Int.mul 4 (Int.mul vA.f23 vB.f23)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f26)) (Int.mul vA.f24 vB.f19)) (Int.add (Int.mul vA.f24 vB.f21) (Int.mul 2 (Int.mul vA.f24 vB.f24))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f25)) (Int.mul 4 (Int.mul vA.f25 vB.f21))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f22)) (Int.mul 2 (Int.mul vA.f25 vB.f24)))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f25 vB.f25)) (Int.mul vA.f26 vB.f20)) (Int.add (Int.mul vA.f26 vB.f22) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f23)) (Int.mul 2 (Int.mul vA.f26 vB.f26)))))))))
def mulO19 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f8) (Int.mul vA.f2 vB.f9)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f10)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f11)) (Int.mul vA.f8 vB.f2)))) (Int.add (Int.add (Int.mul vA.f8 vB.f8) (Int.mul vA.f9 vB.f2)) (Int.add (Int.mul vA.f9 vB.f9) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f4)) (Int.mul 3 (Int.mul vA.f10 vB.f11)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f5)) (Int.mul 3 (Int.mul vA.f11 vB.f10))) (Int.add (Int.mul vA.f12 vB.f19) (Int.add (Int.mul 3 (Int.mul vA.f13 vB.f22)) (Int.mul 3 (Int.mul vA.f14 vB.f21))))) (Int.add (Int.add (Int.mul vA.f15 vB.f20) (Int.add (Int.mul 6 (Int.mul vA.f16 vB.f23)) (Int.mul 6 (Int.mul vA.f16 vB.f25)))) (Int.add (Int.mul 3 (Int.mul vA.f17 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f17 vB.f26)) (Int.mul 3 (Int.mul vA.f18 vB.f22))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f18 vB.f24)) (Int.mul vA.f19 vB.f12)) (Int.add (Int.mul vA.f19 vB.f20) (Int.add (Int.mul vA.f20 vB.f15) (Int.mul vA.f20 vB.f19)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f14)) (Int.mul 3 (Int.mul vA.f21 vB.f17))) (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f22)) (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f24)) (Int.mul 3 (Int.mul vA.f22 vB.f13)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f22 vB.f18)) (Int.mul 3 (Int.mul vA.f22 vB.f21))) (Int.add (Int.mul 3 (Int.mul vA.f22 vB.f26)) (Int.add (Int.mul 6 (Int.mul vA.f23 vB.f16)) (Int.mul 6 (Int.mul vA.f23 vB.f23))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f24 vB.f18)) (Int.add (Int.mul 3 (Int.mul vA.f24 vB.f21)) (Int.mul 6 (Int.mul vA.f25 vB.f16)))) (Int.add (Int.mul 6 (Int.mul vA.f25 vB.f25)) (Int.add (Int.mul 3 (Int.mul vA.f26 vB.f17)) (Int.mul 3 (Int.mul vA.f26 vB.f22))))))))
def mulO20 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f8) (Int.mul vA.f2 vB.f9)) (Int.add (Int.mul 3 (Int.mul vA.f4 vB.f11)) (Int.add (Int.mul 3 (Int.mul vA.f5 vB.f10)) (Int.mul vA.f8 vB.f2)))) (Int.add (Int.add (Int.mul vA.f8 vB.f9) (Int.mul vA.f9 vB.f2)) (Int.add (Int.mul vA.f9 vB.f8) (Int.add (Int.mul 3 (Int.mul vA.f10 vB.f5)) (Int.mul 3 (Int.mul vA.f10 vB.f10)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f11 vB.f4)) (Int.mul 3 (Int.mul vA.f11 vB.f11))) (Int.add (Int.mul vA.f12 vB.f20) (Int.add (Int.mul 3 (Int.mul vA.f13 vB.f21)) (Int.mul 3 (Int.mul vA.f14 vB.f22))))) (Int.add (Int.add (Int.mul vA.f15 vB.f19) (Int.add (Int.mul 6 (Int.mul vA.f16 vB.f23)) (Int.mul 6 (Int.mul vA.f16 vB.f25)))) (Int.add (Int.mul 3 (Int.mul vA.f17 vB.f22)) (Int.add (Int.mul 3 (Int.mul vA.f17 vB.f24)) (Int.mul 3 (Int.mul vA.f18 vB.f21))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f18 vB.f26)) (Int.mul vA.f19 vB.f15)) (Int.add (Int.mul vA.f19 vB.f19) (Int.add (Int.mul vA.f20 vB.f12) (Int.mul vA.f20 vB.f20)))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f13)) (Int.mul 3 (Int.mul vA.f21 vB.f18))) (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f21)) (Int.add (Int.mul 3 (Int.mul vA.f21 vB.f26)) (Int.mul 3 (Int.mul vA.f22 vB.f14)))))) (Int.add (Int.add (Int.add (Int.mul 3 (Int.mul vA.f22 vB.f17)) (Int.mul 3 (Int.mul vA.f22 vB.f22))) (Int.add (Int.mul 3 (Int.mul vA.f22 vB.f24)) (Int.add (Int.mul 6 (Int.mul vA.f23 vB.f16)) (Int.mul 6 (Int.mul vA.f23 vB.f25))))) (Int.add (Int.add (Int.mul 3 (Int.mul vA.f24 vB.f17)) (Int.add (Int.mul 3 (Int.mul vA.f24 vB.f22)) (Int.mul 6 (Int.mul vA.f25 vB.f16)))) (Int.add (Int.mul 6 (Int.mul vA.f25 vB.f23)) (Int.add (Int.mul 3 (Int.mul vA.f26 vB.f18)) (Int.mul 3 (Int.mul vA.f26 vB.f21))))))))
def mulO21 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.mul vA.f2 vB.f11)) (Int.add (Int.mul vA.f4 vB.f8) (Int.mul 2 (Int.mul vA.f4 vB.f11)))) (Int.add (Int.add (Int.mul vA.f5 vB.f9) (Int.mul 2 (Int.mul vA.f5 vB.f10))) (Int.add (Int.mul vA.f8 vB.f2) (Int.add (Int.mul vA.f8 vB.f10) (Int.mul vA.f9 vB.f2))))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f11) (Int.mul 2 (Int.mul vA.f10 vB.f4))) (Int.add (Int.mul vA.f10 vB.f5) (Int.add (Int.mul vA.f10 vB.f9) (Int.mul 2 (Int.mul vA.f10 vB.f10))))) (Int.add (Int.add (Int.mul vA.f11 vB.f4) (Int.mul 2 (Int.mul vA.f11 vB.f5))) (Int.add (Int.mul vA.f11 vB.f8) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f11)) (Int.mul vA.f12 vB.f21)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f13 vB.f23)) (Int.mul vA.f13 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f14 vB.f25)) (Int.add (Int.mul vA.f14 vB.f26) (Int.mul vA.f15 vB.f22)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f21)) (Int.mul 2 (Int.mul vA.f16 vB.f22))) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f24)) (Int.mul 2 (Int.mul vA.f16 vB.f25)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f26)) (Int.mul vA.f17 vB.f19)) (Int.add (Int.mul vA.f17 vB.f21) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f22)) (Int.mul 2 (Int.mul vA.f17 vB.f23))))) (Int.add (Int.add (Int.mul vA.f18 vB.f20) (Int.mul 2 (Int.mul vA.f18 vB.f21))) (Int.add (Int.mul vA.f18 vB.f22) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f25)) (Int.mul vA.f19 vB.f14))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f22) (Int.mul vA.f20 vB.f13)) (Int.add (Int.mul vA.f20 vB.f21) (Int.mul vA.f21 vB.f12))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f13)) (Int.mul 2 (Int.mul vA.f21 vB.f16))) (Int.add (Int.mul vA.f21 vB.f17) (Int.add (Int.mul vA.f21 vB.f22) (Int.mul 2 (Int.mul vA.f21 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul vA.f21 vB.f24) (Int.mul 2 (Int.mul vA.f21 vB.f25))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f14)) (Int.add (Int.mul vA.f22 vB.f15) (Int.mul 2 (Int.mul vA.f22 vB.f16))))) (Int.add (Int.add (Int.mul vA.f22 vB.f18) (Int.mul vA.f22 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f25)) (Int.mul vA.f22 vB.f26)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.mul 2 (Int.mul vA.f23 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f22)) (Int.mul 2 (Int.mul vA.f23 vB.f25))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f26)) (Int.mul 2 (Int.mul vA.f24 vB.f16))) (Int.add (Int.mul vA.f24 vB.f18) (Int.add (Int.mul vA.f24 vB.f19) (Int.mul 2 (Int.mul vA.f24 vB.f22)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f16)) (Int.mul 2 (Int.mul vA.f25 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f21)) (Int.mul 2 (Int.mul vA.f25 vB.f23))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f24)) (Int.mul 2 (Int.mul vA.f26 vB.f16))) (Int.add (Int.mul vA.f26 vB.f17) (Int.add (Int.mul vA.f26 vB.f20) (Int.mul 2 (Int.mul vA.f26 vB.f21)))))))))
def mulO22 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.mul vA.f2 vB.f11)) (Int.add (Int.mul vA.f4 vB.f9) (Int.mul 2 (Int.mul vA.f4 vB.f10)))) (Int.add (Int.add (Int.mul vA.f5 vB.f8) (Int.mul 2 (Int.mul vA.f5 vB.f11))) (Int.add (Int.mul vA.f8 vB.f2) (Int.add (Int.mul vA.f8 vB.f11) (Int.mul vA.f9 vB.f2))))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f10) (Int.mul vA.f10 vB.f4)) (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f5)) (Int.add (Int.mul vA.f10 vB.f8) (Int.mul 2 (Int.mul vA.f10 vB.f11))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f4)) (Int.mul vA.f11 vB.f5)) (Int.add (Int.mul vA.f11 vB.f9) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f10)) (Int.mul vA.f12 vB.f22)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f13 vB.f25)) (Int.mul vA.f13 vB.f26)) (Int.add (Int.mul 2 (Int.mul vA.f14 vB.f23)) (Int.add (Int.mul vA.f14 vB.f24) (Int.mul vA.f15 vB.f21)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f21)) (Int.mul 2 (Int.mul vA.f16 vB.f22))) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f24)) (Int.mul 2 (Int.mul vA.f16 vB.f25)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f26)) (Int.mul vA.f17 vB.f20)) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f21)) (Int.add (Int.mul vA.f17 vB.f22) (Int.mul 2 (Int.mul vA.f17 vB.f25))))) (Int.add (Int.add (Int.mul vA.f18 vB.f19) (Int.mul vA.f18 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f23)) (Int.mul vA.f19 vB.f13))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f21) (Int.mul vA.f20 vB.f14)) (Int.add (Int.mul vA.f20 vB.f22) (Int.mul 2 (Int.mul vA.f21 vB.f14)))) (Int.add (Int.add (Int.mul vA.f21 vB.f15) (Int.mul 2 (Int.mul vA.f21 vB.f16))) (Int.add (Int.mul vA.f21 vB.f18) (Int.add (Int.mul vA.f21 vB.f21) (Int.mul 2 (Int.mul vA.f21 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f25)) (Int.mul vA.f21 vB.f26)) (Int.add (Int.mul vA.f22 vB.f12) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f13)) (Int.mul 2 (Int.mul vA.f22 vB.f16))))) (Int.add (Int.add (Int.mul vA.f22 vB.f17) (Int.mul vA.f22 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f23)) (Int.add (Int.mul vA.f22 vB.f24) (Int.mul 2 (Int.mul vA.f22 vB.f25))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.mul 2 (Int.mul vA.f23 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f21)) (Int.mul 2 (Int.mul vA.f23 vB.f23))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f24)) (Int.mul 2 (Int.mul vA.f24 vB.f16))) (Int.add (Int.mul vA.f24 vB.f17) (Int.add (Int.mul vA.f24 vB.f20) (Int.mul 2 (Int.mul vA.f24 vB.f21)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f16)) (Int.mul 2 (Int.mul vA.f25 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f22)) (Int.mul 2 (Int.mul vA.f25 vB.f25))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f26)) (Int.mul 2 (Int.mul vA.f26 vB.f16))) (Int.add (Int.mul vA.f26 vB.f18) (Int.add (Int.mul vA.f26 vB.f19) (Int.mul 2 (Int.mul vA.f26 vB.f22)))))))))
def mulO23 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.add (Int.mul vA.f2 vB.f11) (Int.mul vA.f4 vB.f9))) (Int.add (Int.mul vA.f4 vB.f10) (Int.add (Int.mul vA.f4 vB.f11) (Int.mul vA.f5 vB.f8)))) (Int.add (Int.add (Int.mul vA.f5 vB.f10) (Int.add (Int.mul vA.f5 vB.f11) (Int.mul vA.f8 vB.f5))) (Int.add (Int.mul vA.f8 vB.f11) (Int.add (Int.mul vA.f9 vB.f4) (Int.mul vA.f9 vB.f10))))) (Int.add (Int.add (Int.add (Int.mul vA.f10 vB.f2) (Int.add (Int.mul vA.f10 vB.f4) (Int.mul vA.f10 vB.f5))) (Int.add (Int.mul vA.f10 vB.f9) (Int.add (Int.mul vA.f10 vB.f10) (Int.mul vA.f10 vB.f11)))) (Int.add (Int.add (Int.mul vA.f11 vB.f2) (Int.add (Int.mul vA.f11 vB.f4) (Int.mul vA.f11 vB.f5))) (Int.add (Int.mul vA.f11 vB.f8) (Int.add (Int.mul vA.f11 vB.f10) (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f23) (Int.add (Int.mul vA.f13 vB.f21) (Int.mul vA.f13 vB.f23))) (Int.add (Int.mul vA.f13 vB.f24) (Int.add (Int.mul vA.f14 vB.f22) (Int.mul vA.f14 vB.f25)))) (Int.add (Int.add (Int.mul vA.f14 vB.f26) (Int.add (Int.mul vA.f15 vB.f25) (Int.mul vA.f16 vB.f19))) (Int.add (Int.mul vA.f16 vB.f20) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f21)) (Int.mul 2 (Int.mul vA.f16 vB.f22)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f23)) (Int.add (Int.mul vA.f16 vB.f24) (Int.mul 2 (Int.mul vA.f16 vB.f25)))) (Int.add (Int.mul vA.f16 vB.f26) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f21)) (Int.mul vA.f17 vB.f22)))) (Int.add (Int.add (Int.mul vA.f17 vB.f24) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f25)) (Int.mul vA.f18 vB.f21))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f22)) (Int.mul 2 (Int.mul vA.f18 vB.f23))) (Int.add (Int.mul vA.f18 vB.f26) (Int.mul vA.f19 vB.f16))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f23) (Int.add (Int.mul vA.f20 vB.f16) (Int.mul vA.f20 vB.f25))) (Int.add (Int.mul vA.f21 vB.f13) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f16)) (Int.mul 2 (Int.mul vA.f21 vB.f17))))) (Int.add (Int.add (Int.mul vA.f21 vB.f18) (Int.add (Int.mul vA.f21 vB.f21) (Int.mul 2 (Int.mul vA.f21 vB.f22)))) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f25)) (Int.add (Int.mul vA.f21 vB.f26) (Int.mul vA.f22 vB.f14))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f16)) (Int.add (Int.mul vA.f22 vB.f17) (Int.mul 2 (Int.mul vA.f22 vB.f18)))) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f21)) (Int.add (Int.mul vA.f22 vB.f22) (Int.mul 2 (Int.mul vA.f22 vB.f23))))) (Int.add (Int.add (Int.mul vA.f22 vB.f24) (Int.add (Int.mul vA.f23 vB.f12) (Int.mul vA.f23 vB.f13))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f18)) (Int.mul vA.f23 vB.f19)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f22)) (Int.add (Int.mul vA.f23 vB.f23) (Int.mul vA.f23 vB.f24))) (Int.add (Int.mul vA.f23 vB.f25) (Int.add (Int.mul vA.f24 vB.f13) (Int.mul vA.f24 vB.f16)))) (Int.add (Int.add (Int.mul vA.f24 vB.f17) (Int.add (Int.mul vA.f24 vB.f22) (Int.mul vA.f24 vB.f23))) (Int.add (Int.mul vA.f24 vB.f26) (Int.add (Int.mul vA.f25 vB.f14) (Int.mul vA.f25 vB.f15))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f17)) (Int.mul vA.f25 vB.f20))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f21)) (Int.add (Int.mul vA.f25 vB.f23) (Int.mul vA.f25 vB.f25)))) (Int.add (Int.add (Int.mul vA.f25 vB.f26) (Int.add (Int.mul vA.f26 vB.f14) (Int.mul vA.f26 vB.f16))) (Int.add (Int.add (Int.mul vA.f26 vB.f18) (Int.mul vA.f26 vB.f21)) (Int.add (Int.mul vA.f26 vB.f24) (Int.mul vA.f26 vB.f25))))))))
def mulO24 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.mul vA.f2 vB.f11)) (Int.add (Int.mul vA.f4 vB.f8) (Int.mul 2 (Int.mul vA.f4 vB.f10)))) (Int.add (Int.add (Int.mul vA.f5 vB.f9) (Int.mul 2 (Int.mul vA.f5 vB.f11))) (Int.add (Int.mul vA.f8 vB.f4) (Int.add (Int.mul vA.f8 vB.f8) (Int.mul vA.f9 vB.f5))))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f9) (Int.mul vA.f10 vB.f2)) (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f4)) (Int.mul 2 (Int.mul vA.f10 vB.f10)))) (Int.add (Int.add (Int.mul vA.f10 vB.f11) (Int.mul vA.f11 vB.f2)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f5)) (Int.add (Int.mul vA.f11 vB.f10) (Int.mul 2 (Int.mul vA.f11 vB.f11))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f24) (Int.mul vA.f13 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f13 vB.f23)) (Int.mul vA.f14 vB.f22))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f14 vB.f25)) (Int.mul vA.f15 vB.f26)) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f21)) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f22)) (Int.mul 2 (Int.mul vA.f16 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f25)) (Int.mul vA.f17 vB.f20)) (Int.add (Int.mul vA.f17 vB.f22) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f23)) (Int.mul 2 (Int.mul vA.f17 vB.f26))))) (Int.add (Int.add (Int.mul vA.f18 vB.f19) (Int.mul vA.f18 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f25)) (Int.mul vA.f19 vB.f18))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f21) (Int.mul vA.f20 vB.f17)) (Int.add (Int.mul vA.f20 vB.f22) (Int.mul vA.f21 vB.f13))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f16)) (Int.mul vA.f21 vB.f18)) (Int.add (Int.mul vA.f21 vB.f19) (Int.add (Int.mul vA.f21 vB.f21) (Int.mul 2 (Int.mul vA.f21 vB.f22)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f25)) (Int.mul vA.f22 vB.f14)) (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f16)) (Int.mul vA.f22 vB.f17))) (Int.add (Int.add (Int.mul vA.f22 vB.f20) (Int.mul 2 (Int.mul vA.f22 vB.f21))) (Int.add (Int.mul vA.f22 vB.f22) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f23)) (Int.mul 2 (Int.mul vA.f23 vB.f13))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.mul 2 (Int.mul vA.f23 vB.f17))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f22)) (Int.mul 2 (Int.mul vA.f23 vB.f23)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f26)) (Int.mul vA.f24 vB.f12)) (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f18)) (Int.add (Int.mul vA.f24 vB.f24) (Int.mul 2 (Int.mul vA.f24 vB.f25)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f14)) (Int.mul 2 (Int.mul vA.f25 vB.f16))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f21)) (Int.mul 2 (Int.mul vA.f25 vB.f24))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f25)) (Int.mul vA.f26 vB.f15)) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f23)) (Int.mul vA.f26 vB.f26))))))))
def mulO25 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.add (Int.mul vA.f2 vB.f11) (Int.mul vA.f4 vB.f8))) (Int.add (Int.mul vA.f4 vB.f10) (Int.add (Int.mul vA.f4 vB.f11) (Int.mul vA.f5 vB.f9)))) (Int.add (Int.add (Int.mul vA.f5 vB.f10) (Int.add (Int.mul vA.f5 vB.f11) (Int.mul vA.f8 vB.f4))) (Int.add (Int.mul vA.f8 vB.f10) (Int.add (Int.mul vA.f9 vB.f5) (Int.mul vA.f9 vB.f11))))) (Int.add (Int.add (Int.add (Int.mul vA.f10 vB.f2) (Int.add (Int.mul vA.f10 vB.f4) (Int.mul vA.f10 vB.f5))) (Int.add (Int.mul vA.f10 vB.f8) (Int.add (Int.mul vA.f10 vB.f10) (Int.mul vA.f10 vB.f11)))) (Int.add (Int.add (Int.mul vA.f11 vB.f2) (Int.add (Int.mul vA.f11 vB.f4) (Int.mul vA.f11 vB.f5))) (Int.add (Int.mul vA.f11 vB.f9) (Int.add (Int.mul vA.f11 vB.f10) (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f25) (Int.add (Int.mul vA.f13 vB.f22) (Int.mul vA.f13 vB.f25))) (Int.add (Int.mul vA.f13 vB.f26) (Int.add (Int.mul vA.f14 vB.f21) (Int.mul vA.f14 vB.f23)))) (Int.add (Int.add (Int.mul vA.f14 vB.f24) (Int.add (Int.mul vA.f15 vB.f23) (Int.mul vA.f16 vB.f19))) (Int.add (Int.mul vA.f16 vB.f20) (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f21)) (Int.mul 2 (Int.mul vA.f16 vB.f22)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f23)) (Int.add (Int.mul vA.f16 vB.f24) (Int.mul 2 (Int.mul vA.f16 vB.f25)))) (Int.add (Int.mul vA.f16 vB.f26) (Int.add (Int.mul vA.f17 vB.f21) (Int.mul 2 (Int.mul vA.f17 vB.f22))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f23)) (Int.add (Int.mul vA.f17 vB.f26) (Int.mul 2 (Int.mul vA.f18 vB.f21)))) (Int.add (Int.add (Int.mul vA.f18 vB.f22) (Int.mul vA.f18 vB.f24)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f25)) (Int.mul vA.f19 vB.f16))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f25) (Int.add (Int.mul vA.f20 vB.f16) (Int.mul vA.f20 vB.f23))) (Int.add (Int.mul vA.f21 vB.f14) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f16)) (Int.mul vA.f21 vB.f17)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f18)) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f21)) (Int.mul vA.f21 vB.f22))) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f23)) (Int.add (Int.mul vA.f21 vB.f24) (Int.mul vA.f22 vB.f13))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f17)) (Int.mul vA.f22 vB.f18))) (Int.add (Int.mul vA.f22 vB.f21) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f22)) (Int.mul 2 (Int.mul vA.f22 vB.f25))))) (Int.add (Int.add (Int.mul vA.f22 vB.f26) (Int.add (Int.mul vA.f23 vB.f14) (Int.mul vA.f23 vB.f15))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f17)) (Int.mul vA.f23 vB.f20)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f21)) (Int.add (Int.mul vA.f23 vB.f23) (Int.mul vA.f23 vB.f25))) (Int.add (Int.mul vA.f23 vB.f26) (Int.add (Int.mul vA.f24 vB.f14) (Int.mul vA.f24 vB.f16)))) (Int.add (Int.add (Int.mul vA.f24 vB.f18) (Int.add (Int.mul vA.f24 vB.f21) (Int.mul vA.f24 vB.f24))) (Int.add (Int.mul vA.f24 vB.f25) (Int.add (Int.mul vA.f25 vB.f12) (Int.mul vA.f25 vB.f13))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f16)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f18)) (Int.mul vA.f25 vB.f19))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f22)) (Int.add (Int.mul vA.f25 vB.f23) (Int.mul vA.f25 vB.f24)))) (Int.add (Int.add (Int.mul vA.f25 vB.f25) (Int.add (Int.mul vA.f26 vB.f13) (Int.mul vA.f26 vB.f16))) (Int.add (Int.add (Int.mul vA.f26 vB.f17) (Int.mul vA.f26 vB.f22)) (Int.add (Int.mul vA.f26 vB.f23) (Int.mul vA.f26 vB.f26))))))))
def mulO26 (vA vB : Vec27) : Int := (Int.add (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f2 vB.f10) (Int.mul vA.f2 vB.f11)) (Int.add (Int.mul vA.f4 vB.f9) (Int.mul 2 (Int.mul vA.f4 vB.f11)))) (Int.add (Int.add (Int.mul vA.f5 vB.f8) (Int.mul 2 (Int.mul vA.f5 vB.f10))) (Int.add (Int.mul vA.f8 vB.f5) (Int.add (Int.mul vA.f8 vB.f9) (Int.mul vA.f9 vB.f4))))) (Int.add (Int.add (Int.add (Int.mul vA.f9 vB.f8) (Int.mul vA.f10 vB.f2)) (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f5)) (Int.mul vA.f10 vB.f10))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f10 vB.f11)) (Int.mul vA.f11 vB.f2)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f4)) (Int.add (Int.mul 2 (Int.mul vA.f11 vB.f10)) (Int.mul vA.f11 vB.f11)))))) (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f12 vB.f26) (Int.mul vA.f13 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f13 vB.f25)) (Int.mul vA.f14 vB.f21))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f14 vB.f23)) (Int.mul vA.f15 vB.f24)) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f21)) (Int.add (Int.mul 4 (Int.mul vA.f16 vB.f22)) (Int.mul 2 (Int.mul vA.f16 vB.f23)))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f16 vB.f25)) (Int.mul vA.f17 vB.f19)) (Int.add (Int.mul vA.f17 vB.f21) (Int.add (Int.mul 2 (Int.mul vA.f17 vB.f24)) (Int.mul 2 (Int.mul vA.f17 vB.f25))))) (Int.add (Int.add (Int.mul vA.f18 vB.f20) (Int.mul vA.f18 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f23)) (Int.add (Int.mul 2 (Int.mul vA.f18 vB.f26)) (Int.mul vA.f19 vB.f17))))))) (Int.add (Int.add (Int.add (Int.add (Int.add (Int.mul vA.f19 vB.f22) (Int.mul vA.f20 vB.f18)) (Int.add (Int.mul vA.f20 vB.f21) (Int.mul vA.f21 vB.f14))) (Int.add (Int.add (Int.mul 4 (Int.mul vA.f21 vB.f16)) (Int.mul vA.f21 vB.f17)) (Int.add (Int.mul vA.f21 vB.f20) (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f21)) (Int.mul vA.f21 vB.f22))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f21 vB.f23)) (Int.mul vA.f22 vB.f13)) (Int.add (Int.mul 4 (Int.mul vA.f22 vB.f16)) (Int.mul vA.f22 vB.f18))) (Int.add (Int.add (Int.mul vA.f22 vB.f19) (Int.mul vA.f22 vB.f21)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f22)) (Int.add (Int.mul 2 (Int.mul vA.f22 vB.f25)) (Int.mul 2 (Int.mul vA.f23 vB.f14))))))) (Int.add (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f16)) (Int.mul 2 (Int.mul vA.f23 vB.f18))) (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f21)) (Int.mul 2 (Int.mul vA.f23 vB.f24)))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f23 vB.f25)) (Int.mul vA.f24 vB.f15)) (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f24 vB.f23)) (Int.mul vA.f24 vB.f26))))) (Int.add (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f13)) (Int.mul 2 (Int.mul vA.f25 vB.f16))) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f17)) (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f22)) (Int.mul 2 (Int.mul vA.f25 vB.f23))))) (Int.add (Int.add (Int.mul 2 (Int.mul vA.f25 vB.f26)) (Int.mul vA.f26 vB.f12)) (Int.add (Int.mul 2 (Int.mul vA.f26 vB.f18)) (Int.add (Int.mul vA.f26 vB.f24) (Int.mul 2 (Int.mul vA.f26 vB.f25)))))))))
def mul27V (vA vB : Vec27) : Vec27 := ⟨mulO0 vA vB, mulO1 vA vB, mulO2 vA vB, mulO3 vA vB, mulO4 vA vB, mulO5 vA vB, mulO6 vA vB, mulO7 vA vB, mulO8 vA vB, mulO9 vA vB, mulO10 vA vB, mulO11 vA vB, mulO12 vA vB, mulO13 vA vB, mulO14 vA vB, mulO15 vA vB, mulO16 vA vB, mulO17 vA vB, mulO18 vA vB, mulO19 vA vB, mulO20 vA vB, mulO21 vA vB, mulO22 vA vB, mulO23 vA vB, mulO24 vA vB, mulO25 vA vB, mulO26 vA vB⟩

private theorem foldl_add_shift {α : Type} (l : List α) (f : α → Int) (init : Int) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons a tl ih => simp only [List.foldl_cons, Int.zero_add]; rw [ih (init + f a), ih (f a), Int.add_assoc]
theorem sumFin120_ext {f g : Fin 120 → Int} (h : ∀ k, f k = g k) : sumFin120 f = sumFin120 g := by
  unfold sumFin120; have hf : f = g := funext h; rw [hf]
theorem sumFin120_zero : sumFin120 (fun _ => 0) = 0 := by
  have h : ∀ (l : List (Fin 120)), l.foldl (fun acc _ => acc + (0 : Int)) 0 = 0 := by
    intro l; induction l with | nil => rfl | cons _ tl ih => simp only [List.foldl_cons, Int.zero_add]; exact ih
  exact h (List.finRange 120)
private theorem foldl_add_add {α : Type} (l : List α) (f g : α → Int) :
    l.foldl (fun acc x => acc + (f x + g x)) 0 =
    l.foldl (fun acc x => acc + f x) 0 + l.foldl (fun acc x => acc + g x) 0 := by
  induction l with | nil => simp | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun x => f x + g x), foldl_add_shift tl f, foldl_add_shift tl g, ih]; omega
theorem sumFin120_add (f g : Fin 120 → Int) : sumFin120 (fun k => f k + g k) = sumFin120 f + sumFin120 g :=
  foldl_add_add (List.finRange 120) f g
private theorem foldl_mul_left {α : Type} (l : List α) (c : Int) (f : α → Int) :
    l.foldl (fun acc x => acc + c * f x) 0 = c * l.foldl (fun acc x => acc + f x) 0 := by
  induction l with | nil => simp | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun x => c * f x), foldl_add_shift tl f, ih, Int.mul_add]
theorem sumFin120_mul_left (c : Int) (f : Fin 120 → Int) : sumFin120 (fun k => c * f k) = c * sumFin120 f :=
  foldl_mul_left (List.finRange 120) c f
private theorem foldl_nonneg {α : Type} (l : List α) (f : α → Int) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ l.foldl (fun acc x => acc + f x) 0 := by
  induction l with | nil => simp | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add]; rw [foldl_add_shift tl f]; have h1 := hf a; omega
theorem sumFin120_nonneg (f : Fin 120 → Int) (hf : ∀ k, 0 ≤ f k) : 0 ≤ sumFin120 f :=
  foldl_nonneg (List.finRange 120) f hf
private theorem foldl_swap {α β : Type} (la : List α) (lb : List β) (f : α → β → Int) :
    la.foldl (fun acc a => acc + lb.foldl (fun acc2 b => acc2 + f a b) 0) 0 =
    lb.foldl (fun acc b => acc + la.foldl (fun acc2 a => acc2 + f a b) 0) 0 := by
  induction la with
  | nil => simp only [List.foldl_nil]; induction lb with | nil => simp | cons b tlb ihb => simp only [List.foldl_cons, Int.zero_add]; exact ihb
  | cons a tla iha =>
    simp only [List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tla (fun x => lb.foldl (fun acc2 b => acc2 + f x b) 0), iha]
    have hstep : ∀ (x : β), tla.foldl (fun acc2 u => acc2 + f u x) (f a x) =
        f a x + tla.foldl (fun acc2 u => acc2 + f u x) 0 := fun x => foldl_add_shift tla (fun u => f u x) (f a x)
    have heq : lb.foldl (fun acc b => acc + tla.foldl (fun acc2 u => acc2 + f u b) (f a b)) 0 =
        lb.foldl (fun acc b => acc + (f a b + tla.foldl (fun acc2 u => acc2 + f u b) 0)) 0 := by
      have hfun : (fun acc b => acc + tla.foldl (fun acc2 u => acc2 + f u b) (f a b)) =
                  (fun acc b => acc + (f a b + tla.foldl (fun acc2 u => acc2 + f u b) 0)) := by
        funext acc b; rw [hstep b]
      rw [hfun]
    rw [heq, foldl_add_add]
theorem sumFin120_swap (f : Fin 120 → Fin 120 → Int) :
    sumFin120 (fun a => sumFin120 (fun b => f a b)) = sumFin120 (fun b => sumFin120 (fun a => f a b)) :=
  foldl_swap (List.finRange 120) (List.finRange 120) f

-- Kernel-checked bridge: mul27V (sparse Vec27 structure constants) = exact matMul120 at all 27 reps
private def pairKey (pq : Nat × Nat) : Nat := pq.1 * 32 + pq.2
private def insertCount (x : Nat × Nat) : List (Nat × Nat × Int) → List (Nat × Nat × Int)
  | [] => [(x.1, x.2, 1)]
  | (p, q, m) :: tl =>
    if (x.1 == p) && (x.2 == q) then (p, q, m + 1) :: tl
    else if Nat.ble (pairKey x) (pairKey (p, q)) then (x.1, x.2, 1) :: (p, q, m) :: tl
    else (p, q, m) :: insertCount x tl
private def countPairs (l : List (Nat × Nat)) : List (Nat × Nat × Int) := l.foldl (fun acc pq => insertCount pq acc) []
private def sumPairL (f : Nat → Nat → Int) (l : List (Nat × Nat)) : Int := l.foldl (fun acc pq => acc + f pq.1 pq.2) 0
private def sumMultL (f : Nat → Nat → Int) (l : List (Nat × Nat × Int)) : Int := l.foldl (fun acc t => acc + t.2.2 * f t.1 t.2.1) 0
private theorem sumPairL_cons (x : Nat × Nat) (l : List (Nat × Nat)) (f : Nat → Nat → Int) :
    sumPairL f (x :: l) = f x.1 x.2 + sumPairL f l := by
  unfold sumPairL; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_shift l (fun pq => f pq.1 pq.2) (f x.1 x.2)
private theorem sumMultL_cons (t : Nat × Nat × Int) (l : List (Nat × Nat × Int)) (f : Nat → Nat → Int) :
    sumMultL f (t :: l) = t.2.2 * f t.1 t.2.1 + sumMultL f l := by
  unfold sumMultL; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_shift l (fun u => u.2.2 * f u.1 u.2.1) (t.2.2 * f t.1 t.2.1)
private theorem sumMultL_insertCount (x : Nat × Nat) (l : List (Nat × Nat × Int)) (f : Nat → Nat → Int) :
    sumMultL f (insertCount x l) = f x.1 x.2 + sumMultL f l := by
  induction l with
  | nil => simp [insertCount, sumMultL]
  | cons t tl ih =>
    rcases t with ⟨p, q, m⟩; unfold insertCount
    cases heq : ((x.1 == p) && (x.2 == q))
    · simp only [Bool.false_eq_true, ite_false]
      cases hle : Nat.ble (pairKey x) (pairKey (p, q))
      · simp only [Bool.false_eq_true, ite_false, sumMultL_cons, ih]; omega
      · simp only [ite_true, sumMultL_cons, Int.one_mul]
    · simp only [ite_true, sumMultL_cons]
      simp only [Bool.and_eq_true, beq_iff_eq] at heq
      rw [heq.1, heq.2, Int.add_mul, Int.one_mul]; omega
private theorem sumMultL_countPairs (l : List (Nat × Nat)) (f : Nat → Nat → Int) :
    sumMultL f (countPairs l) = sumPairL f l := by
  have hgen : ∀ (xs : List (Nat × Nat)) (acc : List (Nat × Nat × Int)),
      sumMultL f (xs.foldl (fun a pq => insertCount pq a) acc) = sumMultL f acc + sumPairL f xs := by
    intro xs; induction xs with
    | nil => intro acc; simp [sumPairL]
    | cons x tl ih => intro acc; simp only [List.foldl_cons]; rw [ih, sumMultL_insertCount, sumPairL_cons]; omega
  unfold countPairs; rw [hgen l []]; simp [sumMultL]
private theorem sumPairL_map_range (r c : Nat) (f : Nat → Nat → Int) :
    sumPairL f ((List.range 120).map (fun k => (symOidNat r k, symOidNat c k))) =
    sumFin120 (fun k => f (symOidNat r k.val) (symOidNat c k.val)) := by
  have hfr : (List.finRange 120).map Fin.val = List.range 120 := rfl
  rw [← hfr, List.map_map]; unfold sumPairL sumFin120
  have hgen : ∀ (l : List (Fin 120)) (acc : Int),
      (l.map ((fun k => (symOidNat r k, symOidNat c k)) ∘ Fin.val)).foldl (fun a pq => a + f pq.1 pq.2) acc =
      l.foldl (fun a k => a + f (symOidNat r k.val) (symOidNat c k.val)) acc := by
    intro l; induction l with | nil => intro _; rfl | cons a tl ih => intro acc; exact ih _
  exact hgen (List.finRange 120) 0

private inductive SumTree
  | leaf (p q : Nat) (m : Int)
  | node (l r : SumTree)
private def evalTree (f : Nat → Nat → Int) : SumTree → Int
  | .leaf p q m => if m == 1 then f p q else Int.mul m (f p q)
  | .node l r => Int.add (evalTree f l) (evalTree f r)
private def treeToList : SumTree → List (Nat × Nat × Int)
  | .leaf p q m => [(p, q, m)]
  | .node l r => treeToList l ++ treeToList r
private theorem evalTree_eq_sumMultL (t : SumTree) (f : Nat → Nat → Int) :
    evalTree f t = sumMultL f (treeToList t) := by
  induction t with
  | leaf p q m =>
    unfold evalTree treeToList sumMultL; simp only [List.foldl_cons, List.foldl_nil, Int.zero_add]
    cases hm : (m == 1)
    · simp only [Bool.false_eq_true, ite_false]; rfl
    · simp only [ite_true]; rw [beq_iff_eq.mp hm, Int.one_mul]
  | node l r ihl ihr =>
    unfold evalTree treeToList sumMultL
    rw [List.foldl_append, foldl_add_shift]
    change evalTree f l + evalTree f r = _; rw [ihl, ihr]; rfl

private def sparseTree0 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 0 1) (SumTree.node (SumTree.leaf 1 1 1) (SumTree.leaf 2 2 8))) (SumTree.node (SumTree.leaf 3 3 6) (SumTree.node (SumTree.leaf 4 4 12) (SumTree.leaf 5 5 12)))) (SumTree.node (SumTree.node (SumTree.leaf 6 6 8) (SumTree.node (SumTree.leaf 7 7 8) (SumTree.leaf 8 8 8))) (SumTree.node (SumTree.leaf 9 9 8) (SumTree.node (SumTree.leaf 10 10 24) (SumTree.leaf 11 11 24)))))
private theorem sparseM_eq_0 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 0 k))) = treeToList sparseTree0 := rfl
private def sparseTree1 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 1 1) (SumTree.node (SumTree.leaf 1 0 1) (SumTree.leaf 2 2 8))) (SumTree.node (SumTree.leaf 3 3 6) (SumTree.node (SumTree.leaf 4 5 12) (SumTree.leaf 5 4 12)))) (SumTree.node (SumTree.node (SumTree.leaf 6 7 8) (SumTree.node (SumTree.leaf 7 6 8) (SumTree.leaf 8 9 8))) (SumTree.node (SumTree.leaf 9 8 8) (SumTree.node (SumTree.leaf 10 11 24) (SumTree.leaf 11 10 24)))))
private theorem sparseM_eq_1 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 1 k))) = treeToList sparseTree1 := rfl
private def sparseTree2 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 2 1) (SumTree.leaf 1 2 1)) (SumTree.node (SumTree.leaf 2 12 1) (SumTree.node (SumTree.leaf 2 13 3) (SumTree.leaf 2 14 3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 15 1) (SumTree.leaf 3 4 3)) (SumTree.node (SumTree.leaf 3 5 3) (SumTree.node (SumTree.leaf 4 16 6) (SumTree.leaf 4 17 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 18 3) (SumTree.leaf 5 16 6)) (SumTree.node (SumTree.leaf 5 17 3) (SumTree.node (SumTree.leaf 5 18 3) (SumTree.leaf 6 8 1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 9 1) (SumTree.node (SumTree.leaf 6 10 3) (SumTree.leaf 6 11 3))) (SumTree.node (SumTree.leaf 7 8 1) (SumTree.node (SumTree.leaf 7 9 1) (SumTree.leaf 7 10 3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 11 3) (SumTree.leaf 8 19 1)) (SumTree.node (SumTree.leaf 8 20 1) (SumTree.node (SumTree.leaf 8 21 3) (SumTree.leaf 8 22 3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 19 1) (SumTree.leaf 9 20 1)) (SumTree.node (SumTree.leaf 9 21 3) (SumTree.node (SumTree.leaf 9 22 3) (SumTree.leaf 10 21 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 22 3) (SumTree.leaf 10 23 6)) (SumTree.node (SumTree.leaf 10 24 3) (SumTree.node (SumTree.leaf 10 25 6) (SumTree.leaf 10 26 3)))) (SumTree.node (SumTree.node (SumTree.leaf 11 21 3) (SumTree.node (SumTree.leaf 11 22 3) (SumTree.leaf 11 23 6))) (SumTree.node (SumTree.leaf 11 24 3) (SumTree.node (SumTree.leaf 11 25 6) (SumTree.leaf 11 26 3)))))))
private theorem sparseM_eq_2 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 2 k))) = treeToList sparseTree2 := rfl
private def sparseTree3 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 3 1) (SumTree.node (SumTree.leaf 1 3 1) (SumTree.leaf 2 4 4))) (SumTree.node (SumTree.node (SumTree.leaf 2 5 4) (SumTree.leaf 3 0 1)) (SumTree.node (SumTree.leaf 3 1 1) (SumTree.leaf 3 3 4)))) (SumTree.node (SumTree.node (SumTree.leaf 4 2 4) (SumTree.node (SumTree.leaf 4 4 4) (SumTree.leaf 4 5 4))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 4) (SumTree.leaf 5 4 4)) (SumTree.node (SumTree.leaf 5 5 4) (SumTree.leaf 6 6 4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 7 4) (SumTree.node (SumTree.leaf 7 6 4) (SumTree.leaf 7 7 4))) (SumTree.node (SumTree.node (SumTree.leaf 8 10 4) (SumTree.leaf 8 11 4)) (SumTree.node (SumTree.leaf 9 10 4) (SumTree.leaf 9 11 4)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 8 4) (SumTree.leaf 10 9 4)) (SumTree.node (SumTree.leaf 10 10 8) (SumTree.leaf 10 11 8))) (SumTree.node (SumTree.node (SumTree.leaf 11 8 4) (SumTree.leaf 11 9 4)) (SumTree.node (SumTree.leaf 11 10 8) (SumTree.leaf 11 11 8))))))
private theorem sparseM_eq_3 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 10 k))) = treeToList sparseTree3 := rfl
private def sparseTree4 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 4 1) (SumTree.leaf 1 5 1)) (SumTree.node (SumTree.leaf 2 16 4) (SumTree.node (SumTree.leaf 2 17 2) (SumTree.leaf 2 18 2)))) (SumTree.node (SumTree.node (SumTree.leaf 3 2 2) (SumTree.leaf 3 4 2)) (SumTree.node (SumTree.leaf 3 5 2) (SumTree.node (SumTree.leaf 4 12 1) (SumTree.leaf 4 13 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 14 2) (SumTree.leaf 4 16 4)) (SumTree.node (SumTree.leaf 4 18 4) (SumTree.node (SumTree.leaf 5 13 2) (SumTree.leaf 5 14 1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 15 1) (SumTree.node (SumTree.leaf 5 16 4) (SumTree.leaf 5 17 4))) (SumTree.node (SumTree.leaf 6 8 2) (SumTree.node (SumTree.leaf 6 10 4) (SumTree.leaf 6 11 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 9 2) (SumTree.leaf 7 10 2)) (SumTree.node (SumTree.leaf 7 11 4) (SumTree.node (SumTree.leaf 8 21 2) (SumTree.leaf 8 24 2)))) (SumTree.node (SumTree.node (SumTree.leaf 8 25 4) (SumTree.leaf 9 22 2)) (SumTree.node (SumTree.leaf 9 23 4) (SumTree.node (SumTree.leaf 9 26 2) (SumTree.leaf 10 19 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 21 4) (SumTree.leaf 10 22 6)) (SumTree.node (SumTree.leaf 10 23 4) (SumTree.node (SumTree.leaf 10 24 4) (SumTree.leaf 10 25 4)))) (SumTree.node (SumTree.node (SumTree.leaf 11 20 2) (SumTree.node (SumTree.leaf 11 21 6) (SumTree.leaf 11 22 4))) (SumTree.node (SumTree.leaf 11 23 4) (SumTree.node (SumTree.leaf 11 25 4) (SumTree.leaf 11 26 4)))))))
private theorem sparseM_eq_4 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 12 k))) = treeToList sparseTree4 := rfl
private def sparseTree5 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 5 1) (SumTree.leaf 1 4 1)) (SumTree.node (SumTree.leaf 2 16 4) (SumTree.node (SumTree.leaf 2 17 2) (SumTree.leaf 2 18 2)))) (SumTree.node (SumTree.node (SumTree.leaf 3 2 2) (SumTree.leaf 3 4 2)) (SumTree.node (SumTree.leaf 3 5 2) (SumTree.node (SumTree.leaf 4 13 2) (SumTree.leaf 4 14 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 15 1) (SumTree.leaf 4 16 4)) (SumTree.node (SumTree.leaf 4 17 4) (SumTree.node (SumTree.leaf 5 12 1) (SumTree.leaf 5 13 1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 14 2) (SumTree.node (SumTree.leaf 5 16 4) (SumTree.leaf 5 18 4))) (SumTree.node (SumTree.leaf 6 9 2) (SumTree.node (SumTree.leaf 6 10 2) (SumTree.leaf 6 11 4)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 8 2) (SumTree.leaf 7 10 4)) (SumTree.node (SumTree.leaf 7 11 2) (SumTree.node (SumTree.leaf 8 22 2) (SumTree.leaf 8 23 4)))) (SumTree.node (SumTree.node (SumTree.leaf 8 26 2) (SumTree.leaf 9 21 2)) (SumTree.node (SumTree.leaf 9 24 2) (SumTree.node (SumTree.leaf 9 25 4) (SumTree.leaf 10 20 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 21 6) (SumTree.leaf 10 22 4)) (SumTree.node (SumTree.leaf 10 23 4) (SumTree.node (SumTree.leaf 10 25 4) (SumTree.leaf 10 26 4)))) (SumTree.node (SumTree.node (SumTree.leaf 11 19 2) (SumTree.node (SumTree.leaf 11 21 4) (SumTree.leaf 11 22 6))) (SumTree.node (SumTree.leaf 11 23 4) (SumTree.node (SumTree.leaf 11 24 4) (SumTree.leaf 11 25 4)))))))
private theorem sparseM_eq_5 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 16 k))) = treeToList sparseTree5 := rfl
private def sparseTree6 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 6 1) (SumTree.leaf 1 7 1)) (SumTree.node (SumTree.leaf 2 8 1) (SumTree.node (SumTree.leaf 2 9 1) (SumTree.leaf 2 10 3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 11 3) (SumTree.leaf 3 6 3)) (SumTree.node (SumTree.leaf 3 7 3) (SumTree.node (SumTree.leaf 4 8 3) (SumTree.leaf 4 10 6))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 11 3) (SumTree.leaf 5 9 3)) (SumTree.node (SumTree.leaf 5 10 3) (SumTree.node (SumTree.leaf 5 11 6) (SumTree.leaf 6 0 1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 3 3) (SumTree.node (SumTree.leaf 6 6 3) (SumTree.leaf 6 7 1))) (SumTree.node (SumTree.leaf 7 1 1) (SumTree.node (SumTree.leaf 7 3 3) (SumTree.leaf 7 6 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 7 3) (SumTree.leaf 8 2 1)) (SumTree.node (SumTree.leaf 8 4 3) (SumTree.node (SumTree.leaf 8 8 1) (SumTree.leaf 8 10 3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 2 1) (SumTree.leaf 9 5 3)) (SumTree.node (SumTree.leaf 9 9 1) (SumTree.node (SumTree.leaf 9 11 3) (SumTree.leaf 10 2 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 4 6) (SumTree.leaf 10 5 3)) (SumTree.node (SumTree.leaf 10 8 3) (SumTree.node (SumTree.leaf 10 10 3) (SumTree.leaf 10 11 6)))) (SumTree.node (SumTree.node (SumTree.leaf 11 2 3) (SumTree.node (SumTree.leaf 11 4 3) (SumTree.leaf 11 5 6))) (SumTree.node (SumTree.leaf 11 9 3) (SumTree.node (SumTree.leaf 11 10 6) (SumTree.leaf 11 11 3)))))))
private theorem sparseM_eq_6 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 40 k))) = treeToList sparseTree6 := rfl
private def sparseTree7 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 7 1) (SumTree.leaf 1 6 1)) (SumTree.node (SumTree.leaf 2 8 1) (SumTree.node (SumTree.leaf 2 9 1) (SumTree.leaf 2 10 3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 11 3) (SumTree.leaf 3 6 3)) (SumTree.node (SumTree.leaf 3 7 3) (SumTree.node (SumTree.leaf 4 9 3) (SumTree.leaf 4 10 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 11 6) (SumTree.leaf 5 8 3)) (SumTree.node (SumTree.leaf 5 10 6) (SumTree.node (SumTree.leaf 5 11 3) (SumTree.leaf 6 1 1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 3 3) (SumTree.node (SumTree.leaf 6 6 1) (SumTree.leaf 6 7 3))) (SumTree.node (SumTree.leaf 7 0 1) (SumTree.node (SumTree.leaf 7 3 3) (SumTree.leaf 7 6 3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 7 1) (SumTree.leaf 8 2 1)) (SumTree.node (SumTree.leaf 8 5 3) (SumTree.node (SumTree.leaf 8 9 1) (SumTree.leaf 8 11 3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 2 1) (SumTree.leaf 9 4 3)) (SumTree.node (SumTree.leaf 9 8 1) (SumTree.node (SumTree.leaf 9 10 3) (SumTree.leaf 10 2 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 4 3) (SumTree.leaf 10 5 6)) (SumTree.node (SumTree.leaf 10 9 3) (SumTree.node (SumTree.leaf 10 10 6) (SumTree.leaf 10 11 3)))) (SumTree.node (SumTree.node (SumTree.leaf 11 2 3) (SumTree.node (SumTree.leaf 11 4 6) (SumTree.leaf 11 5 3))) (SumTree.node (SumTree.leaf 11 8 3) (SumTree.node (SumTree.leaf 11 10 3) (SumTree.leaf 11 11 6)))))))
private theorem sparseM_eq_7 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 41 k))) = treeToList sparseTree7 := rfl
private def sparseTree8 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 8 1) (SumTree.leaf 1 9 1)) (SumTree.node (SumTree.leaf 2 19 1) (SumTree.node (SumTree.leaf 2 20 1) (SumTree.leaf 2 21 3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 22 3) (SumTree.leaf 3 10 3)) (SumTree.node (SumTree.leaf 3 11 3) (SumTree.node (SumTree.leaf 4 21 3) (SumTree.leaf 4 24 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 25 6) (SumTree.leaf 5 22 3)) (SumTree.node (SumTree.leaf 5 23 6) (SumTree.node (SumTree.leaf 5 26 3) (SumTree.leaf 6 2 1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 4 3) (SumTree.node (SumTree.leaf 6 8 1) (SumTree.leaf 6 10 3))) (SumTree.node (SumTree.leaf 7 2 1) (SumTree.node (SumTree.leaf 7 5 3) (SumTree.leaf 7 9 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 11 3) (SumTree.leaf 8 12 1)) (SumTree.node (SumTree.leaf 8 18 3) (SumTree.node (SumTree.leaf 8 19 1) (SumTree.leaf 8 24 3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 15 1) (SumTree.leaf 9 17 3)) (SumTree.node (SumTree.leaf 9 20 1) (SumTree.node (SumTree.leaf 9 26 3) (SumTree.leaf 10 14 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 16 6) (SumTree.leaf 10 18 3)) (SumTree.node (SumTree.leaf 10 21 3) (SumTree.node (SumTree.leaf 10 22 3) (SumTree.leaf 10 25 6)))) (SumTree.node (SumTree.node (SumTree.leaf 11 13 3) (SumTree.node (SumTree.leaf 11 16 6) (SumTree.leaf 11 17 3))) (SumTree.node (SumTree.leaf 11 21 3) (SumTree.node (SumTree.leaf 11 22 3) (SumTree.leaf 11 23 6)))))))
private theorem sparseM_eq_8 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 42 k))) = treeToList sparseTree8 := rfl
private def sparseTree9 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 9 1) (SumTree.leaf 1 8 1)) (SumTree.node (SumTree.leaf 2 19 1) (SumTree.node (SumTree.leaf 2 20 1) (SumTree.leaf 2 21 3)))) (SumTree.node (SumTree.node (SumTree.leaf 2 22 3) (SumTree.leaf 3 10 3)) (SumTree.node (SumTree.leaf 3 11 3) (SumTree.node (SumTree.leaf 4 22 3) (SumTree.leaf 4 23 6))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 26 3) (SumTree.leaf 5 21 3)) (SumTree.node (SumTree.leaf 5 24 3) (SumTree.node (SumTree.leaf 5 25 6) (SumTree.leaf 6 2 1)))) (SumTree.node (SumTree.node (SumTree.leaf 6 5 3) (SumTree.node (SumTree.leaf 6 9 1) (SumTree.leaf 6 11 3))) (SumTree.node (SumTree.leaf 7 2 1) (SumTree.node (SumTree.leaf 7 4 3) (SumTree.leaf 7 8 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 10 3) (SumTree.leaf 8 15 1)) (SumTree.node (SumTree.leaf 8 17 3) (SumTree.node (SumTree.leaf 8 20 1) (SumTree.leaf 8 26 3)))) (SumTree.node (SumTree.node (SumTree.leaf 9 12 1) (SumTree.leaf 9 18 3)) (SumTree.node (SumTree.leaf 9 19 1) (SumTree.node (SumTree.leaf 9 24 3) (SumTree.leaf 10 13 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 16 6) (SumTree.leaf 10 17 3)) (SumTree.node (SumTree.leaf 10 21 3) (SumTree.node (SumTree.leaf 10 22 3) (SumTree.leaf 10 23 6)))) (SumTree.node (SumTree.node (SumTree.leaf 11 14 3) (SumTree.node (SumTree.leaf 11 16 6) (SumTree.leaf 11 18 3))) (SumTree.node (SumTree.leaf 11 21 3) (SumTree.node (SumTree.leaf 11 22 3) (SumTree.leaf 11 25 6)))))))
private theorem sparseM_eq_9 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 43 k))) = treeToList sparseTree9 := rfl
private def sparseTree10 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 10 1) (SumTree.leaf 1 11 1)) (SumTree.node (SumTree.leaf 2 21 1) (SumTree.leaf 2 22 1))) (SumTree.node (SumTree.node (SumTree.leaf 2 23 2) (SumTree.leaf 2 24 1)) (SumTree.node (SumTree.leaf 2 25 2) (SumTree.leaf 2 26 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 3 8 1) (SumTree.leaf 3 9 1)) (SumTree.node (SumTree.leaf 3 10 2) (SumTree.leaf 3 11 2))) (SumTree.node (SumTree.node (SumTree.leaf 4 19 1) (SumTree.leaf 4 21 2)) (SumTree.node (SumTree.leaf 4 22 3) (SumTree.node (SumTree.leaf 4 23 2) (SumTree.leaf 4 24 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 25 2) (SumTree.leaf 5 20 1)) (SumTree.node (SumTree.leaf 5 21 3) (SumTree.leaf 5 22 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 23 2) (SumTree.leaf 5 25 2)) (SumTree.node (SumTree.leaf 5 26 2) (SumTree.node (SumTree.leaf 6 2 1) (SumTree.leaf 6 4 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 5 1) (SumTree.leaf 6 8 1)) (SumTree.node (SumTree.leaf 6 10 1) (SumTree.leaf 6 11 2))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 1) (SumTree.leaf 7 4 1)) (SumTree.node (SumTree.leaf 7 5 2) (SumTree.node (SumTree.leaf 7 9 1) (SumTree.leaf 7 10 2))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 11 1) (SumTree.leaf 8 14 1)) (SumTree.node (SumTree.leaf 8 16 2) (SumTree.leaf 8 18 1))) (SumTree.node (SumTree.node (SumTree.leaf 8 21 1) (SumTree.leaf 8 22 1)) (SumTree.node (SumTree.leaf 8 25 2) (SumTree.leaf 9 13 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 16 2) (SumTree.leaf 9 17 1)) (SumTree.node (SumTree.leaf 9 21 1) (SumTree.leaf 9 22 1))) (SumTree.node (SumTree.node (SumTree.leaf 9 23 2) (SumTree.leaf 10 12 1)) (SumTree.node (SumTree.leaf 10 13 2) (SumTree.node (SumTree.leaf 10 16 4) (SumTree.leaf 10 17 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 18 3) (SumTree.leaf 10 20 1)) (SumTree.node (SumTree.leaf 10 21 4) (SumTree.leaf 10 23 2))) (SumTree.node (SumTree.node (SumTree.leaf 10 24 2) (SumTree.leaf 10 25 2)) (SumTree.node (SumTree.leaf 10 26 1) (SumTree.node (SumTree.leaf 11 14 2) (SumTree.leaf 11 15 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 16 4) (SumTree.leaf 11 17 3)) (SumTree.node (SumTree.leaf 11 18 2) (SumTree.leaf 11 19 1))) (SumTree.node (SumTree.node (SumTree.leaf 11 22 4) (SumTree.leaf 11 23 2)) (SumTree.node (SumTree.leaf 11 24 1) (SumTree.node (SumTree.leaf 11 25 2) (SumTree.leaf 11 26 2))))))))
private theorem sparseM_eq_10 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 44 k))) = treeToList sparseTree10 := rfl
private def sparseTree11 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 0 11 1) (SumTree.leaf 1 10 1)) (SumTree.node (SumTree.leaf 2 21 1) (SumTree.leaf 2 22 1))) (SumTree.node (SumTree.node (SumTree.leaf 2 23 2) (SumTree.leaf 2 24 1)) (SumTree.node (SumTree.leaf 2 25 2) (SumTree.leaf 2 26 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 3 8 1) (SumTree.leaf 3 9 1)) (SumTree.node (SumTree.leaf 3 10 2) (SumTree.leaf 3 11 2))) (SumTree.node (SumTree.node (SumTree.leaf 4 20 1) (SumTree.leaf 4 21 3)) (SumTree.node (SumTree.leaf 4 22 2) (SumTree.node (SumTree.leaf 4 23 2) (SumTree.leaf 4 25 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 4 26 2) (SumTree.leaf 5 19 1)) (SumTree.node (SumTree.leaf 5 21 2) (SumTree.leaf 5 22 3))) (SumTree.node (SumTree.node (SumTree.leaf 5 23 2) (SumTree.leaf 5 24 2)) (SumTree.node (SumTree.leaf 5 25 2) (SumTree.node (SumTree.leaf 6 2 1) (SumTree.leaf 6 4 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 6 5 2) (SumTree.leaf 6 9 1)) (SumTree.node (SumTree.leaf 6 10 2) (SumTree.leaf 6 11 1))) (SumTree.node (SumTree.node (SumTree.leaf 7 2 1) (SumTree.leaf 7 4 2)) (SumTree.node (SumTree.leaf 7 5 1) (SumTree.node (SumTree.leaf 7 8 1) (SumTree.leaf 7 10 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 7 11 2) (SumTree.leaf 8 13 1)) (SumTree.node (SumTree.leaf 8 16 2) (SumTree.leaf 8 17 1))) (SumTree.node (SumTree.node (SumTree.leaf 8 21 1) (SumTree.leaf 8 22 1)) (SumTree.node (SumTree.leaf 8 23 2) (SumTree.leaf 9 14 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 16 2) (SumTree.leaf 9 18 1)) (SumTree.node (SumTree.leaf 9 21 1) (SumTree.leaf 9 22 1))) (SumTree.node (SumTree.node (SumTree.leaf 9 25 2) (SumTree.leaf 10 14 2)) (SumTree.node (SumTree.leaf 10 15 1) (SumTree.node (SumTree.leaf 10 16 4) (SumTree.leaf 10 17 3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 18 2) (SumTree.leaf 10 19 1)) (SumTree.node (SumTree.leaf 10 22 4) (SumTree.leaf 10 23 2))) (SumTree.node (SumTree.node (SumTree.leaf 10 24 1) (SumTree.leaf 10 25 2)) (SumTree.node (SumTree.leaf 10 26 2) (SumTree.node (SumTree.leaf 11 12 1) (SumTree.leaf 11 13 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 16 4) (SumTree.leaf 11 17 2)) (SumTree.node (SumTree.leaf 11 18 3) (SumTree.leaf 11 20 1))) (SumTree.node (SumTree.node (SumTree.leaf 11 21 4) (SumTree.leaf 11 23 2)) (SumTree.node (SumTree.leaf 11 24 2) (SumTree.node (SumTree.leaf 11 25 2) (SumTree.leaf 11 26 1))))))))
private theorem sparseM_eq_11 : countPairs ((List.range 120).map (fun k => (symOidNat 0 k, symOidNat 47 k))) = treeToList sparseTree11 := rfl
private def sparseTree12 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 2) (SumTree.leaf 4 4 3)) (SumTree.node (SumTree.leaf 5 5 3) (SumTree.node (SumTree.leaf 8 8 2) (SumTree.leaf 9 9 2)))) (SumTree.node (SumTree.node (SumTree.leaf 10 10 6) (SumTree.node (SumTree.leaf 11 11 6) (SumTree.leaf 12 12 1))) (SumTree.node (SumTree.leaf 13 13 3) (SumTree.node (SumTree.leaf 14 14 3) (SumTree.leaf 15 15 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 16 12) (SumTree.leaf 17 17 6)) (SumTree.node (SumTree.leaf 18 18 6) (SumTree.node (SumTree.leaf 19 19 2) (SumTree.leaf 20 20 2)))) (SumTree.node (SumTree.node (SumTree.leaf 21 21 12) (SumTree.node (SumTree.leaf 22 22 12) (SumTree.leaf 23 23 12))) (SumTree.node (SumTree.leaf 24 24 6) (SumTree.node (SumTree.leaf 25 25 12) (SumTree.leaf 26 26 6))))))
private theorem sparseM_eq_12 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 2 k))) = treeToList sparseTree12 := rfl
private def sparseTree13 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 2) (SumTree.leaf 4 4 1)) (SumTree.node (SumTree.leaf 4 5 2) (SumTree.node (SumTree.leaf 5 4 2) (SumTree.leaf 5 5 1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 11 2) (SumTree.node (SumTree.leaf 9 10 2) (SumTree.leaf 10 9 2))) (SumTree.node (SumTree.leaf 10 10 4) (SumTree.node (SumTree.leaf 11 8 2) (SumTree.leaf 11 11 4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 13 1) (SumTree.leaf 13 12 1)) (SumTree.node (SumTree.leaf 13 13 2) (SumTree.node (SumTree.leaf 14 14 2) (SumTree.leaf 14 15 1)))) (SumTree.node (SumTree.node (SumTree.leaf 15 14 1) (SumTree.node (SumTree.leaf 16 16 4) (SumTree.leaf 16 17 4))) (SumTree.node (SumTree.leaf 16 18 4) (SumTree.node (SumTree.leaf 17 16 4) (SumTree.leaf 17 18 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 16 4) (SumTree.leaf 18 17 2)) (SumTree.node (SumTree.leaf 19 22 2) (SumTree.node (SumTree.leaf 20 21 2) (SumTree.leaf 21 20 2)))) (SumTree.node (SumTree.node (SumTree.leaf 21 21 4) (SumTree.node (SumTree.leaf 21 23 4) (SumTree.leaf 21 24 2))) (SumTree.node (SumTree.leaf 22 19 2) (SumTree.node (SumTree.leaf 22 22 4) (SumTree.leaf 22 25 4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 26 2) (SumTree.leaf 23 21 4)) (SumTree.node (SumTree.leaf 23 23 4) (SumTree.node (SumTree.leaf 23 24 4) (SumTree.leaf 24 21 2)))) (SumTree.node (SumTree.node (SumTree.leaf 24 23 4) (SumTree.node (SumTree.leaf 25 22 4) (SumTree.leaf 25 25 4))) (SumTree.node (SumTree.leaf 25 26 4) (SumTree.node (SumTree.leaf 26 22 2) (SumTree.leaf 26 25 4)))))))
private theorem sparseM_eq_13 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 3 k))) = treeToList sparseTree13 := rfl
private def sparseTree14 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 2) (SumTree.leaf 4 4 2)) (SumTree.node (SumTree.leaf 4 5 1) (SumTree.node (SumTree.leaf 5 4 1) (SumTree.leaf 5 5 2)))) (SumTree.node (SumTree.node (SumTree.leaf 8 10 2) (SumTree.node (SumTree.leaf 9 11 2) (SumTree.leaf 10 8 2))) (SumTree.node (SumTree.leaf 10 11 4) (SumTree.node (SumTree.leaf 11 9 2) (SumTree.leaf 11 10 4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 14 1) (SumTree.leaf 13 14 2)) (SumTree.node (SumTree.leaf 13 15 1) (SumTree.node (SumTree.leaf 14 12 1) (SumTree.leaf 14 13 2)))) (SumTree.node (SumTree.node (SumTree.leaf 15 13 1) (SumTree.node (SumTree.leaf 16 16 4) (SumTree.leaf 16 17 4))) (SumTree.node (SumTree.leaf 16 18 4) (SumTree.node (SumTree.leaf 17 16 4) (SumTree.leaf 17 17 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 16 4) (SumTree.leaf 18 18 2)) (SumTree.node (SumTree.leaf 19 21 2) (SumTree.node (SumTree.leaf 20 22 2) (SumTree.leaf 21 19 2)))) (SumTree.node (SumTree.node (SumTree.leaf 21 22 4) (SumTree.node (SumTree.leaf 21 25 4) (SumTree.leaf 21 26 2))) (SumTree.node (SumTree.leaf 22 20 2) (SumTree.node (SumTree.leaf 22 21 4) (SumTree.leaf 22 23 4))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 24 2) (SumTree.leaf 23 22 4)) (SumTree.node (SumTree.leaf 23 25 4) (SumTree.node (SumTree.leaf 23 26 4) (SumTree.leaf 24 22 2)))) (SumTree.node (SumTree.node (SumTree.leaf 24 25 4) (SumTree.node (SumTree.leaf 25 21 4) (SumTree.leaf 25 23 4))) (SumTree.node (SumTree.leaf 25 24 4) (SumTree.node (SumTree.leaf 26 21 2) (SumTree.leaf 26 23 4)))))))
private theorem sparseM_eq_14 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 6 k))) = treeToList sparseTree14 := rfl
private def sparseTree15 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 2 2) (SumTree.leaf 4 5 3)) (SumTree.node (SumTree.leaf 5 4 3) (SumTree.node (SumTree.leaf 8 9 2) (SumTree.leaf 9 8 2)))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 6) (SumTree.node (SumTree.leaf 11 10 6) (SumTree.leaf 12 15 1))) (SumTree.node (SumTree.leaf 13 14 3) (SumTree.node (SumTree.leaf 14 13 3) (SumTree.leaf 15 12 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 16 12) (SumTree.leaf 17 18 6)) (SumTree.node (SumTree.leaf 18 17 6) (SumTree.node (SumTree.leaf 19 20 2) (SumTree.leaf 20 19 2)))) (SumTree.node (SumTree.node (SumTree.leaf 21 22 12) (SumTree.node (SumTree.leaf 22 21 12) (SumTree.leaf 23 25 12))) (SumTree.node (SumTree.leaf 24 26 6) (SumTree.node (SumTree.leaf 25 23 12) (SumTree.leaf 26 24 6))))))
private theorem sparseM_eq_15 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 9 k))) = treeToList sparseTree15 := rfl
private def sparseTree16 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 4 1) (SumTree.leaf 2 5 1)) (SumTree.node (SumTree.leaf 4 2 1) (SumTree.node (SumTree.leaf 4 4 1) (SumTree.leaf 4 5 1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 1) (SumTree.leaf 5 4 1)) (SumTree.node (SumTree.leaf 5 5 1) (SumTree.node (SumTree.leaf 8 10 1) (SumTree.leaf 8 11 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 10 1) (SumTree.leaf 9 11 1)) (SumTree.node (SumTree.leaf 10 8 1) (SumTree.node (SumTree.leaf 10 9 1) (SumTree.leaf 10 10 2)))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 2) (SumTree.node (SumTree.leaf 11 8 1) (SumTree.leaf 11 9 1))) (SumTree.node (SumTree.leaf 11 10 2) (SumTree.node (SumTree.leaf 11 11 2) (SumTree.leaf 12 16 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 16 1) (SumTree.leaf 13 17 1)) (SumTree.node (SumTree.leaf 13 18 1) (SumTree.node (SumTree.leaf 14 16 1) (SumTree.leaf 14 17 1)))) (SumTree.node (SumTree.node (SumTree.leaf 14 18 1) (SumTree.leaf 15 16 1)) (SumTree.node (SumTree.leaf 16 12 1) (SumTree.node (SumTree.leaf 16 13 1) (SumTree.leaf 16 14 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 15 1) (SumTree.leaf 16 16 4)) (SumTree.node (SumTree.leaf 16 17 2) (SumTree.node (SumTree.leaf 16 18 2) (SumTree.leaf 17 13 1)))) (SumTree.node (SumTree.node (SumTree.leaf 17 14 1) (SumTree.node (SumTree.leaf 17 16 2) (SumTree.leaf 17 17 1))) (SumTree.node (SumTree.leaf 17 18 1) (SumTree.node (SumTree.leaf 18 13 1) (SumTree.leaf 18 14 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 16 2) (SumTree.leaf 18 17 1)) (SumTree.node (SumTree.leaf 18 18 1) (SumTree.node (SumTree.leaf 19 23 1) (SumTree.leaf 19 25 1)))) (SumTree.node (SumTree.node (SumTree.leaf 20 23 1) (SumTree.leaf 20 25 1)) (SumTree.node (SumTree.leaf 21 21 2) (SumTree.node (SumTree.leaf 21 22 2) (SumTree.leaf 21 23 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 24 2) (SumTree.leaf 21 25 2)) (SumTree.node (SumTree.leaf 21 26 2) (SumTree.node (SumTree.leaf 22 21 2) (SumTree.leaf 22 22 2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 23 2) (SumTree.node (SumTree.leaf 22 24 2) (SumTree.leaf 22 25 2))) (SumTree.node (SumTree.leaf 22 26 2) (SumTree.node (SumTree.leaf 23 19 1) (SumTree.leaf 23 20 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 21 2) (SumTree.leaf 23 22 2)) (SumTree.node (SumTree.leaf 23 23 2) (SumTree.node (SumTree.leaf 23 24 1) (SumTree.leaf 23 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 26 1) (SumTree.node (SumTree.leaf 24 21 2) (SumTree.leaf 24 22 2))) (SumTree.node (SumTree.leaf 24 23 1) (SumTree.node (SumTree.leaf 24 25 1) (SumTree.leaf 25 19 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 20 1) (SumTree.leaf 25 21 2)) (SumTree.node (SumTree.leaf 25 22 2) (SumTree.node (SumTree.leaf 25 23 2) (SumTree.leaf 25 24 1)))) (SumTree.node (SumTree.node (SumTree.leaf 25 25 2) (SumTree.node (SumTree.leaf 25 26 1) (SumTree.leaf 26 21 2))) (SumTree.node (SumTree.leaf 26 22 2) (SumTree.node (SumTree.leaf 26 23 1) (SumTree.leaf 26 25 1))))))))
private theorem sparseM_eq_16 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 12 k))) = treeToList sparseTree16 := rfl
private def sparseTree17 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 4 1) (SumTree.leaf 2 5 1)) (SumTree.node (SumTree.leaf 4 2 1) (SumTree.leaf 4 5 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 1) (SumTree.leaf 5 4 2)) (SumTree.node (SumTree.leaf 8 9 1) (SumTree.leaf 8 11 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 1) (SumTree.leaf 9 10 1)) (SumTree.node (SumTree.leaf 10 9 1) (SumTree.leaf 10 10 2))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 3) (SumTree.leaf 11 8 1)) (SumTree.node (SumTree.leaf 11 10 3) (SumTree.leaf 11 11 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 17 1) (SumTree.leaf 13 16 2)) (SumTree.node (SumTree.leaf 13 18 1) (SumTree.leaf 14 16 2))) (SumTree.node (SumTree.node (SumTree.leaf 14 17 1) (SumTree.leaf 15 18 1)) (SumTree.node (SumTree.leaf 16 13 2) (SumTree.leaf 16 14 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 16 4) (SumTree.leaf 16 17 2)) (SumTree.node (SumTree.leaf 16 18 2) (SumTree.leaf 17 12 1))) (SumTree.node (SumTree.node (SumTree.leaf 17 14 1) (SumTree.leaf 17 16 2)) (SumTree.node (SumTree.leaf 17 18 2) (SumTree.node (SumTree.leaf 18 13 1) (SumTree.leaf 18 15 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 16 2) (SumTree.leaf 18 17 2)) (SumTree.node (SumTree.leaf 19 21 1) (SumTree.leaf 19 26 1))) (SumTree.node (SumTree.node (SumTree.leaf 20 22 1) (SumTree.leaf 20 24 1)) (SumTree.node (SumTree.leaf 21 19 1) (SumTree.leaf 21 21 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 22 2) (SumTree.leaf 21 23 4)) (SumTree.node (SumTree.leaf 21 25 2) (SumTree.leaf 21 26 1))) (SumTree.node (SumTree.node (SumTree.leaf 22 20 1) (SumTree.leaf 22 21 2)) (SumTree.node (SumTree.leaf 22 22 2) (SumTree.node (SumTree.leaf 22 23 2) (SumTree.leaf 22 24 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 25 4) (SumTree.leaf 23 21 4)) (SumTree.node (SumTree.leaf 23 22 2) (SumTree.leaf 23 24 2))) (SumTree.node (SumTree.node (SumTree.leaf 23 25 4) (SumTree.leaf 24 20 1)) (SumTree.node (SumTree.leaf 24 22 1) (SumTree.leaf 24 23 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 24 26 2) (SumTree.leaf 25 21 2)) (SumTree.node (SumTree.leaf 25 22 4) (SumTree.leaf 25 23 4))) (SumTree.node (SumTree.node (SumTree.leaf 25 26 2) (SumTree.leaf 26 19 1)) (SumTree.node (SumTree.leaf 26 21 1) (SumTree.node (SumTree.leaf 26 24 2) (SumTree.leaf 26 25 2))))))))
private theorem sparseM_eq_17 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 14 k))) = treeToList sparseTree17 := rfl
private def sparseTree18 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 4 1) (SumTree.leaf 2 5 1)) (SumTree.node (SumTree.leaf 4 2 1) (SumTree.leaf 4 4 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 2 1) (SumTree.leaf 5 5 2)) (SumTree.node (SumTree.leaf 8 8 1) (SumTree.leaf 8 10 1)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 9 1) (SumTree.leaf 9 11 1)) (SumTree.node (SumTree.leaf 10 8 1) (SumTree.leaf 10 10 3))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 2) (SumTree.leaf 11 9 1)) (SumTree.node (SumTree.leaf 11 10 2) (SumTree.leaf 11 11 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 18 1) (SumTree.leaf 13 16 2)) (SumTree.node (SumTree.leaf 13 17 1) (SumTree.leaf 14 16 2))) (SumTree.node (SumTree.node (SumTree.leaf 14 18 1) (SumTree.leaf 15 17 1)) (SumTree.node (SumTree.leaf 16 13 2) (SumTree.leaf 16 14 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 16 4) (SumTree.leaf 16 17 2)) (SumTree.node (SumTree.leaf 16 18 2) (SumTree.leaf 17 13 1))) (SumTree.node (SumTree.node (SumTree.leaf 17 15 1) (SumTree.leaf 17 16 2)) (SumTree.node (SumTree.leaf 17 17 2) (SumTree.node (SumTree.leaf 18 12 1) (SumTree.leaf 18 14 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 16 2) (SumTree.leaf 18 18 2)) (SumTree.node (SumTree.leaf 19 22 1) (SumTree.leaf 19 24 1))) (SumTree.node (SumTree.node (SumTree.leaf 20 21 1) (SumTree.leaf 20 26 1)) (SumTree.node (SumTree.leaf 21 20 1) (SumTree.leaf 21 21 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 22 2) (SumTree.leaf 21 23 2)) (SumTree.node (SumTree.leaf 21 24 1) (SumTree.leaf 21 25 4))) (SumTree.node (SumTree.node (SumTree.leaf 22 19 1) (SumTree.leaf 22 21 2)) (SumTree.node (SumTree.leaf 22 22 2) (SumTree.node (SumTree.leaf 22 23 4) (SumTree.leaf 22 25 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 26 1) (SumTree.leaf 23 21 2)) (SumTree.node (SumTree.leaf 23 22 4) (SumTree.leaf 23 23 4))) (SumTree.node (SumTree.node (SumTree.leaf 23 26 2) (SumTree.leaf 24 19 1)) (SumTree.node (SumTree.leaf 24 21 1) (SumTree.leaf 24 24 2)))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 24 25 2) (SumTree.leaf 25 21 4)) (SumTree.node (SumTree.leaf 25 22 2) (SumTree.leaf 25 24 2))) (SumTree.node (SumTree.node (SumTree.leaf 25 25 4) (SumTree.leaf 26 20 1)) (SumTree.node (SumTree.leaf 26 22 1) (SumTree.node (SumTree.leaf 26 23 2) (SumTree.leaf 26 26 2))))))))
private theorem sparseM_eq_18 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 15 k))) = treeToList sparseTree18 := rfl
private def sparseTree19 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 1) (SumTree.leaf 2 9 1)) (SumTree.node (SumTree.leaf 4 10 3) (SumTree.node (SumTree.leaf 5 11 3) (SumTree.leaf 8 2 1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 8 1) (SumTree.leaf 9 2 1)) (SumTree.node (SumTree.leaf 9 9 1) (SumTree.node (SumTree.leaf 10 4 3) (SumTree.leaf 10 11 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 5 3) (SumTree.leaf 11 10 3)) (SumTree.node (SumTree.leaf 12 19 1) (SumTree.node (SumTree.leaf 13 22 3) (SumTree.leaf 14 21 3)))) (SumTree.node (SumTree.node (SumTree.leaf 15 20 1) (SumTree.node (SumTree.leaf 16 23 6) (SumTree.leaf 16 25 6))) (SumTree.node (SumTree.leaf 17 21 3) (SumTree.node (SumTree.leaf 17 26 3) (SumTree.leaf 18 22 3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 24 3) (SumTree.leaf 19 12 1)) (SumTree.node (SumTree.leaf 19 20 1) (SumTree.node (SumTree.leaf 20 15 1) (SumTree.leaf 20 19 1)))) (SumTree.node (SumTree.node (SumTree.leaf 21 14 3) (SumTree.leaf 21 17 3)) (SumTree.node (SumTree.leaf 21 22 3) (SumTree.node (SumTree.leaf 21 24 3) (SumTree.leaf 22 13 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 18 3) (SumTree.leaf 22 21 3)) (SumTree.node (SumTree.leaf 22 26 3) (SumTree.node (SumTree.leaf 23 16 6) (SumTree.leaf 23 23 6)))) (SumTree.node (SumTree.node (SumTree.leaf 24 18 3) (SumTree.node (SumTree.leaf 24 21 3) (SumTree.leaf 25 16 6))) (SumTree.node (SumTree.leaf 25 25 6) (SumTree.node (SumTree.leaf 26 17 3) (SumTree.leaf 26 22 3)))))))
private theorem sparseM_eq_19 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 42 k))) = treeToList sparseTree19 := rfl
private def sparseTree20 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 8 1) (SumTree.leaf 2 9 1)) (SumTree.node (SumTree.leaf 4 11 3) (SumTree.node (SumTree.leaf 5 10 3) (SumTree.leaf 8 2 1)))) (SumTree.node (SumTree.node (SumTree.leaf 8 9 1) (SumTree.leaf 9 2 1)) (SumTree.node (SumTree.leaf 9 8 1) (SumTree.node (SumTree.leaf 10 5 3) (SumTree.leaf 10 10 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 11 4 3) (SumTree.leaf 11 11 3)) (SumTree.node (SumTree.leaf 12 20 1) (SumTree.node (SumTree.leaf 13 21 3) (SumTree.leaf 14 22 3)))) (SumTree.node (SumTree.node (SumTree.leaf 15 19 1) (SumTree.node (SumTree.leaf 16 23 6) (SumTree.leaf 16 25 6))) (SumTree.node (SumTree.leaf 17 22 3) (SumTree.node (SumTree.leaf 17 24 3) (SumTree.leaf 18 21 3)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 18 26 3) (SumTree.leaf 19 15 1)) (SumTree.node (SumTree.leaf 19 19 1) (SumTree.node (SumTree.leaf 20 12 1) (SumTree.leaf 20 20 1)))) (SumTree.node (SumTree.node (SumTree.leaf 21 13 3) (SumTree.leaf 21 18 3)) (SumTree.node (SumTree.leaf 21 21 3) (SumTree.node (SumTree.leaf 21 26 3) (SumTree.leaf 22 14 3))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 17 3) (SumTree.leaf 22 22 3)) (SumTree.node (SumTree.leaf 22 24 3) (SumTree.node (SumTree.leaf 23 16 6) (SumTree.leaf 23 25 6)))) (SumTree.node (SumTree.node (SumTree.leaf 24 17 3) (SumTree.node (SumTree.leaf 24 22 3) (SumTree.leaf 25 16 6))) (SumTree.node (SumTree.leaf 25 23 6) (SumTree.node (SumTree.leaf 26 18 3) (SumTree.leaf 26 21 3)))))))
private theorem sparseM_eq_20 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 43 k))) = treeToList sparseTree20 := rfl
private def sparseTree21 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.leaf 2 11 1)) (SumTree.node (SumTree.leaf 4 8 1) (SumTree.leaf 4 11 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 9 1) (SumTree.leaf 5 10 2)) (SumTree.node (SumTree.leaf 8 2 1) (SumTree.node (SumTree.leaf 8 10 1) (SumTree.leaf 9 2 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 11 1) (SumTree.leaf 10 4 2)) (SumTree.node (SumTree.leaf 10 5 1) (SumTree.node (SumTree.leaf 10 9 1) (SumTree.leaf 10 10 2)))) (SumTree.node (SumTree.node (SumTree.leaf 11 4 1) (SumTree.leaf 11 5 2)) (SumTree.node (SumTree.leaf 11 8 1) (SumTree.node (SumTree.leaf 11 11 2) (SumTree.leaf 12 21 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 23 2) (SumTree.leaf 13 24 1)) (SumTree.node (SumTree.leaf 14 25 2) (SumTree.node (SumTree.leaf 14 26 1) (SumTree.leaf 15 22 1)))) (SumTree.node (SumTree.node (SumTree.leaf 16 21 2) (SumTree.leaf 16 22 2)) (SumTree.node (SumTree.leaf 16 23 2) (SumTree.node (SumTree.leaf 16 24 2) (SumTree.leaf 16 25 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 26 2) (SumTree.leaf 17 19 1)) (SumTree.node (SumTree.leaf 17 21 1) (SumTree.node (SumTree.leaf 17 22 2) (SumTree.leaf 17 23 2)))) (SumTree.node (SumTree.node (SumTree.leaf 18 20 1) (SumTree.leaf 18 21 2)) (SumTree.node (SumTree.leaf 18 22 1) (SumTree.node (SumTree.leaf 18 25 2) (SumTree.leaf 19 14 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 22 1) (SumTree.leaf 20 13 1)) (SumTree.node (SumTree.leaf 20 21 1) (SumTree.leaf 21 12 1))) (SumTree.node (SumTree.node (SumTree.leaf 21 13 2) (SumTree.leaf 21 16 2)) (SumTree.node (SumTree.leaf 21 17 1) (SumTree.node (SumTree.leaf 21 22 1) (SumTree.leaf 21 23 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 24 1) (SumTree.leaf 21 25 2)) (SumTree.node (SumTree.leaf 22 14 2) (SumTree.node (SumTree.leaf 22 15 1) (SumTree.leaf 22 16 2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 18 1) (SumTree.leaf 22 21 1)) (SumTree.node (SumTree.leaf 22 23 2) (SumTree.node (SumTree.leaf 22 25 2) (SumTree.leaf 22 26 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 16 2) (SumTree.leaf 23 17 2)) (SumTree.node (SumTree.leaf 23 18 2) (SumTree.node (SumTree.leaf 23 22 2) (SumTree.leaf 23 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 26 2) (SumTree.leaf 24 16 2)) (SumTree.node (SumTree.leaf 24 18 1) (SumTree.node (SumTree.leaf 24 19 1) (SumTree.leaf 24 22 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 16 2) (SumTree.leaf 25 17 2)) (SumTree.node (SumTree.leaf 25 18 2) (SumTree.node (SumTree.leaf 25 21 2) (SumTree.leaf 25 23 2)))) (SumTree.node (SumTree.node (SumTree.leaf 25 24 2) (SumTree.leaf 26 16 2)) (SumTree.node (SumTree.leaf 26 17 1) (SumTree.node (SumTree.leaf 26 20 1) (SumTree.leaf 26 21 2))))))))
private theorem sparseM_eq_21 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 44 k))) = treeToList sparseTree21 := rfl
private def sparseTree22 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.leaf 2 11 1)) (SumTree.node (SumTree.leaf 4 9 1) (SumTree.leaf 4 10 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 8 1) (SumTree.leaf 5 11 2)) (SumTree.node (SumTree.leaf 8 2 1) (SumTree.node (SumTree.leaf 8 11 1) (SumTree.leaf 9 2 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 10 1) (SumTree.leaf 10 4 1)) (SumTree.node (SumTree.leaf 10 5 2) (SumTree.node (SumTree.leaf 10 8 1) (SumTree.leaf 10 11 2)))) (SumTree.node (SumTree.node (SumTree.leaf 11 4 2) (SumTree.leaf 11 5 1)) (SumTree.node (SumTree.leaf 11 9 1) (SumTree.node (SumTree.leaf 11 10 2) (SumTree.leaf 12 22 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 13 25 2) (SumTree.leaf 13 26 1)) (SumTree.node (SumTree.leaf 14 23 2) (SumTree.node (SumTree.leaf 14 24 1) (SumTree.leaf 15 21 1)))) (SumTree.node (SumTree.node (SumTree.leaf 16 21 2) (SumTree.leaf 16 22 2)) (SumTree.node (SumTree.leaf 16 23 2) (SumTree.node (SumTree.leaf 16 24 2) (SumTree.leaf 16 25 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 26 2) (SumTree.leaf 17 20 1)) (SumTree.node (SumTree.leaf 17 21 2) (SumTree.node (SumTree.leaf 17 22 1) (SumTree.leaf 17 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 18 19 1) (SumTree.leaf 18 21 1)) (SumTree.node (SumTree.leaf 18 22 2) (SumTree.node (SumTree.leaf 18 23 2) (SumTree.leaf 19 13 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 21 1) (SumTree.leaf 20 14 1)) (SumTree.node (SumTree.leaf 20 22 1) (SumTree.leaf 21 14 2))) (SumTree.node (SumTree.node (SumTree.leaf 21 15 1) (SumTree.leaf 21 16 2)) (SumTree.node (SumTree.leaf 21 18 1) (SumTree.node (SumTree.leaf 21 21 1) (SumTree.leaf 21 23 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 25 2) (SumTree.leaf 21 26 1)) (SumTree.node (SumTree.leaf 22 12 1) (SumTree.node (SumTree.leaf 22 13 2) (SumTree.leaf 22 16 2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 17 1) (SumTree.leaf 22 22 1)) (SumTree.node (SumTree.leaf 22 23 2) (SumTree.node (SumTree.leaf 22 24 1) (SumTree.leaf 22 25 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 16 2) (SumTree.leaf 23 17 2)) (SumTree.node (SumTree.leaf 23 18 2) (SumTree.node (SumTree.leaf 23 21 2) (SumTree.leaf 23 23 2)))) (SumTree.node (SumTree.node (SumTree.leaf 23 24 2) (SumTree.leaf 24 16 2)) (SumTree.node (SumTree.leaf 24 17 1) (SumTree.node (SumTree.leaf 24 20 1) (SumTree.leaf 24 21 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 16 2) (SumTree.leaf 25 17 2)) (SumTree.node (SumTree.leaf 25 18 2) (SumTree.node (SumTree.leaf 25 22 2) (SumTree.leaf 25 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 25 26 2) (SumTree.leaf 26 16 2)) (SumTree.node (SumTree.leaf 26 18 1) (SumTree.node (SumTree.leaf 26 19 1) (SumTree.leaf 26 22 2))))))))
private theorem sparseM_eq_22 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 47 k))) = treeToList sparseTree22 := rfl
private def sparseTree23 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.node (SumTree.leaf 2 11 1) (SumTree.leaf 4 9 1))) (SumTree.node (SumTree.leaf 4 10 1) (SumTree.node (SumTree.leaf 4 11 1) (SumTree.leaf 5 8 1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 10 1) (SumTree.node (SumTree.leaf 5 11 1) (SumTree.leaf 8 5 1))) (SumTree.node (SumTree.leaf 8 11 1) (SumTree.node (SumTree.leaf 9 4 1) (SumTree.leaf 9 10 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 2 1) (SumTree.node (SumTree.leaf 10 4 1) (SumTree.leaf 10 5 1))) (SumTree.node (SumTree.leaf 10 9 1) (SumTree.node (SumTree.leaf 10 10 1) (SumTree.leaf 10 11 1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 2 1) (SumTree.node (SumTree.leaf 11 4 1) (SumTree.leaf 11 5 1))) (SumTree.node (SumTree.leaf 11 8 1) (SumTree.node (SumTree.leaf 11 10 1) (SumTree.leaf 11 11 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 23 1) (SumTree.node (SumTree.leaf 13 21 1) (SumTree.leaf 13 23 1))) (SumTree.node (SumTree.leaf 13 24 1) (SumTree.node (SumTree.leaf 14 22 1) (SumTree.leaf 14 25 1)))) (SumTree.node (SumTree.node (SumTree.leaf 14 26 1) (SumTree.node (SumTree.leaf 15 25 1) (SumTree.leaf 16 19 1))) (SumTree.node (SumTree.leaf 16 20 1) (SumTree.node (SumTree.leaf 16 21 2) (SumTree.leaf 16 22 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 23 2) (SumTree.node (SumTree.leaf 16 24 1) (SumTree.leaf 16 25 2))) (SumTree.node (SumTree.leaf 16 26 1) (SumTree.node (SumTree.leaf 17 21 2) (SumTree.leaf 17 22 1)))) (SumTree.node (SumTree.node (SumTree.leaf 17 24 1) (SumTree.node (SumTree.leaf 17 25 2) (SumTree.leaf 18 21 1))) (SumTree.node (SumTree.node (SumTree.leaf 18 22 2) (SumTree.leaf 18 23 2)) (SumTree.node (SumTree.leaf 18 26 1) (SumTree.leaf 19 16 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 23 1) (SumTree.node (SumTree.leaf 20 16 1) (SumTree.leaf 20 25 1))) (SumTree.node (SumTree.leaf 21 13 1) (SumTree.node (SumTree.leaf 21 16 2) (SumTree.leaf 21 17 2)))) (SumTree.node (SumTree.node (SumTree.leaf 21 18 1) (SumTree.node (SumTree.leaf 21 21 1) (SumTree.leaf 21 22 2))) (SumTree.node (SumTree.leaf 21 25 2) (SumTree.node (SumTree.leaf 21 26 1) (SumTree.leaf 22 14 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 16 2) (SumTree.node (SumTree.leaf 22 17 1) (SumTree.leaf 22 18 2))) (SumTree.node (SumTree.leaf 22 21 2) (SumTree.node (SumTree.leaf 22 22 1) (SumTree.leaf 22 23 2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 24 1) (SumTree.node (SumTree.leaf 23 12 1) (SumTree.leaf 23 13 1))) (SumTree.node (SumTree.leaf 23 16 2) (SumTree.node (SumTree.leaf 23 18 2) (SumTree.leaf 23 19 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 22 2) (SumTree.node (SumTree.leaf 23 23 1) (SumTree.leaf 23 24 1))) (SumTree.node (SumTree.leaf 23 25 1) (SumTree.node (SumTree.leaf 24 13 1) (SumTree.leaf 24 16 1)))) (SumTree.node (SumTree.node (SumTree.leaf 24 17 1) (SumTree.node (SumTree.leaf 24 22 1) (SumTree.leaf 24 23 1))) (SumTree.node (SumTree.leaf 24 26 1) (SumTree.node (SumTree.leaf 25 14 1) (SumTree.leaf 25 15 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 16 2) (SumTree.node (SumTree.leaf 25 17 2) (SumTree.leaf 25 20 1))) (SumTree.node (SumTree.leaf 25 21 2) (SumTree.node (SumTree.leaf 25 23 1) (SumTree.leaf 25 25 1)))) (SumTree.node (SumTree.node (SumTree.leaf 25 26 1) (SumTree.node (SumTree.leaf 26 14 1) (SumTree.leaf 26 16 1))) (SumTree.node (SumTree.node (SumTree.leaf 26 18 1) (SumTree.leaf 26 21 1)) (SumTree.node (SumTree.leaf 26 24 1) (SumTree.leaf 26 25 1))))))))
private theorem sparseM_eq_23 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 52 k))) = treeToList sparseTree23 := rfl
private def sparseTree24 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.leaf 2 11 1)) (SumTree.node (SumTree.leaf 4 8 1) (SumTree.leaf 4 10 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 9 1) (SumTree.leaf 5 11 2)) (SumTree.node (SumTree.leaf 8 4 1) (SumTree.node (SumTree.leaf 8 8 1) (SumTree.leaf 9 5 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 9 1) (SumTree.leaf 10 2 1)) (SumTree.node (SumTree.leaf 10 4 2) (SumTree.leaf 10 10 2))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 1) (SumTree.leaf 11 2 1)) (SumTree.node (SumTree.leaf 11 5 2) (SumTree.node (SumTree.leaf 11 10 1) (SumTree.leaf 11 11 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 24 1) (SumTree.leaf 13 21 1)) (SumTree.node (SumTree.leaf 13 23 2) (SumTree.leaf 14 22 1))) (SumTree.node (SumTree.node (SumTree.leaf 14 25 2) (SumTree.leaf 15 26 1)) (SumTree.node (SumTree.leaf 16 21 4) (SumTree.node (SumTree.leaf 16 22 4) (SumTree.leaf 16 23 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 25 2) (SumTree.leaf 17 20 1)) (SumTree.node (SumTree.leaf 17 22 1) (SumTree.node (SumTree.leaf 17 23 2) (SumTree.leaf 17 26 2)))) (SumTree.node (SumTree.node (SumTree.leaf 18 19 1) (SumTree.leaf 18 21 1)) (SumTree.node (SumTree.leaf 18 24 2) (SumTree.node (SumTree.leaf 18 25 2) (SumTree.leaf 19 18 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 21 1) (SumTree.leaf 20 17 1)) (SumTree.node (SumTree.leaf 20 22 1) (SumTree.leaf 21 13 1))) (SumTree.node (SumTree.node (SumTree.leaf 21 16 4) (SumTree.leaf 21 18 1)) (SumTree.node (SumTree.leaf 21 19 1) (SumTree.node (SumTree.leaf 21 21 1) (SumTree.leaf 21 22 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 25 2) (SumTree.leaf 22 14 1)) (SumTree.node (SumTree.leaf 22 16 4) (SumTree.leaf 22 17 1))) (SumTree.node (SumTree.node (SumTree.leaf 22 20 1) (SumTree.leaf 22 21 2)) (SumTree.node (SumTree.leaf 22 22 1) (SumTree.node (SumTree.leaf 22 23 2) (SumTree.leaf 23 13 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 16 2) (SumTree.leaf 23 17 2)) (SumTree.node (SumTree.leaf 23 22 2) (SumTree.leaf 23 23 2))) (SumTree.node (SumTree.node (SumTree.leaf 23 26 2) (SumTree.leaf 24 12 1)) (SumTree.node (SumTree.leaf 24 18 2) (SumTree.node (SumTree.leaf 24 24 1) (SumTree.leaf 24 25 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 14 2) (SumTree.leaf 25 16 2)) (SumTree.node (SumTree.leaf 25 18 2) (SumTree.node (SumTree.leaf 25 21 2) (SumTree.leaf 25 24 2)))) (SumTree.node (SumTree.node (SumTree.leaf 25 25 2) (SumTree.leaf 26 15 1)) (SumTree.node (SumTree.leaf 26 17 2) (SumTree.node (SumTree.leaf 26 23 2) (SumTree.leaf 26 26 1))))))))
private theorem sparseM_eq_24 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 56 k))) = treeToList sparseTree24 := rfl
private def sparseTree25 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.node (SumTree.leaf 2 11 1) (SumTree.leaf 4 8 1))) (SumTree.node (SumTree.leaf 4 10 1) (SumTree.node (SumTree.leaf 4 11 1) (SumTree.leaf 5 9 1)))) (SumTree.node (SumTree.node (SumTree.leaf 5 10 1) (SumTree.node (SumTree.leaf 5 11 1) (SumTree.leaf 8 4 1))) (SumTree.node (SumTree.leaf 8 10 1) (SumTree.node (SumTree.leaf 9 5 1) (SumTree.leaf 9 11 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 10 2 1) (SumTree.node (SumTree.leaf 10 4 1) (SumTree.leaf 10 5 1))) (SumTree.node (SumTree.leaf 10 8 1) (SumTree.node (SumTree.leaf 10 10 1) (SumTree.leaf 10 11 1)))) (SumTree.node (SumTree.node (SumTree.leaf 11 2 1) (SumTree.node (SumTree.leaf 11 4 1) (SumTree.leaf 11 5 1))) (SumTree.node (SumTree.leaf 11 9 1) (SumTree.node (SumTree.leaf 11 10 1) (SumTree.leaf 11 11 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 25 1) (SumTree.node (SumTree.leaf 13 22 1) (SumTree.leaf 13 25 1))) (SumTree.node (SumTree.leaf 13 26 1) (SumTree.node (SumTree.leaf 14 21 1) (SumTree.leaf 14 23 1)))) (SumTree.node (SumTree.node (SumTree.leaf 14 24 1) (SumTree.node (SumTree.leaf 15 23 1) (SumTree.leaf 16 19 1))) (SumTree.node (SumTree.leaf 16 20 1) (SumTree.node (SumTree.leaf 16 21 2) (SumTree.leaf 16 22 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 23 2) (SumTree.node (SumTree.leaf 16 24 1) (SumTree.leaf 16 25 2))) (SumTree.node (SumTree.leaf 16 26 1) (SumTree.node (SumTree.leaf 17 21 1) (SumTree.leaf 17 22 2)))) (SumTree.node (SumTree.node (SumTree.leaf 17 23 2) (SumTree.node (SumTree.leaf 17 26 1) (SumTree.leaf 18 21 2))) (SumTree.node (SumTree.node (SumTree.leaf 18 22 1) (SumTree.leaf 18 24 1)) (SumTree.node (SumTree.leaf 18 25 2) (SumTree.leaf 19 16 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 25 1) (SumTree.node (SumTree.leaf 20 16 1) (SumTree.leaf 20 23 1))) (SumTree.node (SumTree.leaf 21 14 1) (SumTree.node (SumTree.leaf 21 16 2) (SumTree.leaf 21 17 1)))) (SumTree.node (SumTree.node (SumTree.leaf 21 18 2) (SumTree.node (SumTree.leaf 21 21 2) (SumTree.leaf 21 22 1))) (SumTree.node (SumTree.leaf 21 23 2) (SumTree.node (SumTree.leaf 21 24 1) (SumTree.leaf 22 13 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 22 16 2) (SumTree.node (SumTree.leaf 22 17 2) (SumTree.leaf 22 18 1))) (SumTree.node (SumTree.leaf 22 21 1) (SumTree.node (SumTree.leaf 22 22 2) (SumTree.leaf 22 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 22 26 1) (SumTree.node (SumTree.leaf 23 14 1) (SumTree.leaf 23 15 1))) (SumTree.node (SumTree.leaf 23 16 2) (SumTree.node (SumTree.leaf 23 17 2) (SumTree.leaf 23 20 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 21 2) (SumTree.node (SumTree.leaf 23 23 1) (SumTree.leaf 23 25 1))) (SumTree.node (SumTree.leaf 23 26 1) (SumTree.node (SumTree.leaf 24 14 1) (SumTree.leaf 24 16 1)))) (SumTree.node (SumTree.node (SumTree.leaf 24 18 1) (SumTree.node (SumTree.leaf 24 21 1) (SumTree.leaf 24 24 1))) (SumTree.node (SumTree.leaf 24 25 1) (SumTree.node (SumTree.leaf 25 12 1) (SumTree.leaf 25 13 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 16 2) (SumTree.node (SumTree.leaf 25 18 2) (SumTree.leaf 25 19 1))) (SumTree.node (SumTree.leaf 25 22 2) (SumTree.node (SumTree.leaf 25 23 1) (SumTree.leaf 25 24 1)))) (SumTree.node (SumTree.node (SumTree.leaf 25 25 1) (SumTree.node (SumTree.leaf 26 13 1) (SumTree.leaf 26 16 1))) (SumTree.node (SumTree.node (SumTree.leaf 26 17 1) (SumTree.leaf 26 22 1)) (SumTree.node (SumTree.leaf 26 23 1) (SumTree.leaf 26 26 1))))))))
private theorem sparseM_eq_25 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 57 k))) = treeToList sparseTree25 := rfl
private def sparseTree26 : SumTree := (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 2 10 1) (SumTree.leaf 2 11 1)) (SumTree.node (SumTree.leaf 4 9 1) (SumTree.leaf 4 11 2))) (SumTree.node (SumTree.node (SumTree.leaf 5 8 1) (SumTree.leaf 5 10 2)) (SumTree.node (SumTree.leaf 8 5 1) (SumTree.node (SumTree.leaf 8 9 1) (SumTree.leaf 9 4 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 9 8 1) (SumTree.leaf 10 2 1)) (SumTree.node (SumTree.leaf 10 5 2) (SumTree.leaf 10 10 1))) (SumTree.node (SumTree.node (SumTree.leaf 10 11 2) (SumTree.leaf 11 2 1)) (SumTree.node (SumTree.leaf 11 4 2) (SumTree.node (SumTree.leaf 11 10 2) (SumTree.leaf 11 11 1)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 12 26 1) (SumTree.leaf 13 22 1)) (SumTree.node (SumTree.leaf 13 25 2) (SumTree.leaf 14 21 1))) (SumTree.node (SumTree.node (SumTree.leaf 14 23 2) (SumTree.leaf 15 24 1)) (SumTree.node (SumTree.leaf 16 21 4) (SumTree.node (SumTree.leaf 16 22 4) (SumTree.leaf 16 23 2))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 16 25 2) (SumTree.leaf 17 19 1)) (SumTree.node (SumTree.leaf 17 21 1) (SumTree.node (SumTree.leaf 17 24 2) (SumTree.leaf 17 25 2)))) (SumTree.node (SumTree.node (SumTree.leaf 18 20 1) (SumTree.leaf 18 22 1)) (SumTree.node (SumTree.leaf 18 23 2) (SumTree.node (SumTree.leaf 18 26 2) (SumTree.leaf 19 17 1))))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 19 22 1) (SumTree.leaf 20 18 1)) (SumTree.node (SumTree.leaf 20 21 1) (SumTree.leaf 21 14 1))) (SumTree.node (SumTree.node (SumTree.leaf 21 16 4) (SumTree.leaf 21 17 1)) (SumTree.node (SumTree.leaf 21 20 1) (SumTree.node (SumTree.leaf 21 21 2) (SumTree.leaf 21 22 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 21 23 2) (SumTree.leaf 22 13 1)) (SumTree.node (SumTree.leaf 22 16 4) (SumTree.leaf 22 18 1))) (SumTree.node (SumTree.node (SumTree.leaf 22 19 1) (SumTree.leaf 22 21 1)) (SumTree.node (SumTree.leaf 22 22 2) (SumTree.node (SumTree.leaf 22 25 2) (SumTree.leaf 23 14 2)))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 23 16 2) (SumTree.leaf 23 18 2)) (SumTree.node (SumTree.leaf 23 21 2) (SumTree.leaf 23 24 2))) (SumTree.node (SumTree.node (SumTree.leaf 23 25 2) (SumTree.leaf 24 15 1)) (SumTree.node (SumTree.leaf 24 17 2) (SumTree.node (SumTree.leaf 24 23 2) (SumTree.leaf 24 26 1))))) (SumTree.node (SumTree.node (SumTree.node (SumTree.leaf 25 13 2) (SumTree.leaf 25 16 2)) (SumTree.node (SumTree.leaf 25 17 2) (SumTree.node (SumTree.leaf 25 22 2) (SumTree.leaf 25 23 2)))) (SumTree.node (SumTree.node (SumTree.leaf 25 26 2) (SumTree.leaf 26 12 1)) (SumTree.node (SumTree.leaf 26 18 2) (SumTree.node (SumTree.leaf 26 24 1) (SumTree.leaf 26 25 2))))))))
private theorem sparseM_eq_26 : countPairs ((List.range 120).map (fun k => (symOidNat 2 k, symOidNat 59 k))) = treeToList sparseTree26 := rfl
private def sparseTreeOf (o : Nat) : SumTree := (cond (Nat.ble 13 o) (cond (Nat.ble 20 o) (cond (Nat.ble 23 o) (cond (Nat.ble 25 o) (cond (Nat.ble 26 o) sparseTree26 sparseTree25) (cond (Nat.ble 24 o) sparseTree24 sparseTree23)) (cond (Nat.ble 21 o) (cond (Nat.ble 22 o) sparseTree22 sparseTree21) sparseTree20)) (cond (Nat.ble 16 o) (cond (Nat.ble 18 o) (cond (Nat.ble 19 o) sparseTree19 sparseTree18) (cond (Nat.ble 17 o) sparseTree17 sparseTree16)) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) sparseTree15 sparseTree14) sparseTree13))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) sparseTree12 sparseTree11) (cond (Nat.ble 10 o) sparseTree10 sparseTree9)) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) sparseTree8 sparseTree7) sparseTree6)) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) sparseTree5 sparseTree4) sparseTree3) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) sparseTree2 sparseTree1) sparseTree0))))
private theorem sparseM_eq (o : Fin 27) :
    countPairs ((List.range 120).map (fun k => (symOidNat (orbRepNat o.val).1 k, symOidNat (orbRepNat o.val).2 k))) = treeToList (sparseTreeOf o.val) := by
  rcases o with ⟨ov, hov⟩
  match ov, hov with
  | 0, _ => exact sparseM_eq_0
  | 1, _ => exact sparseM_eq_1
  | 2, _ => exact sparseM_eq_2
  | 3, _ => exact sparseM_eq_3
  | 4, _ => exact sparseM_eq_4
  | 5, _ => exact sparseM_eq_5
  | 6, _ => exact sparseM_eq_6
  | 7, _ => exact sparseM_eq_7
  | 8, _ => exact sparseM_eq_8
  | 9, _ => exact sparseM_eq_9
  | 10, _ => exact sparseM_eq_10
  | 11, _ => exact sparseM_eq_11
  | 12, _ => exact sparseM_eq_12
  | 13, _ => exact sparseM_eq_13
  | 14, _ => exact sparseM_eq_14
  | 15, _ => exact sparseM_eq_15
  | 16, _ => exact sparseM_eq_16
  | 17, _ => exact sparseM_eq_17
  | 18, _ => exact sparseM_eq_18
  | 19, _ => exact sparseM_eq_19
  | 20, _ => exact sparseM_eq_20
  | 21, _ => exact sparseM_eq_21
  | 22, _ => exact sparseM_eq_22
  | 23, _ => exact sparseM_eq_23
  | 24, _ => exact sparseM_eq_24
  | 25, _ => exact sparseM_eq_25
  | 26, _ => exact sparseM_eq_26
  | _ + 27, h => omega
private theorem mulO_eq_evalTree (o : Fin 27) (vA vB : Vec27) :
    v2fn (mul27V vA vB) o.val = evalTree (fun p q => v2fn vA p * v2fn vB q) (sparseTreeOf o.val) := by
  rcases o with ⟨ov, hov⟩
  match ov, hov with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl
  | 3, _ => rfl
  | 4, _ => rfl
  | 5, _ => rfl
  | 6, _ => rfl
  | 7, _ => rfl
  | 8, _ => rfl
  | 9, _ => rfl
  | 10, _ => rfl
  | 11, _ => rfl
  | 12, _ => rfl
  | 13, _ => rfl
  | 14, _ => rfl
  | 15, _ => rfl
  | 16, _ => rfl
  | 17, _ => rfl
  | 18, _ => rfl
  | 19, _ => rfl
  | 20, _ => rfl
  | 21, _ => rfl
  | 22, _ => rfl
  | 23, _ => rfl
  | 24, _ => rfl
  | 25, _ => rfl
  | 26, _ => rfl
  | _ + 27, h => omega

private def insFin (x : Fin 120) : List (Fin 120) → List (Fin 120)
  | [] => [x] | y :: ys => cond (Nat.ble x.val y.val) (x :: y :: ys) (y :: insFin x ys)
private def sortFin : List (Fin 120) → List (Fin 120) | [] => [] | x :: xs => insFin x (sortFin xs)
private def sumList (l : List (Fin 120)) (f : Fin 120 → Int) : Int := l.foldl (fun acc k => acc + f k) 0
private theorem sumList_cons (x : Fin 120) (l : List (Fin 120)) (f : Fin 120 → Int) :
    sumList (x :: l) f = f x + sumList l f := by
  unfold sumList; simp only [List.foldl_cons, Int.zero_add]; exact foldl_add_shift l f (f x)
private theorem sumList_insFin (x : Fin 120) (l : List (Fin 120)) (f : Fin 120 → Int) :
    sumList (insFin x l) f = f x + sumList l f := by
  induction l with | nil => simp [insFin, sumList] | cons y ys ih =>
    unfold insFin; cases Nat.ble x.val y.val <;> simp only [Bool.cond_true, Bool.cond_false]
    · rw [sumList_cons, ih, sumList_cons]; omega
    · rw [sumList_cons, sumList_cons]
private theorem sumList_sortFin (l : List (Fin 120)) (f : Fin 120 → Int) : sumList (sortFin l) f = sumList l f := by
  induction l with | nil => simp [sortFin, sumList] | cons x xs ih => rw [sortFin, sumList_insFin, ih, sumList_cons]
private theorem sumList_map (l : List (Fin 120)) (p : Fin 120 → Fin 120) (f : Fin 120 → Int) :
    sumList (l.map p) f = sumList l (fun k => f (p k)) := by
  induction l with | nil => simp [sumList] | cons x xs ih => simp only [List.map_cons]; rw [sumList_cons, ih, sumList_cons]
private def insNat (x : Nat) : List Nat → List Nat
  | [] => [x] | y :: ys => cond (Nat.ble x y) (x :: y :: ys) (y :: insNat x ys)
private def sortNat : List Nat → List Nat | [] => [] | x :: xs => insNat x (sortNat xs)
private theorem map_val_insFin (x : Fin 120) (l : List (Fin 120)) : (insFin x l).map Fin.val = insNat x.val (l.map Fin.val) := by
  induction l with | nil => rfl | cons y ys ih => unfold insFin insNat; cases h : Nat.ble x.val y.val <;> simp [h, ih]
private theorem map_val_sortFin (l : List (Fin 120)) : (sortFin l).map Fin.val = sortNat (l.map Fin.val) := by
  induction l with | nil => rfl | cons x xs ih => simp [sortFin, sortNat, map_val_insFin, ih]
private theorem list_eq_of_map_val {l1 l2 : List (Fin 120)} (h : l1.map Fin.val = l2.map Fin.val) : l1 = l2 := by
  induction l1 generalizing l2 with
  | nil => cases l2 with | nil => rfl | cons _ _ => simp at h
  | cons a t1 ih => cases l2 with | nil => simp at h | cons b t2 =>
    simp only [List.map_cons, List.cons.injEq] at h; rw [Fin.ext h.1, ih h.2]
private theorem sortNat_genP_chk : allNat 4 (fun g => sortNat ((List.range 120).map (genPNat g)) == List.range 120) = true := rfl
private theorem finRange_map_val : (List.finRange 120).map Fin.val = List.range 120 := rfl
private theorem sortFin_map_genP (g : Fin 4) : sortFin ((List.finRange 120).map (genP g)) = List.finRange 120 := by
  apply list_eq_of_map_val; rw [map_val_sortFin, finRange_map_val, List.map_map]
  have hm : ((List.finRange 120).map (Fin.val ∘ genP g)) = ((List.finRange 120).map Fin.val).map (genPNat g.val) := by rw [List.map_map]; rfl
  rw [hm, finRange_map_val]; exact beq_iff_eq.mp (allNat_true sortNat_genP_chk g.val g.isLt)
theorem sumFin120_genP (g : Fin 4) (f : Fin 120 → Int) : sumFin120 (fun k => f (genP g k)) = sumFin120 f := by
  change sumList (List.finRange 120) (fun k => f (genP g k)) = sumList (List.finRange 120) f
  rw [← sumList_map, ← sumList_sortFin, sortFin_map_genP]
theorem matMul120_wf4_inv (vA vB : Nat → Int) (g : Fin 4) (r c : Fin 120) :
    matMul120 (matOf27 vA) (matOf27 vB) (genP g r) (genP g c) = matMul120 (matOf27 vA) (matOf27 vB) r c := by
  unfold matMul120 matOf27
  rw [← sumFin120_genP g (fun k => vA (symOidNat (genP g r).val k.val) * vB (symOidNat k.val (genP g c).val))]
  apply sumFin120_ext; intro k; rw [symOid_wf4_inv g r k, symOid_wf4_inv g k c]
theorem symOid_applyWord (wd : List (Fin 4)) (r c : Fin 120) :
    symOidNat (applyWord wd r).val (applyWord wd c).val = symOidNat r.val c.val := by
  induction wd generalizing r c with
  | nil => rfl
  | cons g tl ih => simp only [applyWord]; rw [ih (genP g r) (genP g c), symOid_wf4_inv]
theorem matMul120_applyWord (vA vB : Nat → Int) (wd : List (Fin 4)) (r c : Fin 120) :
    matMul120 (matOf27 vA) (matOf27 vB) (applyWord wd r) (applyWord wd c) = matMul120 (matOf27 vA) (matOf27 vB) r c := by
  induction wd generalizing r c with
  | nil => rfl
  | cons g tl ih => simp only [applyWord]; rw [ih (genP g r) (genP g c), matMul120_wf4_inv]
theorem matMul120_transpose_27 (vA vB : Nat → Int) (r c : Fin 120) :
    matMul120 (matOf27 vA) (matOf27 vB) c r = matMul120 (matOf27 vB) (matOf27 vA) r c := by
  unfold matMul120 matOf27; apply sumFin120_ext; intro k
  rw [symOid_symm c k, symOid_symm k r, Int.mul_comm]
theorem mul27V_eq_matMul120_rep (vA vB : Vec27) (o : Fin 27) :
    v2fn (mul27V vA vB) o.val = matMul120 (matOf27 (v2fn vA)) (matOf27 (v2fn vB)) (orbRep o).1 (orbRep o).2 := by
  rw [mulO_eq_evalTree o vA vB, evalTree_eq_sumMultL, ← sparseM_eq o, sumMultL_countPairs, sumPairL_map_range]
  unfold matMul120 matOf27; apply sumFin120_ext; intro k
  have hsym := symOid_symm (orbRep o).2 k; unfold orbRep at hsym ⊢; dsimp only at hsym ⊢; rw [hsym]

-- THEOREM 1: D_4 complex, B_120 module, 4-poly O(4) orbit classification & W(F_4) action
theorem thm01_d4_complex_and_b120_module :
    posRootsList.length = 12 ∧ k4List.length = 24 ∧ petrieCycles.length = 72 ∧
    b120List.length = 120 ∧ checkB120MatchesDerived = true ∧
    (∀ g : Fin 4, ∀ k : Fin 120, applyGenB120 g.val (b120Elem k.val) = some (b120Elem (genP g k).val)) ∧
    (∀ r c : Fin 120, symOidNat r.val c.val = symOidNat c.val r.val) ∧
    (∀ g : Fin 4, ∀ r c : Fin 120, symOidNat (genP g r).val (genP g c).val = symOidNat r.val c.val) := by
  exact ⟨rfl, by decide, by decide, rfl, rfl, genP_matches_action, symOid_symm, symOid_wf4_inv⟩

-- THEOREM 2: Full 120 x 120 W(F_4) Commutant Bridge (via 2-stage 360-word transitivity)
theorem thm02_wf4_commutant_full_120x120_bridge
    (vA vB vC : Vec27) (s : Int)
    (hAB : mul27V vA vB = scale27V s vC)
    (hBA : mul27V vB vA = scale27V s vC) :
    ∀ r c : Fin 120, matMul120 (matOf27 (v2fn vA)) (matOf27 (v2fn vB)) r c = s * matOf27 (v2fn vC) r c := by
  have hscale : ∀ o : Nat, v2fn (scale27V s vC) o = s * v2fn vC o := by
    intro o; unfold v2fn scale27V; simp only [int_mul_eq, cond_scale2]
  have hbase : ∀ (b : Fin 120) (hb : b = ⟨0, by decide⟩ ∨ b = ⟨2, by decide⟩) (c : Fin 120),
      matMul120 (matOf27 (v2fn vA)) (matOf27 (v2fn vB)) b c = s * matOf27 (v2fn vC) b c := by
    intro b hb c
    have hoLt := symOidNat_lt b c; let oFin : Fin 27 := ⟨symOidNat b.val c.val, hoLt⟩
    rcases hb with rfl | rfl
    · have h2 := all120_true stage2_in_chk c.val c.isLt
      cases hfl : (w2In c.val).2
      · simp only [hfl, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h2
        have hr' : applyWord (w2In c.val).1 ⟨0, by decide⟩ = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hc' : applyWord (w2In c.val).1 c = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (w2In c.val).1 ⟨0, by decide⟩ c, hr', hc', ← mul27V_eq_matMul120_rep vA vB oFin, hAB, hscale]; rfl
      · simp only [hfl, ite_true, Bool.and_eq_true, beq_iff_eq] at h2
        have hc' : applyWord (w2In c.val).1 c = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hr' : applyWord (w2In c.val).1 ⟨0, by decide⟩ = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (w2In c.val).1 ⟨0, by decide⟩ c, ← matMul120_transpose_27 (v2fn vB) (v2fn vA), hc', hr', ← mul27V_eq_matMul120_rep vB vA oFin, hBA, hscale]; rfl
    · have h2 := all120_true stage2_out_chk c.val c.isLt
      cases hfl : (w2Out c.val).2
      · simp only [hfl, Bool.false_eq_true, ite_false, Bool.and_eq_true, beq_iff_eq] at h2
        have hr' : applyWord (w2Out c.val).1 ⟨2, by decide⟩ = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hc' : applyWord (w2Out c.val).1 c = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (w2Out c.val).1 ⟨2, by decide⟩ c, hr', hc', ← mul27V_eq_matMul120_rep vA vB oFin, hAB, hscale]; rfl
      · simp only [hfl, ite_true, Bool.and_eq_true, beq_iff_eq] at h2
        have hc' : applyWord (w2Out c.val).1 c = (orbRep oFin).1 := Fin.ext (by rw [applyWord_val]; exact h2.1)
        have hr' : applyWord (w2Out c.val).1 ⟨2, by decide⟩ = (orbRep oFin).2 := Fin.ext (by rw [applyWord_val]; exact h2.2)
        rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (w2Out c.val).1 ⟨2, by decide⟩ c, ← matMul120_transpose_27 (v2fn vB) (v2fn vA), hc', hr', ← mul27V_eq_matMul120_rep vB vA oFin, hBA, hscale]; rfl
  intro r c
  rw [← matMul120_applyWord (v2fn vA) (v2fn vB) (word1 r.val) r c]
  rw [hbase (applyWord (word1 r.val) r) (stage1_to_base r) (applyWord (word1 r.val) c)]
  unfold matOf27; rw [symOid_applyWord]

theorem matMul120_sq_eq (T : Vec27) :
    ∀ r c : Fin 120, matMul120 (matOf27 (v2fn T)) (matOf27 (v2fn T)) r c = matOf27 (v2fn (mul27V T T)) r c := by
  have h1 : mul27V T T = scale27V 1 (mul27V T T) := by
    cases mul27V T T; unfold scale27V; simp only [int_mul_one_left]
  have h := thm02_wf4_commutant_full_120x120_bridge T T (mul27V T T) 1 h1 h1
  intro r c; simpa using h r c

theorem quadForm120_ext {M N : Fin 120 → Fin 120 → Int} (h : ∀ r c, M r c = N r c) (x : Fin 120 → Int) :
    quadForm120 M x = quadForm120 N x := by
  unfold quadForm120; apply sumFin120_ext; intro r; congr 1; apply sumFin120_ext; intro c; rw [h r c]
theorem quadForm120_add (M N : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) :
    quadForm120 (fun r c => M r c + N r c) x = quadForm120 M x + quadForm120 N x := by
  unfold quadForm120; rw [← sumFin120_add]; apply sumFin120_ext; intro r
  rw [← Int.mul_add, ← sumFin120_add]; congr 1; apply sumFin120_ext; intro c; exact Int.add_mul (M r c) (N r c) (x c)
theorem quadForm120_scale (s : Int) (M : Fin 120 → Fin 120 → Int) (x : Fin 120 → Int) :
    quadForm120 (fun r c => s * M r c) x = s * quadForm120 M x := by
  unfold quadForm120; rw [← sumFin120_mul_left]; apply sumFin120_ext; intro r
  have h1 : sumFin120 (fun c => s * M r c * x c) = s * sumFin120 (fun c => M r c * x c) := by
    rw [← sumFin120_mul_left]; apply sumFin120_ext; intro c; exact Int.mul_assoc s (M r c) (x c)
  rw [h1, ← Int.mul_assoc, Int.mul_comm (x r) s, Int.mul_assoc]
theorem quadForm120_zero (x : Fin 120 → Int) : quadForm120 (fun _ _ => 0) x = 0 := by
  unfold quadForm120
  have h1 : ∀ r : Fin 120, x r * sumFin120 (fun c => (0 : Int) * x c) = 0 := by
    intro r; have h2 : sumFin120 (fun c => (0 : Int) * x c) = 0 := by
      rw [sumFin120_ext (fun c => Int.zero_mul (x c)), sumFin120_zero]
    rw [h2, Int.mul_zero]
  rw [sumFin120_ext h1, sumFin120_zero]
theorem quadForm120_sq_nonneg (X : Fin 120 → Fin 120 → Int) (hsym : ∀ r c, X r c = X c r) (x : Fin 120 → Int) :
    0 ≤ quadForm120 (matMul120 X X) x := by
  have hrewrite : quadForm120 (matMul120 X X) x =
      sumFin120 (fun k => (sumFin120 (fun r => X k r * x r)) * (sumFin120 (fun c => X k c * x c))) := by
    unfold quadForm120 matMul120
    have hstep1 : ∀ r : Fin 120,
        x r * sumFin120 (fun c => sumFin120 (fun k => X r k * X k c) * x c) =
        sumFin120 (fun k => (X k r * x r) * sumFin120 (fun c => X k c * x c)) := by
      intro r
      have ha : sumFin120 (fun c => sumFin120 (fun k => X r k * X k c) * x c) =
          sumFin120 (fun c => sumFin120 (fun k => (X r k * X k c) * x c)) := by
        apply sumFin120_ext; intro c; rw [Int.mul_comm, ← sumFin120_mul_left]
        apply sumFin120_ext; intro k; rw [Int.mul_comm]
      rw [ha, sumFin120_swap, ← sumFin120_mul_left]; apply sumFin120_ext; intro k
      have hb : sumFin120 (fun c => X r k * X k c * x c) = X r k * sumFin120 (fun c => X k c * x c) := by
        rw [← sumFin120_mul_left]; apply sumFin120_ext; intro c; exact Int.mul_assoc _ _ _
      rw [hb, hsym r k, ← Int.mul_assoc, Int.mul_comm (x r) (X k r)]
    rw [sumFin120_ext hstep1, sumFin120_swap]; apply sumFin120_ext; intro k
    rw [Int.mul_comm, ← sumFin120_mul_left]; apply sumFin120_ext; intro r; rw [Int.mul_comm]
  rw [hrewrite]; apply sumFin120_nonneg; intro k; exact int_mul_self_nonneg _
theorem quadForm120_sq_27_nonneg (T : Vec27) (x : Fin 120 → Int) :
    0 ≤ quadForm120 (matOf27 (v2fn (mul27V T T))) x := by
  rw [← quadForm120_ext (matMul120_sq_eq T) x]
  exact quadForm120_sq_nonneg (matOf27 (v2fn T)) (fun r c => by unfold matOf27; rw [symOid_symm]) x
theorem int_nonneg_of_pos_mul {c y : Int} (hc : 0 < c) (hcy : 0 ≤ c * y) : 0 ≤ y := by
  by_cases hy : 0 ≤ y; · exact hy
  · have hneg : y ≤ -1 := by omega
    have hprod : c * y ≤ c * (-1) := Int.mul_le_mul_of_nonneg_left hneg (by omega); omega
private theorem v2fn_scale27V (s : Int) (v : Vec27) (o : Nat) : v2fn (scale27V s v) o = s * v2fn v o := by
  unfold v2fn scale27V; simp only [int_mul_eq, cond_scale2]
private theorem v2fn_add27V (a b : Vec27) (o : Nat) : v2fn (add27V a b) o = v2fn a o + v2fn b o := by
  unfold v2fn add27V; simp only [int_add_eq, cond_add2]
private theorem v2fn_zero27V (o : Nat) : v2fn zero27V o = 0 := by
  unfold v2fn zero27V; simp only [cond_zero]
theorem psd_of_sq1 (H T1 : Vec27) (k0 k1 : Int) (hk0 : 0 < k0) (hk1 : 0 ≤ k1)
    (h : scale27V k0 H = scale27V k1 (mul27V T1 T1)) (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn H)) x := by
  apply int_nonneg_of_pos_mul hk0; rw [← quadForm120_scale k0 (matOf27 (v2fn H)) x]
  have heq : ∀ r c : Fin 120, k0 * matOf27 (v2fn H) r c = k1 * matOf27 (v2fn (mul27V T1 T1)) r c := by
    intro r c; unfold matOf27; rw [← v2fn_scale27V, h, v2fn_scale27V]
  rw [quadForm120_ext heq x, quadForm120_scale]; exact Int.mul_nonneg hk1 (quadForm120_sq_27_nonneg T1 x)
theorem psd_of_sq2 (H T1 T2 : Vec27) (k0 k1 k2 : Int) (hk0 : 0 < k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2)
    (h : scale27V k0 H = add27V (scale27V k1 (mul27V T1 T1)) (scale27V k2 (mul27V T2 T2)))
    (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn H)) x := by
  apply int_nonneg_of_pos_mul hk0; rw [← quadForm120_scale k0 (matOf27 (v2fn H)) x]
  have heq : ∀ r c : Fin 120, k0 * matOf27 (v2fn H) r c = k1 * matOf27 (v2fn (mul27V T1 T1)) r c + k2 * matOf27 (v2fn (mul27V T2 T2)) r c := by
    intro r c; unfold matOf27; rw [← v2fn_scale27V, h, v2fn_add27V, v2fn_scale27V, v2fn_scale27V]
  rw [quadForm120_ext heq x, quadForm120_add, quadForm120_scale, quadForm120_scale]
  have h1 := Int.mul_nonneg hk1 (quadForm120_sq_27_nonneg T1 x)
  have h2 := Int.mul_nonneg hk2 (quadForm120_sq_27_nonneg T2 x); omega
theorem psd_of_sq3 (H T1 T2 T3 : Vec27) (k0 k1 k2 k3 : Int)
    (hk0 : 0 < k0) (hk1 : 0 ≤ k1) (hk2 : 0 ≤ k2) (hk3 : 0 ≤ k3)
    (h : scale27V k0 H = add27V (add27V (scale27V k1 (mul27V T1 T1)) (scale27V k2 (mul27V T2 T2))) (scale27V k3 (mul27V T3 T3)))
    (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn H)) x := by
  apply int_nonneg_of_pos_mul hk0; rw [← quadForm120_scale k0 (matOf27 (v2fn H)) x]
  have heq : ∀ r c : Fin 120, k0 * matOf27 (v2fn H) r c = (k1 * matOf27 (v2fn (mul27V T1 T1)) r c + k2 * matOf27 (v2fn (mul27V T2 T2)) r c) + k3 * matOf27 (v2fn (mul27V T3 T3)) r c := by
    intro r c; unfold matOf27; rw [← v2fn_scale27V, h, v2fn_add27V, v2fn_add27V, v2fn_scale27V, v2fn_scale27V, v2fn_scale27V]
  rw [quadForm120_ext heq x, quadForm120_add, quadForm120_add, quadForm120_scale, quadForm120_scale, quadForm120_scale]
  have h1 := Int.mul_nonneg hk1 (quadForm120_sq_27_nonneg T1 x)
  have h2 := Int.mul_nonneg hk2 (quadForm120_sq_27_nonneg T2 x)
  have h3 := Int.mul_nonneg hk3 (quadForm120_sq_27_nonneg T3 x); omega

-- THEOREM 3: Universal ring-level Quadratic & Cubic PSD Sum-of-Squares theorems
theorem thm03_universal_ring_quadratic_and_cubic_sos :
    (∀ x t p : Int, x * x - t * x + p = 0 → t * x = x * x + p) ∧
    (∀ x e1 e2 e3 : Int, x * x * x - e1 * x * x + e2 * x - e3 = 0 →
      (e1 * e2 - e3) * (e1 * e2 - e3) * x =
        e1 * ((e1 - x) * x * x) * ((e1 - x) * x * x) +
        (e1 * e2 + e3) * ((e1 - x) * x) * ((e1 - x) * x) +
        e2 * e3 * (e1 - x) * (e1 - x)) ∧
    (∀ (X : Fin 120 → Fin 120 → Int), (∀ r c, X r c = X c r) →
      ∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matMul120 X X) x) := by
  refine ⟨?_, ?_, fun X hsym x => quadForm120_sq_nonneg X hsym x⟩
  · intro x t p hp; omega
  · intro x e1 e2 e3 hp
    have hA : (e1 - x) * (x * x + e2) = e1 * e2 - e3 := by
      have h1 : (e1 - x) * (x * x + e2) = e1 * x * x + e1 * e2 - x * x * x - e2 * x := by
        simp only [Int.sub_mul, Int.mul_add, Int.mul_assoc]; have c : x * e2 = e2 * x := Int.mul_comm x e2; rw [c]; omega
      omega
    have hB : (x * x + e2) * x = e1 * x * x + e3 := by
      have h1 : (x * x + e2) * x = x * x * x + e2 * x := Int.add_mul (x * x) e2 x; omega
    have hL : (e1 * e2 - e3) * (e1 * e2 - e3) * x = ((e1 - x) * (e1 - x)) * ((x * x + e2) * ((x * x + e2) * x)) := by
      rw [← hA]; simp only [Int.mul_assoc]; congr 1
      have m1 : (x * x + e2) * (e1 - x) = (e1 - x) * (x * x + e2) := Int.mul_comm _ _
      rw [← Int.mul_assoc (x * x + e2) (e1 - x), m1, Int.mul_assoc]
    rw [hL, hB]
    have hmid : (x * x + e2) * (e1 * x * x + e3) = e1 * (x * x) * (x * x) + (e1 * e2 + e3) * (x * x) + e2 * e3 := by
      simp only [Int.add_mul, Int.mul_add]
      have t1 : x * x * (e1 * x * x) = e1 * (x * x) * (x * x) := by rw [Int.mul_comm (x * x) (e1 * x * x), Int.mul_assoc e1 x x]
      have t2 : x * x * e3 = e3 * (x * x) := Int.mul_comm _ _
      have t3 : e2 * (e1 * x * x) = e1 * e2 * (x * x) := by rw [Int.mul_assoc e1 x x, ← Int.mul_assoc e2 e1 (x * x), Int.mul_comm e2 e1]
      rw [t1, t2, t3]; omega
    rw [hmid]; simp only [Int.mul_add]
    have hrearr1 : ∀ a b c : Int, a * a * (c * b * b) = c * (a * b) * (a * b) := by
      intro a b c; rw [Int.mul_comm (a * a) (c * b * b), Int.mul_assoc c b b, Int.mul_assoc c (b * b), Int.mul_assoc c (a * b) (a * b)]
      congr 1; have cba : b * a = a * b := Int.mul_comm b a
      rw [← Int.mul_assoc (b * b) a a, Int.mul_assoc b b a, cba, Int.mul_comm b (a * b), Int.mul_assoc (a * b) b a, cba]
    have hrearr2 : ∀ a b c : Int, a * a * (c * (b * b)) = c * (a * b) * (a * b) := by
      intro a b c; rw [← Int.mul_assoc c b b]; exact hrearr1 a b c
    have sq1 : (e1 - x) * (e1 - x) * (e1 * (x * x) * (x * x)) = e1 * ((e1 - x) * x * x) * ((e1 - x) * x * x) := by
      have p1 : (e1 - x) * x * x = (e1 - x) * (x * x) := Int.mul_assoc _ _ _; rw [p1]; exact hrearr1 (e1 - x) (x * x) e1
    have sq2 : (e1 - x) * (e1 - x) * ((e1 * e2 + e3) * (x * x)) = (e1 * e2 + e3) * ((e1 - x) * x) * ((e1 - x) * x) :=
      hrearr2 (e1 - x) x (e1 * e2 + e3)
    have sq3 : (e1 - x) * (e1 - x) * (e2 * e3) = e2 * e3 * (e1 - x) * (e1 - x) := by
      rw [Int.mul_comm ((e1 - x) * (e1 - x)) (e2 * e3), ← Int.mul_assoc]
    rw [sq1, sq2, sq3]

def shiftKey (s : Vec4) : Int := ((s.1 + 8) * 17 + (s.2.1 + 8)) * 289 + (s.2.2.1 + 8) * 17 + (s.2.2.2 + 8)
def addTerm (k : Int) (v : Int) : List (Int × Int) → List (Int × Int)
  | [] => if v == 0 then [] else [(k, v)]
  | (k', v') :: tl => if k == k' then (let nv := v' + v; if nv == 0 then tl else (k', nv) :: tl)
    else if k < k' then (if v == 0 then (k', v') :: tl else (k, v) :: (k', v') :: tl)
    else (k', v') :: addTerm k v tl
def scaleTerms (c : Int) (a : List (Int × Int)) : List (Int × Int) := if c == 0 then [] else a.map (fun kv => (kv.1, c * kv.2))
def petrieEdge (u v : Vec4) : Nat × Vec4 × Int :=
  let d := vSub v u
  match findPosRoot d with
  | some idx => (idx, u, 1)
  | none =>
    match findPosRoot (vNeg d) with
    | some idx => (idx, v, -1)
    | none => (0, u, 0)
def petrieEdgesAlt (cyc : Vec4 × Vec4 × Vec4 × Vec4) : List (Nat × Vec4 × Int) :=
  let (v0, v1, v2, v3) := cyc
  let e0 := petrieEdge v0 v1; let e1 := petrieEdge v1 v2; let e2 := petrieEdge v2 v3; let e3 := petrieEdge v3 v0
  [(e0.1, e0.2.1, 1), (e1.1, e1.2.1, -1), (e2.1, e2.2.1, 1), (e3.1, e3.2.1, -1)]
def petrieEdgesOrd (cyc : Vec4 × Vec4 × Vec4 × Vec4) : List (Nat × Vec4 × Int) :=
  let (v0, v1, v2, v3) := cyc; [petrieEdge v0 v1, petrieEdge v1 v2, petrieEdge v2 v3, petrieEdge v3 v0]
def buildRowFromEdges (edgesList : List (List (Nat × Vec4 × Int))) (i : Nat) : List (List (Int × Int)) :=
  (List.range 12).map (fun j =>
    edgesList.foldl (fun acc es => es.foldl (fun acc1 ea => if ea.1 != i then acc1 else
      es.foldl (fun acc2 eb => if eb.1 != j then acc2 else
        addTerm (shiftKey (vSub eb.2.1 ea.2.1)) (ea.2.2 * eb.2.2) acc2) acc1) acc) [])
def buildFromEdges (edgesList : List (List (Nat × Vec4 × Int))) : List (List (List (Int × Int))) :=
  (List.range 12).map (buildRowFromEdges edgesList)
def buildAllPetrieEntries (alt : Bool) : List (List (List (Int × Int))) :=
  buildFromEdges (petrieCycles.map (fun cyc => if alt then petrieEdgesAlt cyc else petrieEdgesOrd cyc))

def k4Lit : List (List Vec4) := [
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 0, -1), (0, 1, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (1, 0, 0, -1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (0, 1, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (1, 0, 0, 1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 0, -1), (1, 0, 0, -1)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 1, 0), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 0, 1, 1), (0, 1, 0, 1), (1, 0, 0, 1)],
  [(0, 0, 0, 0), (0, 0, 1, -1), (0, 1, 1, 0), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, -1, 0), (1, 0, 0, 1)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, -1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (1, -1, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (0, 1, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, -1), (0, 1, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, -1), (1, 0, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (0, 1, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, 1), (0, 1, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 0, 1), (1, 0, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, -1, 0), (1, 0, -1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, -1, 0), (1, 0, 0, -1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, -1, 0), (1, 0, 0, 1), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (0, 1, 1, 0), (1, 0, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, 0, -1), (1, 0, 1, 0), (1, 1, 0, 0)],
  [(0, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0)],
]
private def edgesAltH0 : List (List (Nat × Vec4 × Int)) := [
  [(3, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (2, (0, 1, 0, -1), 1), (10, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), -1), (2, (0, 1, 0, -1), 1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (6, (0, 0, 1, -1), 1), (10, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), -1), (2, (1, 0, 0, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (8, (0, 0, 1, -1), -1), (2, (1, 0, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), -1), (8, (0, 0, 1, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (3, (0, 1, 0, 1), 1), (10, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), -1), (3, (0, 1, 0, 1), 1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (7, (0, 0, 1, 1), 1), (10, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), -1), (3, (1, 0, 0, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (9, (0, 0, 1, 1), -1), (3, (1, 0, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), -1), (9, (0, 0, 1, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (1, (0, 1, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), -1), (1, (0, 1, 0, -1), 1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (5, (0, 0, 1, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), -1), (1, (0, 1, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (9, (0, 0, 1, 1), -1), (1, (0, 1, 1, 0), 1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), -1), (9, (0, 0, 1, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (1, (0, 1, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), -1), (1, (0, 1, 0, 1), 1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (5, (0, 0, 1, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), -1), (1, (0, 1, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (8, (0, 0, 1, -1), -1), (1, (0, 1, 1, 0), 1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), -1), (8, (0, 0, 1, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (3, (1, 0, -1, 0), 1), (9, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), -1), (3, (1, 0, -1, 0), 1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (7, (1, -1, 0, 0), 1), (9, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (2, (1, 0, -1, 0), 1), (8, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), -1), (2, (1, 0, -1, 0), 1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (6, (1, -1, 0, 0), 1), (8, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), -1), (2, (1, 0, 0, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (10, (1, -1, 0, 0), -1), (2, (1, 0, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), -1), (10, (1, -1, 0, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), -1), (3, (1, 0, 0, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (10, (1, -1, 0, 0), -1), (3, (1, 0, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), -1), (10, (1, -1, 0, 0), 1), (4, (0, 0, 0, 0), -1)],
]
private def edgesAltH1 : List (List (Nat × Vec4 × Int)) := [
  [(11, (0, 0, 0, 0), 1), (3, (0, 1, -1, 0), -1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), -1), (8, (0, 1, 0, -1), 1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (3, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (2, (0, 1, 0, -1), -1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (8, (0, 1, 0, -1), -1), (5, (0, 1, 1, 0), 1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (2, (0, 1, 0, -1), -1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (1, (0, 1, 0, -1), -1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (8, (0, 1, 0, -1), -1), (6, (1, 0, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (1, (0, 1, 0, -1), -1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (2, (0, 1, -1, 0), -1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), -1), (9, (0, 1, 0, 1), 1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (2, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (3, (0, 1, 0, 1), -1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (9, (0, 1, 0, 1), -1), (5, (0, 1, 1, 0), 1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (3, (0, 1, 0, 1), -1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (1, (0, 1, 0, 1), -1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (9, (0, 1, 0, 1), -1), (7, (1, 0, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (1, (0, 1, 0, 1), -1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (1, (0, 1, -1, 0), -1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), -1), (10, (1, 0, -1, 0), 1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (1, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (3, (1, 0, -1, 0), -1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (10, (1, 0, -1, 0), -1), (6, (1, 0, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (3, (1, 0, -1, 0), -1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (2, (1, 0, -1, 0), -1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (10, (1, 0, -1, 0), -1), (7, (1, 0, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (2, (1, 0, -1, 0), -1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (1, (0, 1, 1, 0), -1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (5, (0, 1, 1, 0), -1), (11, (1, 0, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (1, (0, 1, 1, 0), -1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (2, (1, 0, 0, -1), -1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (6, (1, 0, 0, -1), -1), (11, (1, 0, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (2, (1, 0, 0, -1), -1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (3, (1, 0, 0, 1), -1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (7, (1, 0, 0, 1), -1), (11, (1, 0, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (3, (1, 0, 0, 1), -1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
]
def edgesAltLit : List (List (Nat × Vec4 × Int)) := edgesAltH0 ++ edgesAltH1
private def edgesOrdH0 : List (List (Nat × Vec4 × Int)) := [
  [(3, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), 1), (2, (0, 1, 0, -1), 1), (10, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), 1), (2, (0, 1, 0, -1), -1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (6, (0, 0, 1, -1), 1), (10, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), 1), (2, (1, 0, 0, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (8, (0, 0, 1, -1), 1), (2, (1, 0, 0, -1), -1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), -1), (8, (0, 0, 1, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), 1), (3, (0, 1, 0, 1), 1), (10, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), 1), (3, (0, 1, 0, 1), -1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (7, (0, 0, 1, 1), 1), (10, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), 1), (3, (1, 0, 0, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (9, (0, 0, 1, 1), 1), (3, (1, 0, 0, 1), -1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), -1), (9, (0, 0, 1, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), 1), (1, (0, 1, 0, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (5, (0, 0, 1, -1), 1), (1, (0, 1, 0, -1), -1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (11, (0, 0, 1, -1), -1), (5, (0, 0, 1, -1), 1), (9, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), 1), (1, (0, 1, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (9, (0, 0, 1, 1), 1), (1, (0, 1, 1, 0), -1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (7, (0, 0, 1, 1), -1), (9, (0, 0, 1, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), 1), (1, (0, 1, 0, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(2, (0, 0, 0, 0), 1), (5, (0, 0, 1, 1), 1), (1, (0, 1, 0, 1), -1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (11, (0, 0, 1, 1), -1), (5, (0, 0, 1, 1), 1), (8, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), 1), (1, (0, 1, 1, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(3, (0, 0, 0, 0), 1), (8, (0, 0, 1, -1), 1), (1, (0, 1, 1, 0), -1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (6, (0, 0, 1, -1), -1), (8, (0, 0, 1, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), 1), (3, (1, 0, -1, 0), 1), (9, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), 1), (3, (1, 0, -1, 0), -1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (7, (1, -1, 0, 0), 1), (9, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), 1), (2, (1, 0, -1, 0), 1), (8, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), 1), (2, (1, 0, -1, 0), -1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (11, (1, -1, 0, 0), -1), (6, (1, -1, 0, 0), 1), (8, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), 1), (2, (1, 0, 0, -1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (10, (1, -1, 0, 0), 1), (2, (1, 0, 0, -1), -1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (7, (1, -1, 0, 0), -1), (10, (1, -1, 0, 0), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), 1), (3, (1, 0, 0, 1), 1), (4, (0, 0, 0, 0), -1)],
  [(1, (0, 0, 0, 0), 1), (10, (1, -1, 0, 0), 1), (3, (1, 0, 0, 1), -1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (6, (1, -1, 0, 0), -1), (10, (1, -1, 0, 0), 1), (4, (0, 0, 0, 0), -1)],
]
private def edgesOrdH1 : List (List (Nat × Vec4 × Int)) := [
  [(11, (0, 0, 0, 0), 1), (3, (0, 1, -1, 0), 1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), 1), (8, (0, 1, 0, -1), -1), (7, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (3, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (2, (0, 1, 0, -1), 1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (8, (0, 1, 0, -1), 1), (5, (0, 1, 1, 0), -1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (2, (0, 1, 0, -1), -1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (1, (0, 1, 0, -1), 1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(7, (0, 0, 0, 0), 1), (8, (0, 1, 0, -1), 1), (6, (1, 0, 0, -1), -1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (1, (0, 1, 0, -1), -1), (8, (0, 1, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (2, (0, 1, -1, 0), 1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), 1), (9, (0, 1, 0, 1), -1), (6, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (2, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (3, (0, 1, 0, 1), 1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (9, (0, 1, 0, 1), 1), (5, (0, 1, 1, 0), -1), (10, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (3, (0, 1, 0, 1), -1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (1, (0, 1, 0, 1), 1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(6, (0, 0, 0, 0), 1), (9, (0, 1, 0, 1), 1), (7, (1, 0, 0, 1), -1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (1, (0, 1, 0, 1), -1), (9, (0, 1, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (1, (0, 1, -1, 0), 1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(11, (0, 0, 0, 0), 1), (4, (0, 1, -1, 0), 1), (10, (1, 0, -1, 0), -1), (5, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (1, (0, 1, -1, 0), -1), (4, (0, 1, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (3, (1, 0, -1, 0), 1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (10, (1, 0, -1, 0), 1), (6, (1, 0, 0, -1), -1), (9, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (3, (1, 0, -1, 0), -1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (2, (1, 0, -1, 0), 1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
  [(5, (0, 0, 0, 0), 1), (10, (1, 0, -1, 0), 1), (7, (1, 0, 0, 1), -1), (8, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (2, (1, 0, -1, 0), -1), (10, (1, 0, -1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (1, (0, 1, 1, 0), 1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(10, (0, 0, 0, 0), 1), (5, (0, 1, 1, 0), 1), (11, (1, 0, 1, 0), -1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (1, (0, 1, 1, 0), -1), (5, (0, 1, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (2, (1, 0, 0, -1), 1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(9, (0, 0, 0, 0), 1), (6, (1, 0, 0, -1), 1), (11, (1, 0, 1, 0), -1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (2, (1, 0, 0, -1), -1), (6, (1, 0, 0, -1), 1), (0, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (3, (1, 0, 0, 1), 1), (11, (1, 0, 1, 0), 1), (0, (0, 0, 0, 0), -1)],
  [(8, (0, 0, 0, 0), 1), (7, (1, 0, 0, 1), 1), (11, (1, 0, 1, 0), -1), (4, (0, 0, 0, 0), -1)],
  [(4, (0, 0, 0, 0), 1), (3, (1, 0, 0, 1), -1), (7, (1, 0, 0, 1), 1), (0, (0, 0, 0, 0), -1)],
]
def edgesOrdLit : List (List (Nat × Vec4 × Int)) := edgesOrdH0 ++ edgesOrdH1
private def hAltR0 : List (List (Int × Int)) := [[(41760, 24)], [(42032, 2), (42048, 2), (42050, 2), (42066, 2)], [(42032, 2), (42048, 2), (46656, 2), (46672, 2)], [(42032, 2), (42050, 2), (46656, 2), (46674, 2)], [(41760, -3), (42032, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41760, -3), (46690, -3)]]
private def hAltR1 : List (List (Int × Int)) := [[(41454, 2), (41470, 2), (41472, 2), (41488, 2)], [(41760, 24)], [(41454, 2), (41470, 2), (46656, 2), (46672, 2)], [(41454, 2), (41472, 2), (46656, 2), (46674, 2)], [(41454, -3), (41760, -3)], [(41488, -3), (41760, -3)], [(41470, -3), (46384, -3)], [(41472, -3), (46384, -3)], [(41470, -3), (41760, -3)], [(41472, -3), (41760, -3)], [(41454, -3), (46384, -3)], [(41488, -3), (46384, -3)]]
private def hAltR2 : List (List (Int × Int)) := [[(36848, 2), (36864, 2), (41472, 2), (41488, 2)], [(36848, 2), (36864, 2), (42050, 2), (42066, 2)], [(41760, 24)], [(36848, 2), (41472, 2), (42050, 2), (46674, 2)], [(36848, -3), (41760, -3)], [(36864, -3), (41778, -3)], [(41488, -3), (41760, -3)], [(41472, -3), (41778, -3)], [(36864, -3), (41760, -3)], [(36848, -3), (41778, -3)], [(41472, -3), (41760, -3)], [(41488, -3), (41778, -3)]]
private def hAltR3 : List (List (Int × Int)) := [[(36846, 2), (36864, 2), (41470, 2), (41488, 2)], [(36846, 2), (36864, 2), (42048, 2), (42066, 2)], [(36846, 2), (41470, 2), (42048, 2), (46672, 2)], [(41760, 24)], [(36846, -3), (41760, -3)], [(36864, -3), (41776, -3)], [(41470, -3), (41776, -3)], [(41488, -3), (41760, -3)], [(36846, -3), (41776, -3)], [(36864, -3), (41760, -3)], [(41470, -3), (41760, -3)], [(41488, -3), (41776, -3)]]
private def hAltR4 : List (List (Int × Int)) := [[(41488, -3), (41760, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, 24)], [(41488, 2), (41776, 2), (41778, 2), (42066, 2)], [(41488, 2), (41776, 2), (46384, 2), (46672, 2)], [(41488, 2), (41778, 2), (46384, 2), (46674, 2)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41488, -3), (46690, -3)]]
private def hAltR5 : List (List (Int × Int)) := [[(41454, -3), (41760, -3)], [(41760, -3), (42032, -3)], [(41742, -3), (46656, -3)], [(41744, -3), (46656, -3)], [(41454, 2), (41742, 2), (41744, 2), (42032, 2)], [(41760, 24)], [(41454, 2), (41742, 2), (46384, 2), (46672, 2)], [(41454, 2), (41744, 2), (46384, 2), (46674, 2)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(41454, -3), (46656, -3)], [(41760, -3), (46384, -3)]]
private def hAltR6 : List (List (Int × Int)) := [[(36848, -3), (41760, -3)], [(37136, -3), (42050, -3)], [(41760, -3), (42032, -3)], [(41744, -3), (42050, -3)], [(36848, 2), (37136, 2), (41744, 2), (42032, 2)], [(36848, 2), (37136, 2), (41778, 2), (42066, 2)], [(41760, 24)], [(36848, 2), (41744, 2), (41778, 2), (46674, 2)], [(37136, -3), (41760, -3)], [(36848, -3), (42050, -3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)]]
private def hAltR7 : List (List (Int × Int)) := [[(36846, -3), (41760, -3)], [(37136, -3), (42048, -3)], [(41742, -3), (42048, -3)], [(41760, -3), (42032, -3)], [(36846, 2), (37136, 2), (41742, 2), (42032, 2)], [(36846, 2), (37136, 2), (41776, 2), (42066, 2)], [(36846, 2), (41742, 2), (41776, 2), (46672, 2)], [(41760, 24)], [(36846, -3), (42048, -3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)]]
private def hAltR8 : List (List (Int × Int)) := [[(41472, -3), (41760, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41744, -3), (46674, -3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41472, -3), (46674, -3)], [(41760, 24)], [(41472, 2), (41744, 2), (41778, 2), (42050, 2)], [(41472, 2), (41744, 2), (46384, 2), (46656, 2)], [(41472, 2), (41778, 2), (46384, 2), (46690, 2)]]
private def hAltR9 : List (List (Int × Int)) := [[(41470, -3), (41760, -3)], [(41760, -3), (42048, -3)], [(41742, -3), (46672, -3)], [(41760, -3), (46656, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)], [(41470, -3), (46672, -3)], [(41760, -3), (46384, -3)], [(41470, 2), (41742, 2), (41776, 2), (42048, 2)], [(41760, 24)], [(41470, 2), (41742, 2), (46384, 2), (46656, 2)], [(41470, 2), (41776, 2), (46384, 2), (46690, 2)]]
private def hAltR10 : List (List (Int × Int)) := [[(36864, -3), (41760, -3)], [(37136, -3), (42066, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(37136, -3), (41760, -3)], [(36864, -3), (42066, -3)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(36864, 2), (37136, 2), (41776, 2), (42048, 2)], [(36864, 2), (37136, 2), (41778, 2), (42050, 2)], [(41760, 24)], [(36864, 2), (41776, 2), (41778, 2), (46690, 2)]]
private def hAltR11 : List (List (Int × Int)) := [[(36830, -3), (41760, -3)], [(37136, -3), (42032, -3)], [(41742, -3), (42032, -3)], [(41744, -3), (42032, -3)], [(36830, -3), (42032, -3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(36830, 2), (37136, 2), (41742, 2), (42048, 2)], [(36830, 2), (37136, 2), (41744, 2), (42050, 2)], [(36830, 2), (41742, 2), (41744, 2), (46656, 2)], [(41760, 24)]]
def hAltLit : List (List (List (Int × Int))) := [hAltR0, hAltR1, hAltR2, hAltR3, hAltR4, hAltR5, hAltR6, hAltR7, hAltR8, hAltR9, hAltR10, hAltR11]
private def hOrdR0 : List (List (Int × Int)) := [[(41760, 24)], [], [], [], [(41760, -3), (42032, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41760, -3), (46690, -3)]]
private def hOrdR1 : List (List (Int × Int)) := [[], [(41760, 24)], [], [], [(41454, -3), (41760, -3)], [(41488, -3), (41760, -3)], [(41470, 3), (46384, 3)], [(41472, 3), (46384, 3)], [(41470, -3), (41760, -3)], [(41472, -3), (41760, -3)], [(41454, 3), (46384, 3)], [(41488, 3), (46384, 3)]]
private def hOrdR2 : List (List (Int × Int)) := [[], [], [(41760, 24)], [], [(36848, -3), (41760, -3)], [(36864, 3), (41778, 3)], [(41488, -3), (41760, -3)], [(41472, 3), (41778, 3)], [(36864, -3), (41760, -3)], [(36848, 3), (41778, 3)], [(41472, -3), (41760, -3)], [(41488, 3), (41778, 3)]]
private def hOrdR3 : List (List (Int × Int)) := [[], [], [], [(41760, 24)], [(36846, -3), (41760, -3)], [(36864, 3), (41776, 3)], [(41470, 3), (41776, 3)], [(41488, -3), (41760, -3)], [(36846, 3), (41776, 3)], [(36864, -3), (41760, -3)], [(41470, -3), (41760, -3)], [(41488, 3), (41776, 3)]]
private def hOrdR4 : List (List (Int × Int)) := [[(41488, -3), (41760, -3)], [(41760, -3), (42066, -3)], [(41760, -3), (46672, -3)], [(41760, -3), (46674, -3)], [(41760, 24)], [], [], [], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41488, 3), (46690, 3)]]
private def hOrdR5 : List (List (Int × Int)) := [[(41454, -3), (41760, -3)], [(41760, -3), (42032, -3)], [(41742, 3), (46656, 3)], [(41744, 3), (46656, 3)], [], [(41760, 24)], [], [], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [(41454, 3), (46656, 3)], [(41760, -3), (46384, -3)]]
private def hOrdR6 : List (List (Int × Int)) := [[(36848, -3), (41760, -3)], [(37136, 3), (42050, 3)], [(41760, -3), (42032, -3)], [(41744, 3), (42050, 3)], [], [], [(41760, 24)], [], [(37136, -3), (41760, -3)], [(36848, 3), (42050, 3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)]]
private def hOrdR7 : List (List (Int × Int)) := [[(36846, -3), (41760, -3)], [(37136, 3), (42048, 3)], [(41742, 3), (42048, 3)], [(41760, -3), (42032, -3)], [], [], [], [(41760, 24)], [(36846, 3), (42048, 3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)]]
private def hOrdR8 : List (List (Int × Int)) := [[(41472, -3), (41760, -3)], [(41760, -3), (42050, -3)], [(41760, -3), (46656, -3)], [(41744, 3), (46674, 3)], [(41744, -3), (41760, -3)], [(41760, -3), (41778, -3)], [(41760, -3), (46384, -3)], [(41472, 3), (46674, 3)], [(41760, 24)], [], [], []]
private def hOrdR9 : List (List (Int × Int)) := [[(41470, -3), (41760, -3)], [(41760, -3), (42048, -3)], [(41742, 3), (46672, 3)], [(41760, -3), (46656, -3)], [(41742, -3), (41760, -3)], [(41760, -3), (41776, -3)], [(41470, 3), (46672, 3)], [(41760, -3), (46384, -3)], [], [(41760, 24)], [], []]
private def hOrdR10 : List (List (Int × Int)) := [[(36864, -3), (41760, -3)], [(37136, 3), (42066, 3)], [(41760, -3), (42048, -3)], [(41760, -3), (42050, -3)], [(37136, -3), (41760, -3)], [(36864, 3), (42066, 3)], [(41760, -3), (41776, -3)], [(41760, -3), (41778, -3)], [], [], [(41760, 24)], []]
private def hOrdR11 : List (List (Int × Int)) := [[(36830, -3), (41760, -3)], [(37136, 3), (42032, 3)], [(41742, 3), (42032, 3)], [(41744, 3), (42032, 3)], [(36830, 3), (42032, 3)], [(37136, -3), (41760, -3)], [(41742, -3), (41760, -3)], [(41744, -3), (41760, -3)], [], [], [], [(41760, 24)]]
def hOrdLit : List (List (List (Int × Int))) := [hOrdR0, hOrdR1, hOrdR2, hOrdR3, hOrdR4, hOrdR5, hOrdR6, hOrdR7, hOrdR8, hOrdR9, hOrdR10, hOrdR11]
def matGet (M : List (List (List (Int × Int)))) (i j : Nat) : List (Int × Int) := (((M[i]?).getD [])[j]?).getD []
private theorem k4_eq_lit : k4List = k4Lit := rfl
private theorem edgesAlt_eq_derived : (petrieCyclesFrom k4Lit).map petrieEdgesAlt = edgesAltLit := rfl
private theorem edgesOrd_eq_derived : (petrieCyclesFrom k4Lit).map petrieEdgesOrd = edgesOrdLit := rfl
private theorem hAltRow_0 : buildRowFromEdges edgesAltLit 0 = hAltR0 := rfl
private theorem hAltRow_1 : buildRowFromEdges edgesAltLit 1 = hAltR1 := rfl
private theorem hAltRow_2 : buildRowFromEdges edgesAltLit 2 = hAltR2 := rfl
private theorem hAltRow_3 : buildRowFromEdges edgesAltLit 3 = hAltR3 := rfl
private theorem hAltRow_4 : buildRowFromEdges edgesAltLit 4 = hAltR4 := rfl
private theorem hAltRow_5 : buildRowFromEdges edgesAltLit 5 = hAltR5 := rfl
private theorem hAltRow_6 : buildRowFromEdges edgesAltLit 6 = hAltR6 := rfl
private theorem hAltRow_7 : buildRowFromEdges edgesAltLit 7 = hAltR7 := rfl
private theorem hAltRow_8 : buildRowFromEdges edgesAltLit 8 = hAltR8 := rfl
private theorem hAltRow_9 : buildRowFromEdges edgesAltLit 9 = hAltR9 := rfl
private theorem hAltRow_10 : buildRowFromEdges edgesAltLit 10 = hAltR10 := rfl
private theorem hAltRow_11 : buildRowFromEdges edgesAltLit 11 = hAltR11 := rfl
private theorem hOrdRow_0 : buildRowFromEdges edgesOrdLit 0 = hOrdR0 := rfl
private theorem hOrdRow_1 : buildRowFromEdges edgesOrdLit 1 = hOrdR1 := rfl
private theorem hOrdRow_2 : buildRowFromEdges edgesOrdLit 2 = hOrdR2 := rfl
private theorem hOrdRow_3 : buildRowFromEdges edgesOrdLit 3 = hOrdR3 := rfl
private theorem hOrdRow_4 : buildRowFromEdges edgesOrdLit 4 = hOrdR4 := rfl
private theorem hOrdRow_5 : buildRowFromEdges edgesOrdLit 5 = hOrdR5 := rfl
private theorem hOrdRow_6 : buildRowFromEdges edgesOrdLit 6 = hOrdR6 := rfl
private theorem hOrdRow_7 : buildRowFromEdges edgesOrdLit 7 = hOrdR7 := rfl
private theorem hOrdRow_8 : buildRowFromEdges edgesOrdLit 8 = hOrdR8 := rfl
private theorem hOrdRow_9 : buildRowFromEdges edgesOrdLit 9 = hOrdR9 := rfl
private theorem hOrdRow_10 : buildRowFromEdges edgesOrdLit 10 = hOrdR10 := rfl
private theorem hOrdRow_11 : buildRowFromEdges edgesOrdLit 11 = hOrdR11 := rfl
private theorem hAltLit_eq_edges : buildFromEdges edgesAltLit = hAltLit := by
  unfold buildFromEdges hAltLit; simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hAltRow_0, hAltRow_1, hAltRow_2, hAltRow_3, hAltRow_4, hAltRow_5, hAltRow_6, hAltRow_7, hAltRow_8, hAltRow_9, hAltRow_10, hAltRow_11]
private theorem hOrdLit_eq_edges : buildFromEdges edgesOrdLit = hOrdLit := by
  unfold buildFromEdges hOrdLit; simp only [List.range, List.range.loop, List.map_cons, List.map_nil, hOrdRow_0, hOrdRow_1, hOrdRow_2, hOrdRow_3, hOrdRow_4, hOrdRow_5, hOrdRow_6, hOrdRow_7, hOrdRow_8, hOrdRow_9, hOrdRow_10, hOrdRow_11]
theorem hAltLit_eq_derived : buildAllPetrieEntries true = hAltLit := by
  unfold buildAllPetrieEntries petrieCycles; rw [k4_eq_lit]
  have hm : (petrieCyclesFrom k4Lit).map (fun cyc => if true = true then petrieEdgesAlt cyc else petrieEdgesOrd cyc) =
      (petrieCyclesFrom k4Lit).map petrieEdgesAlt := rfl
  rw [hm, edgesAlt_eq_derived, hAltLit_eq_edges]
theorem hOrdLit_eq_derived : buildAllPetrieEntries false = hOrdLit := by
  unfold buildAllPetrieEntries petrieCycles; rw [k4_eq_lit]
  have hm : (petrieCyclesFrom k4Lit).map (fun cyc => if false = true then petrieEdgesAlt cyc else petrieEdgesOrd cyc) =
      (petrieCyclesFrom k4Lit).map petrieEdgesOrd := rfl
  rw [hm, edgesOrd_eq_derived, hOrdLit_eq_edges]

def low8V : Vec27 := ⟨88, 24, 0, 16, 8, 0, 6, 18, -12, 0, 1, 1, 16, 0, 0, 0, 0, 0, 2, 6, 0, -1, 0, 0, -2, -1, 0⟩
def upp6V : Vec27 := ⟨32, 0, 0, 4, -3, 0, 3, -1, 3, 0, 0, 0, 28, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 3, 0, 0⟩
def uppSparse600V : Vec27 := ⟨10800, 0, 0, 0, -300, 0, 1800, 0, 0, 0, 0, 0, 900, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

def gramLaurentEntry (vG : Vec27) (i j : Nat) : List (Int × Int) :=
  (List.range 10).foldl (fun acc a =>
    let r := i * 10 + a; let sr := (b120Elem r).2
    (List.range 10).foldl (fun acc2 b =>
      let c := j * 10 + b; let sc := (b120Elem c).2
      let coeff := v2fn vG (symOidNat r c)
      if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc sr)) coeff acc2) acc) []
def targetLow16Entry (i j : Nat) : List (Int × Int) :=
  let base := scaleTerms 16 (matGet hAltLit i j)
  let ei := posRoot i; let ej := posRoot j
  let withV := [(0,0,0,0), ei].foldl (fun acc si => [(0,0,0,0), vNeg ej].foldl (fun acc2 sj =>
    addTerm (shiftKey (vAdd si sj)) 24 acc2) acc) base
  if i == j then addTerm (shiftKey (0,0,0,0)) (-128) withV else withV
def targetUpp6Entry (i j : Nat) : List (Int × Int) :=
  let base := scaleTerms (-6) (matGet hAltLit i j)
  if i == j then addTerm (shiftKey (0,0,0,0)) 432 base else base
def targetUpp600Entry (i j : Nat) : List (Int × Int) :=
  let base := scaleTerms (-600) (matGet hAltLit i j)
  if i == j then addTerm (shiftKey (0,0,0,0)) 43200 base else base

private def gramTripleEntry (i j : Nat) : List (Int × Int) × List (Int × Int) × List (Int × Int) :=
  (List.range 10).foldl (fun acc a =>
    let r := i * 10 + a; let sr := (b120Elem r).2
    (List.range 10).foldl (fun (accL, accU, accS) b =>
      let c := j * 10 + b; let sc := (b120Elem c).2
      let o := symOidNat r c; let sk := shiftKey (vSub sc sr)
      let cL := v2fn low8V o; let cU := v2fn upp6V o; let cS := v2fn uppSparse600V o
      (if cL == 0 then accL else addTerm sk cL accL,
       if cU == 0 then accU else addTerm sk cU accU,
       if cS == 0 then accS else addTerm sk cS accS)) acc) ([], [], [])
private theorem gramTriple_eq (i j : Nat) :
    gramTripleEntry i j = (gramLaurentEntry low8V i j, gramLaurentEntry upp6V i j, gramLaurentEntry uppSparse600V i j) := by
  unfold gramTripleEntry gramLaurentEntry
  have hinner : ∀ (la : List Nat) (aL aU aS : List (Int × Int)),
      la.foldl (fun acc a =>
        let r := i * 10 + a; let sr := (b120Elem r).2
        (List.range 10).foldl (fun (accL, accU, accS) b =>
          let c := j * 10 + b; let sc := (b120Elem c).2
          let o := symOidNat r c; let sk := shiftKey (vSub sc sr)
          let cL := v2fn low8V o; let cU := v2fn upp6V o; let cS := v2fn uppSparse600V o
          (if cL == 0 then accL else addTerm sk cL accL,
           if cU == 0 then accU else addTerm sk cU accU,
           if cS == 0 then accS else addTerm sk cS accS)) acc) (aL, aU, aS) =
      (la.foldl (fun acc a => let r := i * 10 + a; let sr := (b120Elem r).2; (List.range 10).foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn low8V (symOidNat r c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc sr)) coeff acc2) acc) aL,
       la.foldl (fun acc a => let r := i * 10 + a; let sr := (b120Elem r).2; (List.range 10).foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn upp6V (symOidNat r c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc sr)) coeff acc2) acc) aU,
       la.foldl (fun acc a => let r := i * 10 + a; let sr := (b120Elem r).2; (List.range 10).foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn uppSparse600V (symOidNat r c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc sr)) coeff acc2) acc) aS) := by
    intro la; induction la with
    | nil => intro _ _ _; rfl
    | cons a tl ih =>
      intro aL aU aS; simp only [List.foldl_cons]
      have hsub : ∀ (lb : List Nat) (xL xU xS : List (Int × Int)),
          lb.foldl (fun (accL, accU, accS) b =>
            let c := j * 10 + b; let sc := (b120Elem c).2
            let o := symOidNat (i * 10 + a) c; let sk := shiftKey (vSub sc (b120Elem (i * 10 + a)).2)
            let cL := v2fn low8V o; let cU := v2fn upp6V o; let cS := v2fn uppSparse600V o
            (if cL == 0 then accL else addTerm sk cL accL,
             if cU == 0 then accU else addTerm sk cU accU,
             if cS == 0 then accS else addTerm sk cS accS)) (xL, xU, xS) =
          (lb.foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn low8V (symOidNat (i * 10 + a) c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc (b120Elem (i * 10 + a)).2)) coeff acc2) xL,
           lb.foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn upp6V (symOidNat (i * 10 + a) c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc (b120Elem (i * 10 + a)).2)) coeff acc2) xU,
           lb.foldl (fun acc2 b => let c := j * 10 + b; let sc := (b120Elem c).2; let coeff := v2fn uppSparse600V (symOidNat (i * 10 + a) c); if coeff == 0 then acc2 else addTerm (shiftKey (vSub sc (b120Elem (i * 10 + a)).2)) coeff acc2) xS) := by
        intro lb; induction lb with | nil => intro _ _ _; rfl | cons b tb ihb => intro xL xU xS; exact ihb _ _ _
      rw [hsub (List.range 10) aL aU aS]; exact ih _ _ _
  exact hinner (List.range 10) [] [] []
private theorem gram_row_0 : allNat 12 (fun j => gramTripleEntry 0 j == (targetLow16Entry 0 j, targetUpp6Entry 0 j, targetUpp600Entry 0 j)) = true := rfl
private theorem gram_row_eq_0 (j : Fin 12) : gramTripleEntry 0 j.val = (targetLow16Entry 0 j.val, targetUpp6Entry 0 j.val, targetUpp600Entry 0 j.val) := beq_iff_eq.mp (allNat_true gram_row_0 j.val j.isLt)
private theorem gram_row_1 : allNat 12 (fun j => gramTripleEntry 1 j == (targetLow16Entry 1 j, targetUpp6Entry 1 j, targetUpp600Entry 1 j)) = true := rfl
private theorem gram_row_eq_1 (j : Fin 12) : gramTripleEntry 1 j.val = (targetLow16Entry 1 j.val, targetUpp6Entry 1 j.val, targetUpp600Entry 1 j.val) := beq_iff_eq.mp (allNat_true gram_row_1 j.val j.isLt)
private theorem gram_row_2 : allNat 12 (fun j => gramTripleEntry 2 j == (targetLow16Entry 2 j, targetUpp6Entry 2 j, targetUpp600Entry 2 j)) = true := rfl
private theorem gram_row_eq_2 (j : Fin 12) : gramTripleEntry 2 j.val = (targetLow16Entry 2 j.val, targetUpp6Entry 2 j.val, targetUpp600Entry 2 j.val) := beq_iff_eq.mp (allNat_true gram_row_2 j.val j.isLt)
private theorem gram_row_3 : allNat 12 (fun j => gramTripleEntry 3 j == (targetLow16Entry 3 j, targetUpp6Entry 3 j, targetUpp600Entry 3 j)) = true := rfl
private theorem gram_row_eq_3 (j : Fin 12) : gramTripleEntry 3 j.val = (targetLow16Entry 3 j.val, targetUpp6Entry 3 j.val, targetUpp600Entry 3 j.val) := beq_iff_eq.mp (allNat_true gram_row_3 j.val j.isLt)
private theorem gram_row_4 : allNat 12 (fun j => gramTripleEntry 4 j == (targetLow16Entry 4 j, targetUpp6Entry 4 j, targetUpp600Entry 4 j)) = true := rfl
private theorem gram_row_eq_4 (j : Fin 12) : gramTripleEntry 4 j.val = (targetLow16Entry 4 j.val, targetUpp6Entry 4 j.val, targetUpp600Entry 4 j.val) := beq_iff_eq.mp (allNat_true gram_row_4 j.val j.isLt)
private theorem gram_row_5 : allNat 12 (fun j => gramTripleEntry 5 j == (targetLow16Entry 5 j, targetUpp6Entry 5 j, targetUpp600Entry 5 j)) = true := rfl
private theorem gram_row_eq_5 (j : Fin 12) : gramTripleEntry 5 j.val = (targetLow16Entry 5 j.val, targetUpp6Entry 5 j.val, targetUpp600Entry 5 j.val) := beq_iff_eq.mp (allNat_true gram_row_5 j.val j.isLt)
private theorem gram_row_6 : allNat 12 (fun j => gramTripleEntry 6 j == (targetLow16Entry 6 j, targetUpp6Entry 6 j, targetUpp600Entry 6 j)) = true := rfl
private theorem gram_row_eq_6 (j : Fin 12) : gramTripleEntry 6 j.val = (targetLow16Entry 6 j.val, targetUpp6Entry 6 j.val, targetUpp600Entry 6 j.val) := beq_iff_eq.mp (allNat_true gram_row_6 j.val j.isLt)
private theorem gram_row_7 : allNat 12 (fun j => gramTripleEntry 7 j == (targetLow16Entry 7 j, targetUpp6Entry 7 j, targetUpp600Entry 7 j)) = true := rfl
private theorem gram_row_eq_7 (j : Fin 12) : gramTripleEntry 7 j.val = (targetLow16Entry 7 j.val, targetUpp6Entry 7 j.val, targetUpp600Entry 7 j.val) := beq_iff_eq.mp (allNat_true gram_row_7 j.val j.isLt)
private theorem gram_row_8 : allNat 12 (fun j => gramTripleEntry 8 j == (targetLow16Entry 8 j, targetUpp6Entry 8 j, targetUpp600Entry 8 j)) = true := rfl
private theorem gram_row_eq_8 (j : Fin 12) : gramTripleEntry 8 j.val = (targetLow16Entry 8 j.val, targetUpp6Entry 8 j.val, targetUpp600Entry 8 j.val) := beq_iff_eq.mp (allNat_true gram_row_8 j.val j.isLt)
private theorem gram_row_9 : allNat 12 (fun j => gramTripleEntry 9 j == (targetLow16Entry 9 j, targetUpp6Entry 9 j, targetUpp600Entry 9 j)) = true := rfl
private theorem gram_row_eq_9 (j : Fin 12) : gramTripleEntry 9 j.val = (targetLow16Entry 9 j.val, targetUpp6Entry 9 j.val, targetUpp600Entry 9 j.val) := beq_iff_eq.mp (allNat_true gram_row_9 j.val j.isLt)
private theorem gram_row_10 : allNat 12 (fun j => gramTripleEntry 10 j == (targetLow16Entry 10 j, targetUpp6Entry 10 j, targetUpp600Entry 10 j)) = true := rfl
private theorem gram_row_eq_10 (j : Fin 12) : gramTripleEntry 10 j.val = (targetLow16Entry 10 j.val, targetUpp6Entry 10 j.val, targetUpp600Entry 10 j.val) := beq_iff_eq.mp (allNat_true gram_row_10 j.val j.isLt)
private theorem gram_row_11 : allNat 12 (fun j => gramTripleEntry 11 j == (targetLow16Entry 11 j, targetUpp6Entry 11 j, targetUpp600Entry 11 j)) = true := rfl
private theorem gram_row_eq_11 (j : Fin 12) : gramTripleEntry 11 j.val = (targetLow16Entry 11 j.val, targetUpp6Entry 11 j.val, targetUpp600Entry 11 j.val) := beq_iff_eq.mp (allNat_true gram_row_11 j.val j.isLt)
private theorem gram_all3_eq (i j : Fin 12) : gramTripleEntry i.val j.val = (targetLow16Entry i.val j.val, targetUpp6Entry i.val j.val, targetUpp600Entry i.val j.val) := by
  rcases i with ⟨iv, hiv⟩
  match iv, hiv with
  | 0, _ => exact gram_row_eq_0 j
  | 1, _ => exact gram_row_eq_1 j
  | 2, _ => exact gram_row_eq_2 j
  | 3, _ => exact gram_row_eq_3 j
  | 4, _ => exact gram_row_eq_4 j
  | 5, _ => exact gram_row_eq_5 j
  | 6, _ => exact gram_row_eq_6 j
  | 7, _ => exact gram_row_eq_7 j
  | 8, _ => exact gram_row_eq_8 j
  | 9, _ => exact gram_row_eq_9 j
  | 10, _ => exact gram_row_eq_10 j
  | 11, _ => exact gram_row_eq_11 j
  | _ + 12, h => omega

-- THEOREM 4: Exact Laurent Gram identity 16(H_alt + (3/2)v^tw v^tw^dag - 8 I_12) = Z^dag (8 G_low) Z
theorem thm04_laurent_gram_identity_lower_8 :
    buildAllPetrieEntries true = hAltLit ∧ (∀ i j : Fin 12, gramLaurentEntry low8V i.val j.val = targetLow16Entry i.val j.val) := by
  refine ⟨hAltLit_eq_derived, fun i j => ?_⟩
  have h := gram_all3_eq i j; rw [gramTriple_eq] at h; exact congrArg Prod.fst h

-- THEOREM 5: All 11 Central Idempotents E_0..E_10 (glcm = 576) in full 120 x 120 algebra
def e576V_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 24, 24, -24, -24, 0, 0, 0, 12, -12, -12, 12, -12, -12, 12, 12⟩
def e576V_1 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, -12, -12, 36, 12, -12, -12, 36, 36, -12, -12, 12, -12, 12, -12⟩
def e576V_2 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, -24, -24, 72, 24, -24, -24, -36, -36, 12, 12, -12, 12, -12, 12⟩
def e576V_3 : Vec27 := ⟨192, -192, 0, 0, 0, 0, -48, 48, 0, 0, 0, 0, 96, 32, -32, -96, 0, -32, 32, -24, 24, 8, -8, 24, -8, -24, 8⟩
def e576V_4 : Vec27 := ⟨24, 24, 0, 24, 0, 0, 24, 24, 0, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6⟩
def e576V_5 : Vec27 := ⟨48, 48, 0, 48, 0, 0, -24, -24, 0, 0, 0, 0, 12, 12, 12, 12, 12, 12, 12, -6, -6, -6, -6, -6, -6, -6, -6⟩
def e576V_6 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 96, -32, 32, -96, 0, 32, -32, 48, -48, 16, -16, 0, -16, 0, 16⟩
def e576V_7 : Vec27 := ⟨216, 216, 0, -72, 0, 0, 0, 0, 0, 0, 0, 0, 108, 36, 36, 108, -36, 0, 0, 27, 27, -9, -9, -9, 27, -9, 27⟩
def e576V_8 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 54, -18, -18, 54, -18, 18, 18, -27, -27, 9, 9, 9, -27, 9, -27⟩
def e576V_9 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 48, -16, 16, -48, 0, 16, -16, -48, 48, -16, 16, 0, 16, 0, -16⟩
def e576V_10 : Vec27 := ⟨96, -96, 0, 0, 0, 0, 48, -48, 0, 0, 0, 0, 24, -8, 8, -24, 0, -16, 16, 12, -12, 4, -4, -12, 20, 12, -20⟩
def e576V (a : Fin 11) : Vec27 :=
  match a.val with
  | 0 => e576V_0
  | 1 => e576V_1
  | 2 => e576V_2
  | 3 => e576V_3
  | 4 => e576V_4
  | 5 => e576V_5
  | 6 => e576V_6
  | 7 => e576V_7
  | 8 => e576V_8
  | 9 => e576V_9
  | _ => e576V_10
private theorem emul_0_0 : mul27V e576V_0 e576V_0 = scale27V 576 e576V_0 := rfl
private theorem emul_0_1 : mul27V e576V_0 e576V_1 = zero27V := rfl
private theorem emul_0_2 : mul27V e576V_0 e576V_2 = zero27V := rfl
private theorem emul_0_3 : mul27V e576V_0 e576V_3 = zero27V := rfl
private theorem emul_0_4 : mul27V e576V_0 e576V_4 = zero27V := rfl
private theorem emul_0_5 : mul27V e576V_0 e576V_5 = zero27V := rfl
private theorem emul_0_6 : mul27V e576V_0 e576V_6 = zero27V := rfl
private theorem emul_0_7 : mul27V e576V_0 e576V_7 = zero27V := rfl
private theorem emul_0_8 : mul27V e576V_0 e576V_8 = zero27V := rfl
private theorem emul_0_9 : mul27V e576V_0 e576V_9 = zero27V := rfl
private theorem emul_0_10 : mul27V e576V_0 e576V_10 = zero27V := rfl
private theorem emul_1_0 : mul27V e576V_1 e576V_0 = zero27V := rfl
private theorem emul_1_1 : mul27V e576V_1 e576V_1 = scale27V 576 e576V_1 := rfl
private theorem emul_1_2 : mul27V e576V_1 e576V_2 = zero27V := rfl
private theorem emul_1_3 : mul27V e576V_1 e576V_3 = zero27V := rfl
private theorem emul_1_4 : mul27V e576V_1 e576V_4 = zero27V := rfl
private theorem emul_1_5 : mul27V e576V_1 e576V_5 = zero27V := rfl
private theorem emul_1_6 : mul27V e576V_1 e576V_6 = zero27V := rfl
private theorem emul_1_7 : mul27V e576V_1 e576V_7 = zero27V := rfl
private theorem emul_1_8 : mul27V e576V_1 e576V_8 = zero27V := rfl
private theorem emul_1_9 : mul27V e576V_1 e576V_9 = zero27V := rfl
private theorem emul_1_10 : mul27V e576V_1 e576V_10 = zero27V := rfl
private theorem emul_2_0 : mul27V e576V_2 e576V_0 = zero27V := rfl
private theorem emul_2_1 : mul27V e576V_2 e576V_1 = zero27V := rfl
private theorem emul_2_2 : mul27V e576V_2 e576V_2 = scale27V 576 e576V_2 := rfl
private theorem emul_2_3 : mul27V e576V_2 e576V_3 = zero27V := rfl
private theorem emul_2_4 : mul27V e576V_2 e576V_4 = zero27V := rfl
private theorem emul_2_5 : mul27V e576V_2 e576V_5 = zero27V := rfl
private theorem emul_2_6 : mul27V e576V_2 e576V_6 = zero27V := rfl
private theorem emul_2_7 : mul27V e576V_2 e576V_7 = zero27V := rfl
private theorem emul_2_8 : mul27V e576V_2 e576V_8 = zero27V := rfl
private theorem emul_2_9 : mul27V e576V_2 e576V_9 = zero27V := rfl
private theorem emul_2_10 : mul27V e576V_2 e576V_10 = zero27V := rfl
private theorem emul_3_0 : mul27V e576V_3 e576V_0 = zero27V := rfl
private theorem emul_3_1 : mul27V e576V_3 e576V_1 = zero27V := rfl
private theorem emul_3_2 : mul27V e576V_3 e576V_2 = zero27V := rfl
private theorem emul_3_3 : mul27V e576V_3 e576V_3 = scale27V 576 e576V_3 := rfl
private theorem emul_3_4 : mul27V e576V_3 e576V_4 = zero27V := rfl
private theorem emul_3_5 : mul27V e576V_3 e576V_5 = zero27V := rfl
private theorem emul_3_6 : mul27V e576V_3 e576V_6 = zero27V := rfl
private theorem emul_3_7 : mul27V e576V_3 e576V_7 = zero27V := rfl
private theorem emul_3_8 : mul27V e576V_3 e576V_8 = zero27V := rfl
private theorem emul_3_9 : mul27V e576V_3 e576V_9 = zero27V := rfl
private theorem emul_3_10 : mul27V e576V_3 e576V_10 = zero27V := rfl
private theorem emul_4_0 : mul27V e576V_4 e576V_0 = zero27V := rfl
private theorem emul_4_1 : mul27V e576V_4 e576V_1 = zero27V := rfl
private theorem emul_4_2 : mul27V e576V_4 e576V_2 = zero27V := rfl
private theorem emul_4_3 : mul27V e576V_4 e576V_3 = zero27V := rfl
private theorem emul_4_4 : mul27V e576V_4 e576V_4 = scale27V 576 e576V_4 := rfl
private theorem emul_4_5 : mul27V e576V_4 e576V_5 = zero27V := rfl
private theorem emul_4_6 : mul27V e576V_4 e576V_6 = zero27V := rfl
private theorem emul_4_7 : mul27V e576V_4 e576V_7 = zero27V := rfl
private theorem emul_4_8 : mul27V e576V_4 e576V_8 = zero27V := rfl
private theorem emul_4_9 : mul27V e576V_4 e576V_9 = zero27V := rfl
private theorem emul_4_10 : mul27V e576V_4 e576V_10 = zero27V := rfl
private theorem emul_5_0 : mul27V e576V_5 e576V_0 = zero27V := rfl
private theorem emul_5_1 : mul27V e576V_5 e576V_1 = zero27V := rfl
private theorem emul_5_2 : mul27V e576V_5 e576V_2 = zero27V := rfl
private theorem emul_5_3 : mul27V e576V_5 e576V_3 = zero27V := rfl
private theorem emul_5_4 : mul27V e576V_5 e576V_4 = zero27V := rfl
private theorem emul_5_5 : mul27V e576V_5 e576V_5 = scale27V 576 e576V_5 := rfl
private theorem emul_5_6 : mul27V e576V_5 e576V_6 = zero27V := rfl
private theorem emul_5_7 : mul27V e576V_5 e576V_7 = zero27V := rfl
private theorem emul_5_8 : mul27V e576V_5 e576V_8 = zero27V := rfl
private theorem emul_5_9 : mul27V e576V_5 e576V_9 = zero27V := rfl
private theorem emul_5_10 : mul27V e576V_5 e576V_10 = zero27V := rfl
private theorem emul_6_0 : mul27V e576V_6 e576V_0 = zero27V := rfl
private theorem emul_6_1 : mul27V e576V_6 e576V_1 = zero27V := rfl
private theorem emul_6_2 : mul27V e576V_6 e576V_2 = zero27V := rfl
private theorem emul_6_3 : mul27V e576V_6 e576V_3 = zero27V := rfl
private theorem emul_6_4 : mul27V e576V_6 e576V_4 = zero27V := rfl
private theorem emul_6_5 : mul27V e576V_6 e576V_5 = zero27V := rfl
private theorem emul_6_6 : mul27V e576V_6 e576V_6 = scale27V 576 e576V_6 := rfl
private theorem emul_6_7 : mul27V e576V_6 e576V_7 = zero27V := rfl
private theorem emul_6_8 : mul27V e576V_6 e576V_8 = zero27V := rfl
private theorem emul_6_9 : mul27V e576V_6 e576V_9 = zero27V := rfl
private theorem emul_6_10 : mul27V e576V_6 e576V_10 = zero27V := rfl
private theorem emul_7_0 : mul27V e576V_7 e576V_0 = zero27V := rfl
private theorem emul_7_1 : mul27V e576V_7 e576V_1 = zero27V := rfl
private theorem emul_7_2 : mul27V e576V_7 e576V_2 = zero27V := rfl
private theorem emul_7_3 : mul27V e576V_7 e576V_3 = zero27V := rfl
private theorem emul_7_4 : mul27V e576V_7 e576V_4 = zero27V := rfl
private theorem emul_7_5 : mul27V e576V_7 e576V_5 = zero27V := rfl
private theorem emul_7_6 : mul27V e576V_7 e576V_6 = zero27V := rfl
private theorem emul_7_7 : mul27V e576V_7 e576V_7 = scale27V 576 e576V_7 := rfl
private theorem emul_7_8 : mul27V e576V_7 e576V_8 = zero27V := rfl
private theorem emul_7_9 : mul27V e576V_7 e576V_9 = zero27V := rfl
private theorem emul_7_10 : mul27V e576V_7 e576V_10 = zero27V := rfl
private theorem emul_8_0 : mul27V e576V_8 e576V_0 = zero27V := rfl
private theorem emul_8_1 : mul27V e576V_8 e576V_1 = zero27V := rfl
private theorem emul_8_2 : mul27V e576V_8 e576V_2 = zero27V := rfl
private theorem emul_8_3 : mul27V e576V_8 e576V_3 = zero27V := rfl
private theorem emul_8_4 : mul27V e576V_8 e576V_4 = zero27V := rfl
private theorem emul_8_5 : mul27V e576V_8 e576V_5 = zero27V := rfl
private theorem emul_8_6 : mul27V e576V_8 e576V_6 = zero27V := rfl
private theorem emul_8_7 : mul27V e576V_8 e576V_7 = zero27V := rfl
private theorem emul_8_8 : mul27V e576V_8 e576V_8 = scale27V 576 e576V_8 := rfl
private theorem emul_8_9 : mul27V e576V_8 e576V_9 = zero27V := rfl
private theorem emul_8_10 : mul27V e576V_8 e576V_10 = zero27V := rfl
private theorem emul_9_0 : mul27V e576V_9 e576V_0 = zero27V := rfl
private theorem emul_9_1 : mul27V e576V_9 e576V_1 = zero27V := rfl
private theorem emul_9_2 : mul27V e576V_9 e576V_2 = zero27V := rfl
private theorem emul_9_3 : mul27V e576V_9 e576V_3 = zero27V := rfl
private theorem emul_9_4 : mul27V e576V_9 e576V_4 = zero27V := rfl
private theorem emul_9_5 : mul27V e576V_9 e576V_5 = zero27V := rfl
private theorem emul_9_6 : mul27V e576V_9 e576V_6 = zero27V := rfl
private theorem emul_9_7 : mul27V e576V_9 e576V_7 = zero27V := rfl
private theorem emul_9_8 : mul27V e576V_9 e576V_8 = zero27V := rfl
private theorem emul_9_9 : mul27V e576V_9 e576V_9 = scale27V 576 e576V_9 := rfl
private theorem emul_9_10 : mul27V e576V_9 e576V_10 = zero27V := rfl
private theorem emul_10_0 : mul27V e576V_10 e576V_0 = zero27V := rfl
private theorem emul_10_1 : mul27V e576V_10 e576V_1 = zero27V := rfl
private theorem emul_10_2 : mul27V e576V_10 e576V_2 = zero27V := rfl
private theorem emul_10_3 : mul27V e576V_10 e576V_3 = zero27V := rfl
private theorem emul_10_4 : mul27V e576V_10 e576V_4 = zero27V := rfl
private theorem emul_10_5 : mul27V e576V_10 e576V_5 = zero27V := rfl
private theorem emul_10_6 : mul27V e576V_10 e576V_6 = zero27V := rfl
private theorem emul_10_7 : mul27V e576V_10 e576V_7 = zero27V := rfl
private theorem emul_10_8 : mul27V e576V_10 e576V_8 = zero27V := rfl
private theorem emul_10_9 : mul27V e576V_10 e576V_9 = zero27V := rfl
private theorem emul_10_10 : mul27V e576V_10 e576V_10 = scale27V 576 e576V_10 := rfl
private def id576V : Vec27 := ⟨576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private theorem e576_sum_id : (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V e576V_0 e576V_1) e576V_2) e576V_3) e576V_4) e576V_5) e576V_6) e576V_7) e576V_8) e576V_9) e576V_10) = id576V := rfl
def e576Trace (v : Vec27) : Int := 24 * v.f0 + 96 * v.f12
def expectedDims : List Int := [4, 6, 12, 24, 2, 4, 16, 27, 9, 8, 8]
theorem thm05_wf4_11_central_idempotents_full_120x120 :
    (∀ a b : Fin 11, ∀ r c : Fin 120,
      matMul120 (matOf27 (v2fn (e576V a))) (matOf27 (v2fn (e576V b))) r c =
      if a = b then 576 * matOf27 (v2fn (e576V a)) r c else 0) ∧
    (∀ o : Nat, v2fn e576V_0 o + v2fn e576V_1 o + v2fn e576V_2 o + v2fn e576V_3 o + v2fn e576V_4 o + v2fn e576V_5 o + v2fn e576V_6 o + v2fn e576V_7 o + v2fn e576V_8 o + v2fn e576V_9 o + v2fn e576V_10 o = v2fn id576V o) ∧
    ([e576Trace e576V_0, e576Trace e576V_1, e576Trace e576V_2, e576Trace e576V_3, e576Trace e576V_4, e576Trace e576V_5, e576Trace e576V_6, e576Trace e576V_7, e576Trace e576V_8, e576Trace e576V_9, e576Trace e576V_10] = expectedDims.map (fun d => 576 * d)) ∧
    (expectedDims.foldl (· + ·) 0 = 120) := by
  refine ⟨?_, ?_, rfl, rfl⟩
  · intro a b r c
    have hzero : ∀ r c : Fin 120, matOf27 (v2fn zero27V) r c = 0 := fun r c => v2fn_zero27V _
    rcases a with ⟨av, hav⟩; rcases b with ⟨bv, hbv⟩
    match av, hav, bv, hbv with
    | 0, _, 0, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_0 e576V_0 576 emul_0_0 emul_0_0 r c
    | 0, ha, 1, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_1 = scale27V 1 zero27V := emul_0_1
      have hz' : mul27V e576V_1 e576V_0 = scale27V 1 zero27V := emul_1_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 2, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_2 = scale27V 1 zero27V := emul_0_2
      have hz' : mul27V e576V_2 e576V_0 = scale27V 1 zero27V := emul_2_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 3, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_3 = scale27V 1 zero27V := emul_0_3
      have hz' : mul27V e576V_3 e576V_0 = scale27V 1 zero27V := emul_3_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 4, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_4 = scale27V 1 zero27V := emul_0_4
      have hz' : mul27V e576V_4 e576V_0 = scale27V 1 zero27V := emul_4_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 5, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_5 = scale27V 1 zero27V := emul_0_5
      have hz' : mul27V e576V_5 e576V_0 = scale27V 1 zero27V := emul_5_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 6, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_6 = scale27V 1 zero27V := emul_0_6
      have hz' : mul27V e576V_6 e576V_0 = scale27V 1 zero27V := emul_6_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 7, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_7 = scale27V 1 zero27V := emul_0_7
      have hz' : mul27V e576V_7 e576V_0 = scale27V 1 zero27V := emul_7_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 8, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_8 = scale27V 1 zero27V := emul_0_8
      have hz' : mul27V e576V_8 e576V_0 = scale27V 1 zero27V := emul_8_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 9, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_9 = scale27V 1 zero27V := emul_0_9
      have hz' : mul27V e576V_9 e576V_0 = scale27V 1 zero27V := emul_9_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 0, ha, 10, hb =>
      have hne : (⟨0, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_0 e576V_10 = scale27V 1 zero27V := emul_0_10
      have hz' : mul27V e576V_10 e576V_0 = scale27V 1 zero27V := emul_10_0
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_0 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 0, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_0 = scale27V 1 zero27V := emul_1_0
      have hz' : mul27V e576V_0 e576V_1 = scale27V 1 zero27V := emul_0_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, _, 1, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_1 e576V_1 576 emul_1_1 emul_1_1 r c
    | 1, ha, 2, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_2 = scale27V 1 zero27V := emul_1_2
      have hz' : mul27V e576V_2 e576V_1 = scale27V 1 zero27V := emul_2_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 3, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_3 = scale27V 1 zero27V := emul_1_3
      have hz' : mul27V e576V_3 e576V_1 = scale27V 1 zero27V := emul_3_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 4, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_4 = scale27V 1 zero27V := emul_1_4
      have hz' : mul27V e576V_4 e576V_1 = scale27V 1 zero27V := emul_4_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 5, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_5 = scale27V 1 zero27V := emul_1_5
      have hz' : mul27V e576V_5 e576V_1 = scale27V 1 zero27V := emul_5_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 6, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_6 = scale27V 1 zero27V := emul_1_6
      have hz' : mul27V e576V_6 e576V_1 = scale27V 1 zero27V := emul_6_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 7, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_7 = scale27V 1 zero27V := emul_1_7
      have hz' : mul27V e576V_7 e576V_1 = scale27V 1 zero27V := emul_7_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 8, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_8 = scale27V 1 zero27V := emul_1_8
      have hz' : mul27V e576V_8 e576V_1 = scale27V 1 zero27V := emul_8_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 9, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_9 = scale27V 1 zero27V := emul_1_9
      have hz' : mul27V e576V_9 e576V_1 = scale27V 1 zero27V := emul_9_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 1, ha, 10, hb =>
      have hne : (⟨1, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_1 e576V_10 = scale27V 1 zero27V := emul_1_10
      have hz' : mul27V e576V_10 e576V_1 = scale27V 1 zero27V := emul_10_1
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_1 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 0, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_0 = scale27V 1 zero27V := emul_2_0
      have hz' : mul27V e576V_0 e576V_2 = scale27V 1 zero27V := emul_0_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 1, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_1 = scale27V 1 zero27V := emul_2_1
      have hz' : mul27V e576V_1 e576V_2 = scale27V 1 zero27V := emul_1_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, _, 2, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_2 e576V_2 576 emul_2_2 emul_2_2 r c
    | 2, ha, 3, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_3 = scale27V 1 zero27V := emul_2_3
      have hz' : mul27V e576V_3 e576V_2 = scale27V 1 zero27V := emul_3_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 4, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_4 = scale27V 1 zero27V := emul_2_4
      have hz' : mul27V e576V_4 e576V_2 = scale27V 1 zero27V := emul_4_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 5, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_5 = scale27V 1 zero27V := emul_2_5
      have hz' : mul27V e576V_5 e576V_2 = scale27V 1 zero27V := emul_5_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 6, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_6 = scale27V 1 zero27V := emul_2_6
      have hz' : mul27V e576V_6 e576V_2 = scale27V 1 zero27V := emul_6_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 7, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_7 = scale27V 1 zero27V := emul_2_7
      have hz' : mul27V e576V_7 e576V_2 = scale27V 1 zero27V := emul_7_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 8, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_8 = scale27V 1 zero27V := emul_2_8
      have hz' : mul27V e576V_8 e576V_2 = scale27V 1 zero27V := emul_8_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 9, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_9 = scale27V 1 zero27V := emul_2_9
      have hz' : mul27V e576V_9 e576V_2 = scale27V 1 zero27V := emul_9_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 2, ha, 10, hb =>
      have hne : (⟨2, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_2 e576V_10 = scale27V 1 zero27V := emul_2_10
      have hz' : mul27V e576V_10 e576V_2 = scale27V 1 zero27V := emul_10_2
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_2 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 0, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_0 = scale27V 1 zero27V := emul_3_0
      have hz' : mul27V e576V_0 e576V_3 = scale27V 1 zero27V := emul_0_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 1, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_1 = scale27V 1 zero27V := emul_3_1
      have hz' : mul27V e576V_1 e576V_3 = scale27V 1 zero27V := emul_1_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 2, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_2 = scale27V 1 zero27V := emul_3_2
      have hz' : mul27V e576V_2 e576V_3 = scale27V 1 zero27V := emul_2_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, _, 3, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_3 e576V_3 576 emul_3_3 emul_3_3 r c
    | 3, ha, 4, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_4 = scale27V 1 zero27V := emul_3_4
      have hz' : mul27V e576V_4 e576V_3 = scale27V 1 zero27V := emul_4_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 5, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_5 = scale27V 1 zero27V := emul_3_5
      have hz' : mul27V e576V_5 e576V_3 = scale27V 1 zero27V := emul_5_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 6, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_6 = scale27V 1 zero27V := emul_3_6
      have hz' : mul27V e576V_6 e576V_3 = scale27V 1 zero27V := emul_6_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 7, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_7 = scale27V 1 zero27V := emul_3_7
      have hz' : mul27V e576V_7 e576V_3 = scale27V 1 zero27V := emul_7_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 8, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_8 = scale27V 1 zero27V := emul_3_8
      have hz' : mul27V e576V_8 e576V_3 = scale27V 1 zero27V := emul_8_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 9, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_9 = scale27V 1 zero27V := emul_3_9
      have hz' : mul27V e576V_9 e576V_3 = scale27V 1 zero27V := emul_9_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 3, ha, 10, hb =>
      have hne : (⟨3, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_3 e576V_10 = scale27V 1 zero27V := emul_3_10
      have hz' : mul27V e576V_10 e576V_3 = scale27V 1 zero27V := emul_10_3
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_3 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 0, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_0 = scale27V 1 zero27V := emul_4_0
      have hz' : mul27V e576V_0 e576V_4 = scale27V 1 zero27V := emul_0_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 1, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_1 = scale27V 1 zero27V := emul_4_1
      have hz' : mul27V e576V_1 e576V_4 = scale27V 1 zero27V := emul_1_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 2, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_2 = scale27V 1 zero27V := emul_4_2
      have hz' : mul27V e576V_2 e576V_4 = scale27V 1 zero27V := emul_2_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 3, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_3 = scale27V 1 zero27V := emul_4_3
      have hz' : mul27V e576V_3 e576V_4 = scale27V 1 zero27V := emul_3_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, _, 4, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_4 e576V_4 576 emul_4_4 emul_4_4 r c
    | 4, ha, 5, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_5 = scale27V 1 zero27V := emul_4_5
      have hz' : mul27V e576V_5 e576V_4 = scale27V 1 zero27V := emul_5_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 6, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_6 = scale27V 1 zero27V := emul_4_6
      have hz' : mul27V e576V_6 e576V_4 = scale27V 1 zero27V := emul_6_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 7, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_7 = scale27V 1 zero27V := emul_4_7
      have hz' : mul27V e576V_7 e576V_4 = scale27V 1 zero27V := emul_7_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 8, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_8 = scale27V 1 zero27V := emul_4_8
      have hz' : mul27V e576V_8 e576V_4 = scale27V 1 zero27V := emul_8_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 9, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_9 = scale27V 1 zero27V := emul_4_9
      have hz' : mul27V e576V_9 e576V_4 = scale27V 1 zero27V := emul_9_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 4, ha, 10, hb =>
      have hne : (⟨4, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_4 e576V_10 = scale27V 1 zero27V := emul_4_10
      have hz' : mul27V e576V_10 e576V_4 = scale27V 1 zero27V := emul_10_4
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_4 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 0, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_0 = scale27V 1 zero27V := emul_5_0
      have hz' : mul27V e576V_0 e576V_5 = scale27V 1 zero27V := emul_0_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 1, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_1 = scale27V 1 zero27V := emul_5_1
      have hz' : mul27V e576V_1 e576V_5 = scale27V 1 zero27V := emul_1_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 2, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_2 = scale27V 1 zero27V := emul_5_2
      have hz' : mul27V e576V_2 e576V_5 = scale27V 1 zero27V := emul_2_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 3, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_3 = scale27V 1 zero27V := emul_5_3
      have hz' : mul27V e576V_3 e576V_5 = scale27V 1 zero27V := emul_3_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 4, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_4 = scale27V 1 zero27V := emul_5_4
      have hz' : mul27V e576V_4 e576V_5 = scale27V 1 zero27V := emul_4_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, _, 5, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_5 e576V_5 576 emul_5_5 emul_5_5 r c
    | 5, ha, 6, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_6 = scale27V 1 zero27V := emul_5_6
      have hz' : mul27V e576V_6 e576V_5 = scale27V 1 zero27V := emul_6_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 7, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_7 = scale27V 1 zero27V := emul_5_7
      have hz' : mul27V e576V_7 e576V_5 = scale27V 1 zero27V := emul_7_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 8, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_8 = scale27V 1 zero27V := emul_5_8
      have hz' : mul27V e576V_8 e576V_5 = scale27V 1 zero27V := emul_8_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 9, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_9 = scale27V 1 zero27V := emul_5_9
      have hz' : mul27V e576V_9 e576V_5 = scale27V 1 zero27V := emul_9_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 5, ha, 10, hb =>
      have hne : (⟨5, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_5 e576V_10 = scale27V 1 zero27V := emul_5_10
      have hz' : mul27V e576V_10 e576V_5 = scale27V 1 zero27V := emul_10_5
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_5 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 0, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_0 = scale27V 1 zero27V := emul_6_0
      have hz' : mul27V e576V_0 e576V_6 = scale27V 1 zero27V := emul_0_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 1, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_1 = scale27V 1 zero27V := emul_6_1
      have hz' : mul27V e576V_1 e576V_6 = scale27V 1 zero27V := emul_1_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 2, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_2 = scale27V 1 zero27V := emul_6_2
      have hz' : mul27V e576V_2 e576V_6 = scale27V 1 zero27V := emul_2_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 3, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_3 = scale27V 1 zero27V := emul_6_3
      have hz' : mul27V e576V_3 e576V_6 = scale27V 1 zero27V := emul_3_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 4, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_4 = scale27V 1 zero27V := emul_6_4
      have hz' : mul27V e576V_4 e576V_6 = scale27V 1 zero27V := emul_4_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 5, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_5 = scale27V 1 zero27V := emul_6_5
      have hz' : mul27V e576V_5 e576V_6 = scale27V 1 zero27V := emul_5_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, _, 6, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_6 e576V_6 576 emul_6_6 emul_6_6 r c
    | 6, ha, 7, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_7 = scale27V 1 zero27V := emul_6_7
      have hz' : mul27V e576V_7 e576V_6 = scale27V 1 zero27V := emul_7_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 8, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_8 = scale27V 1 zero27V := emul_6_8
      have hz' : mul27V e576V_8 e576V_6 = scale27V 1 zero27V := emul_8_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 9, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_9 = scale27V 1 zero27V := emul_6_9
      have hz' : mul27V e576V_9 e576V_6 = scale27V 1 zero27V := emul_9_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 6, ha, 10, hb =>
      have hne : (⟨6, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_6 e576V_10 = scale27V 1 zero27V := emul_6_10
      have hz' : mul27V e576V_10 e576V_6 = scale27V 1 zero27V := emul_10_6
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_6 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 0, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_0 = scale27V 1 zero27V := emul_7_0
      have hz' : mul27V e576V_0 e576V_7 = scale27V 1 zero27V := emul_0_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 1, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_1 = scale27V 1 zero27V := emul_7_1
      have hz' : mul27V e576V_1 e576V_7 = scale27V 1 zero27V := emul_1_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 2, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_2 = scale27V 1 zero27V := emul_7_2
      have hz' : mul27V e576V_2 e576V_7 = scale27V 1 zero27V := emul_2_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 3, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_3 = scale27V 1 zero27V := emul_7_3
      have hz' : mul27V e576V_3 e576V_7 = scale27V 1 zero27V := emul_3_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 4, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_4 = scale27V 1 zero27V := emul_7_4
      have hz' : mul27V e576V_4 e576V_7 = scale27V 1 zero27V := emul_4_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 5, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_5 = scale27V 1 zero27V := emul_7_5
      have hz' : mul27V e576V_5 e576V_7 = scale27V 1 zero27V := emul_5_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 6, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_6 = scale27V 1 zero27V := emul_7_6
      have hz' : mul27V e576V_6 e576V_7 = scale27V 1 zero27V := emul_6_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, _, 7, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_7 e576V_7 576 emul_7_7 emul_7_7 r c
    | 7, ha, 8, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_8 = scale27V 1 zero27V := emul_7_8
      have hz' : mul27V e576V_8 e576V_7 = scale27V 1 zero27V := emul_8_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 9, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_9 = scale27V 1 zero27V := emul_7_9
      have hz' : mul27V e576V_9 e576V_7 = scale27V 1 zero27V := emul_9_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 7, ha, 10, hb =>
      have hne : (⟨7, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_7 e576V_10 = scale27V 1 zero27V := emul_7_10
      have hz' : mul27V e576V_10 e576V_7 = scale27V 1 zero27V := emul_10_7
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_7 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 0, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_0 = scale27V 1 zero27V := emul_8_0
      have hz' : mul27V e576V_0 e576V_8 = scale27V 1 zero27V := emul_0_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 1, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_1 = scale27V 1 zero27V := emul_8_1
      have hz' : mul27V e576V_1 e576V_8 = scale27V 1 zero27V := emul_1_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 2, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_2 = scale27V 1 zero27V := emul_8_2
      have hz' : mul27V e576V_2 e576V_8 = scale27V 1 zero27V := emul_2_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 3, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_3 = scale27V 1 zero27V := emul_8_3
      have hz' : mul27V e576V_3 e576V_8 = scale27V 1 zero27V := emul_3_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 4, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_4 = scale27V 1 zero27V := emul_8_4
      have hz' : mul27V e576V_4 e576V_8 = scale27V 1 zero27V := emul_4_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 5, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_5 = scale27V 1 zero27V := emul_8_5
      have hz' : mul27V e576V_5 e576V_8 = scale27V 1 zero27V := emul_5_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 6, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_6 = scale27V 1 zero27V := emul_8_6
      have hz' : mul27V e576V_6 e576V_8 = scale27V 1 zero27V := emul_6_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 7, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_7 = scale27V 1 zero27V := emul_8_7
      have hz' : mul27V e576V_7 e576V_8 = scale27V 1 zero27V := emul_7_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, _, 8, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_8 e576V_8 576 emul_8_8 emul_8_8 r c
    | 8, ha, 9, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_9 = scale27V 1 zero27V := emul_8_9
      have hz' : mul27V e576V_9 e576V_8 = scale27V 1 zero27V := emul_9_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 8, ha, 10, hb =>
      have hne : (⟨8, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_8 e576V_10 = scale27V 1 zero27V := emul_8_10
      have hz' : mul27V e576V_10 e576V_8 = scale27V 1 zero27V := emul_10_8
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_8 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 0, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_0 = scale27V 1 zero27V := emul_9_0
      have hz' : mul27V e576V_0 e576V_9 = scale27V 1 zero27V := emul_0_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 1, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_1 = scale27V 1 zero27V := emul_9_1
      have hz' : mul27V e576V_1 e576V_9 = scale27V 1 zero27V := emul_1_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 2, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_2 = scale27V 1 zero27V := emul_9_2
      have hz' : mul27V e576V_2 e576V_9 = scale27V 1 zero27V := emul_2_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 3, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_3 = scale27V 1 zero27V := emul_9_3
      have hz' : mul27V e576V_3 e576V_9 = scale27V 1 zero27V := emul_3_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 4, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_4 = scale27V 1 zero27V := emul_9_4
      have hz' : mul27V e576V_4 e576V_9 = scale27V 1 zero27V := emul_4_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 5, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_5 = scale27V 1 zero27V := emul_9_5
      have hz' : mul27V e576V_5 e576V_9 = scale27V 1 zero27V := emul_5_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 6, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_6 = scale27V 1 zero27V := emul_9_6
      have hz' : mul27V e576V_6 e576V_9 = scale27V 1 zero27V := emul_6_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 7, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_7 = scale27V 1 zero27V := emul_9_7
      have hz' : mul27V e576V_7 e576V_9 = scale27V 1 zero27V := emul_7_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, ha, 8, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_8 = scale27V 1 zero27V := emul_9_8
      have hz' : mul27V e576V_8 e576V_9 = scale27V 1 zero27V := emul_8_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 9, _, 9, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_9 e576V_9 576 emul_9_9 emul_9_9 r c
    | 9, ha, 10, hb =>
      have hne : (⟨9, ha⟩ : Fin 11) ≠ ⟨10, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_9 e576V_10 = scale27V 1 zero27V := emul_9_10
      have hz' : mul27V e576V_10 e576V_9 = scale27V 1 zero27V := emul_10_9
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_9 e576V_10 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 0, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨0, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_0 = scale27V 1 zero27V := emul_10_0
      have hz' : mul27V e576V_0 e576V_10 = scale27V 1 zero27V := emul_0_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_0 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 1, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨1, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_1 = scale27V 1 zero27V := emul_10_1
      have hz' : mul27V e576V_1 e576V_10 = scale27V 1 zero27V := emul_1_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_1 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 2, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨2, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_2 = scale27V 1 zero27V := emul_10_2
      have hz' : mul27V e576V_2 e576V_10 = scale27V 1 zero27V := emul_2_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_2 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 3, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨3, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_3 = scale27V 1 zero27V := emul_10_3
      have hz' : mul27V e576V_3 e576V_10 = scale27V 1 zero27V := emul_3_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_3 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 4, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨4, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_4 = scale27V 1 zero27V := emul_10_4
      have hz' : mul27V e576V_4 e576V_10 = scale27V 1 zero27V := emul_4_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_4 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 5, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨5, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_5 = scale27V 1 zero27V := emul_10_5
      have hz' : mul27V e576V_5 e576V_10 = scale27V 1 zero27V := emul_5_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_5 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 6, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨6, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_6 = scale27V 1 zero27V := emul_10_6
      have hz' : mul27V e576V_6 e576V_10 = scale27V 1 zero27V := emul_6_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_6 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 7, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨7, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_7 = scale27V 1 zero27V := emul_10_7
      have hz' : mul27V e576V_7 e576V_10 = scale27V 1 zero27V := emul_7_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_7 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 8, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨8, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_8 = scale27V 1 zero27V := emul_10_8
      have hz' : mul27V e576V_8 e576V_10 = scale27V 1 zero27V := emul_8_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_8 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, ha, 9, hb =>
      have hne : (⟨10, ha⟩ : Fin 11) ≠ ⟨9, hb⟩ := by intro h; cases h
      have hz : mul27V e576V_10 e576V_9 = scale27V 1 zero27V := emul_10_9
      have hz' : mul27V e576V_9 e576V_10 = scale27V 1 zero27V := emul_9_10
      simp only [hne, ite_false, e576V]; rw [thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_9 zero27V 1 hz hz' r c, hzero]; rfl
    | 10, _, 10, _ => simp only [ite_true, e576V]; exact thm02_wf4_commutant_full_120x120_bridge e576V_10 e576V_10 e576V_10 576 emul_10_10 emul_10_10 r c
    | _ + 11, h, _, _ => omega
    | _, _, _ + 11, h => omega
  · intro o; have h := congrArg (fun v => v2fn v o) e576_sum_id; simp only [v2fn_add27V] at h; exact h

-- THEOREM 6: Exact Laurent Gram identity 6(72 I_12 - H_alt) = Z^dag (6 G_upp) Z
theorem thm06_laurent_gram_identity_upper_72 :
    ∀ i j : Fin 12, gramLaurentEntry upp6V i.val j.val = targetUpp6Entry i.val j.val := by
  intro i j; have h := gram_all3_eq i j; rw [gramTriple_eq] at h; exact congrArg (fun t => t.2.1) h

-- THEOREM 7: Universal full 120 x 120 PSD of 8 G_low across all 11 isotypic blocks
def hLow_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 28, 28, -28, -28, 0, 0, 0, 14, -14, -14, 14, -14, -14, 14, 14⟩
private theorem proj_hLow_0 : mul27V e576V_0 low8V = scale27V 24 hLow_0 := rfl
private theorem proj_hLow_0' : mul27V low8V e576V_0 = scale27V 24 hLow_0 := rfl
private theorem minpoly_hLow_0 : scale27V 1 (mul27V hLow_0 hLow_0) = scale27V 672 hLow_0 := rfl
def tLow_0_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 0, 0, 0, 1, -1, -1, 1, -1, -1, 1, 1⟩
private theorem sos_hLow_0 : scale27V 24 hLow_0 = scale27V 7 (mul27V tLow_0_0 tLow_0_0) := rfl
private theorem psd_hLow_0 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_0)) x :=
  psd_of_sq1 hLow_0 tLow_0_0 24 7 (by omega) (by omega) sos_hLow_0 x
def hLow_1 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 42, -14, -14, 42, 14, -14, -14, 42, 42, -14, -14, 14, -14, 14, -14⟩
private theorem proj_hLow_1 : mul27V e576V_1 low8V = scale27V 24 hLow_1 := rfl
private theorem proj_hLow_1' : mul27V low8V e576V_1 = scale27V 24 hLow_1 := rfl
private theorem minpoly_hLow_1 : scale27V 1 (mul27V hLow_1 hLow_1) = scale27V 672 hLow_1 := rfl
def tLow_1_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, -1, 3, 1, -1, -1, 3, 3, -1, -1, 1, -1, 1, -1⟩
private theorem sos_hLow_1 : scale27V 24 hLow_1 = scale27V 7 (mul27V tLow_1_0 tLow_1_0) := rfl
private theorem psd_hLow_1 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_1)) x :=
  psd_of_sq1 hLow_1 tLow_1_0 24 7 (by omega) (by omega) sos_hLow_1 x
def hLow_2 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 12, -4, -4, 12, 4, -4, -4, -6, -6, 2, 2, -2, 2, -2, 2⟩
private theorem proj_hLow_2 : mul27V e576V_2 low8V = scale27V 24 hLow_2 := rfl
private theorem proj_hLow_2' : mul27V low8V e576V_2 = scale27V 24 hLow_2 := rfl
private theorem minpoly_hLow_2 : scale27V 1 (mul27V hLow_2 hLow_2) = scale27V 96 hLow_2 := rfl
def tLow_2_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, 2, -2, -2, -3, -3, 1, 1, -1, 1, -1, 1⟩
private theorem sos_hLow_2 : scale27V 24 hLow_2 = scale27V 1 (mul27V tLow_2_0 tLow_2_0) := rfl
private theorem psd_hLow_2 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_2)) x :=
  psd_of_sq1 hLow_2 tLow_2_0 24 1 (by omega) (by omega) sos_hLow_2 x
def hLow_3 : Vec27 := ⟨704, -704, 0, 0, 112, -112, -176, 176, -120, 120, 8, -8, 80, 0, 0, -80, 0, -40, 40, 16, -16, -12, 12, 32, -8, -32, 8⟩
private theorem proj_hLow_3 : mul27V e576V_3 low8V = scale27V 24 hLow_3 := rfl
private theorem proj_hLow_3' : mul27V low8V e576V_3 = scale27V 24 hLow_3 := rfl
private theorem minpoly_hLow_3 : add27V (scale27V 1 (mul27V (mul27V hLow_3 hLow_3) hLow_3)) (scale27V 513792 hLow_3) = add27V (scale27V 3072 (mul27V hLow_3 hLow_3)) (scale27V 34560 e576V_3) := rfl
def tLow_3_0 : Vec27 := ⟨38528, -38528, 0, 0, 6244, -6244, -9632, 9632, -6690, 6690, 446, -446, 4100, -120, 120, -4100, 0, -2110, 2110, 982, -982, -699, 699, 1694, -416, -1694, 416⟩
def tLow_3_1 : Vec27 := ⟨1472, -1472, 0, 0, 136, -136, -368, 368, -120, 120, -16, 16, 524, 228, -228, -524, 0, -148, 148, -95, 95, 45, -45, 143, -5, -143, 5⟩
def tLow_3_2 : Vec27 := ⟨240, -240, 0, 0, -84, 84, -60, 60, 90, -90, -6, 6, 324, 128, -128, -324, 0, -98, 98, -108, 108, 41, -41, 72, -26, -72, 26⟩
private theorem sos_hLow_3 : scale27V 595753392 hLow_3 = add27V (add27V (scale27V 64 (mul27V tLow_3_0 tLow_3_0)) (scale27V 3613 (mul27V tLow_3_1 tLow_3_1))) (scale27V 4460 (mul27V tLow_3_2 tLow_3_2)) := rfl
private theorem psd_hLow_3 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_3)) x :=
  psd_of_sq3 hLow_3 tLow_3_0 tLow_3_1 tLow_3_2 595753392 64 3613 4460 (by omega) (by omega) (by omega) (by omega) sos_hLow_3 x
def hLow_4 : Vec27 := ⟨400, 400, 12, 400, 12, 12, 400, 400, 12, 12, 12, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
private theorem proj_hLow_4 : mul27V e576V_4 low8V = scale27V 24 hLow_4 := rfl
private theorem proj_hLow_4' : mul27V low8V e576V_4 = scale27V 24 hLow_4 := rfl
private theorem minpoly_hLow_4 : add27V (scale27V 1 (mul27V hLow_4 hLow_4)) (scale27V 1024 e576V_4) = scale27V 9696 hLow_4 := rfl
def tLow_4_0 : Vec27 := ⟨400, 400, 12, 400, 12, 12, 400, 400, 12, 12, 12, 12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
def tLow_4_1 : Vec27 := ⟨4, 4, 0, 4, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
private theorem sos_hLow_4 : scale27V 9696 hLow_4 = add27V (scale27V 1 (mul27V tLow_4_0 tLow_4_0)) (scale27V 64 (mul27V tLow_4_1 tLow_4_1)) := rfl
private theorem psd_hLow_4 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_4)) x :=
  psd_of_sq2 hLow_4 tLow_4_0 tLow_4_1 9696 1 64 (by omega) (by omega) (by omega) sos_hLow_4 x
def hLow_5 : Vec27 := ⟨224, 224, 60, 224, 60, 60, -112, -112, -30, -30, -30, -30, 20, 20, 20, 20, 20, 20, 20, -10, -10, -10, -10, -10, -10, -10, -10⟩
private theorem proj_hLow_5 : mul27V e576V_5 low8V = scale27V 24 hLow_5 := rfl
private theorem proj_hLow_5' : mul27V low8V e576V_5 = scale27V 24 hLow_5 := rfl
private theorem minpoly_hLow_5 : add27V (scale27V 1 (mul27V hLow_5 hLow_5)) (scale27V 880 e576V_5) = scale27V 3648 hLow_5 := rfl
def tLow_5_0 : Vec27 := ⟨112, 112, 30, 112, 30, 30, -56, -56, -15, -15, -15, -15, 10, 10, 10, 10, 10, 10, 10, -5, -5, -5, -5, -5, -5, -5, -5⟩
def tLow_5_1 : Vec27 := ⟨8, 8, 0, 8, 0, 0, -4, -4, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1⟩
private theorem sos_hLow_5 : scale27V 3648 hLow_5 = add27V (scale27V 4 (mul27V tLow_5_0 tLow_5_0)) (scale27V 55 (mul27V tLow_5_1 tLow_5_1)) := rfl
private theorem psd_hLow_5 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_5)) x :=
  psd_of_sq2 hLow_5 tLow_5_0 tLow_5_1 3648 4 55 (by omega) (by omega) (by omega) sos_hLow_5 x
def hLow_6 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 72, -24, 24, -72, 0, 24, -24, 36, -36, 12, -12, 0, -12, 0, 12⟩
private theorem proj_hLow_6 : mul27V e576V_6 low8V = scale27V 24 hLow_6 := rfl
private theorem proj_hLow_6' : mul27V low8V e576V_6 = scale27V 24 hLow_6 := rfl
private theorem minpoly_hLow_6 : scale27V 1 (mul27V hLow_6 hLow_6) = scale27V 432 hLow_6 := rfl
def tLow_6_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, 2, -6, 0, 2, -2, 3, -3, 1, -1, 0, -1, 0, 1⟩
private theorem sos_hLow_6 : scale27V 3 hLow_6 = scale27V 1 (mul27V tLow_6_0 tLow_6_0) := rfl
private theorem psd_hLow_6 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_6)) x :=
  psd_of_sq1 hLow_6 tLow_6_0 3 1 (by omega) (by omega) sos_hLow_6 x
def hLow_7 : Vec27 := ⟨720, 720, -72, -240, 24, 24, 0, 0, -126, -126, 42, 42, 81, 9, 9, 81, -27, 9, 9, 63, 63, 3, 3, -21, 15, -21, 15⟩
private theorem proj_hLow_7 : mul27V e576V_7 low8V = scale27V 24 hLow_7 := rfl
private theorem proj_hLow_7' : mul27V low8V e576V_7 = scale27V 24 hLow_7 := rfl
private theorem minpoly_hLow_7 : add27V (scale27V 1 (mul27V (mul27V hLow_7 hLow_7) hLow_7)) (scale27V 700416 hLow_7) = add27V (scale27V 2784 (mul27V hLow_7 hLow_7)) (scale27V 52224 e576V_7) := rfl
def tLow_7_0 : Vec27 := ⟨17832, 17832, -1824, -5944, 608, 608, 0, 0, -3192, -3192, 1064, 1064, 1848, 160, 160, 1848, -616, 228, 228, 1545, 1545, 93, 93, -515, 329, -515, 329⟩
def tLow_7_1 : Vec27 := ⟨396, 396, 12, -132, -4, -4, 0, 0, -39, -39, 13, 13, 129, 65, 65, 129, -43, -11, -11, 60, 60, 4, 4, -20, 12, -20, 12⟩
def tLow_7_2 : Vec27 := ⟨216, 216, 48, -72, -16, -16, 0, 0, 84, 84, -28, -28, 294, 110, 110, 294, -98, -6, -6, 45, 45, -31, -31, -15, 77, -15, 77⟩
private theorem sos_hLow_7 : scale27V 150684800 hLow_7 = add27V (add27V (scale27V 87 (mul27V tLow_7_0 tLow_7_0)) (scale27V 26856 (mul27V tLow_7_1 tLow_7_1))) (scale27V 1938 (mul27V tLow_7_2 tLow_7_2)) := rfl
private theorem psd_hLow_7 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_7)) x :=
  psd_of_sq3 hLow_7 tLow_7_0 tLow_7_1 tLow_7_2 150684800 87 26856 1938 (by omega) (by omega) (by omega) (by omega) sos_hLow_7 x
def hLow_8 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 36, -12, -12, 36, -12, 12, 12, -18, -18, 6, 6, 6, -18, 6, -18⟩
private theorem proj_hLow_8 : mul27V e576V_8 low8V = scale27V 24 hLow_8 := rfl
private theorem proj_hLow_8' : mul27V low8V e576V_8 = scale27V 24 hLow_8 := rfl
private theorem minpoly_hLow_8 : scale27V 1 (mul27V hLow_8 hLow_8) = scale27V 384 hLow_8 := rfl
def tLow_8_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, -2, 2, 2, -3, -3, 1, 1, 1, -3, 1, -3⟩
private theorem sos_hLow_8 : scale27V 32 hLow_8 = scale27V 3 (mul27V tLow_8_0 tLow_8_0) := rfl
private theorem psd_hLow_8 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_8)) x :=
  psd_of_sq1 hLow_8 tLow_8_0 32 3 (by omega) (by omega) sos_hLow_8 x
def hLow_9 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private theorem proj_hLow_9 : mul27V e576V_9 low8V = scale27V 24 hLow_9 := rfl
private theorem proj_hLow_9' : mul27V low8V e576V_9 = scale27V 24 hLow_9 := rfl
private theorem minpoly_hLow_9 : hLow_9 = zero27V := rfl
private theorem psd_hLow_9 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_9)) x := by
  have hz : ∀ r c : Fin 120, matOf27 (v2fn hLow_9) r c = 0 := by
    intro r c; unfold matOf27 v2fn hLow_9; simp only [cond_zero]
  rw [quadForm120_ext hz x, quadForm120_zero]; omega
def hLow_10 : Vec27 := ⟨64, -64, 0, 0, -16, 16, 32, -32, -24, 24, -8, 8, 12, -4, 4, -12, 0, -8, 8, 6, -6, 2, -2, -6, 10, 6, -10⟩
private theorem proj_hLow_10 : mul27V e576V_10 low8V = scale27V 24 hLow_10 := rfl
private theorem proj_hLow_10' : mul27V low8V e576V_10 = scale27V 24 hLow_10 := rfl
private theorem minpoly_hLow_10 : scale27V 1 (mul27V hLow_10 hLow_10) = scale27V 672 hLow_10 := rfl
def tLow_10_0 : Vec27 := ⟨32, -32, 0, 0, -8, 8, 16, -16, -12, 12, -4, 4, 6, -2, 2, -6, 0, -4, 4, 3, -3, 1, -1, -3, 5, 3, -5⟩
private theorem sos_hLow_10 : scale27V 168 hLow_10 = scale27V 1 (mul27V tLow_10_0 tLow_10_0) := rfl
private theorem psd_hLow_10 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hLow_10)) x :=
  psd_of_sq1 hLow_10 tLow_10_0 168 1 (by omega) (by omega) sos_hLow_10 x
def hLowV (a : Fin 11) : Vec27 := match a.val with
  | 0 => hLow_0
  | 1 => hLow_1
  | 2 => hLow_2
  | 3 => hLow_3
  | 4 => hLow_4
  | 5 => hLow_5
  | 6 => hLow_6
  | 7 => hLow_7
  | 8 => hLow_8
  | 9 => hLow_9
  | _ => hLow_10
private theorem Low_sum_11 : scale27V 24 low8V = (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V hLow_0 hLow_1) hLow_2) hLow_3) hLow_4) hLow_5) hLow_6) hLow_7) hLow_8) hLow_9) hLow_10) := rfl
theorem thm07_global_lower_8_gram_psd_universal_120x120 :
    (∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matOf27 (v2fn low8V)) x) ∧
    (∀ a : Fin 11, ∀ r c : Fin 120, matMul120 (matOf27 (v2fn (e576V a))) (matOf27 (v2fn low8V)) r c = 24 * matOf27 (v2fn (hLowV a)) r c) ∧
    ((scale27V 1 (mul27V hLow_0 hLow_0) = scale27V 672 hLow_0) ∧ (scale27V 1 (mul27V hLow_1 hLow_1) = scale27V 672 hLow_1) ∧ (scale27V 1 (mul27V hLow_2 hLow_2) = scale27V 96 hLow_2) ∧ (add27V (scale27V 1 (mul27V (mul27V hLow_3 hLow_3) hLow_3)) (scale27V 513792 hLow_3) = add27V (scale27V 3072 (mul27V hLow_3 hLow_3)) (scale27V 34560 e576V_3)) ∧ (add27V (scale27V 1 (mul27V hLow_4 hLow_4)) (scale27V 1024 e576V_4) = scale27V 9696 hLow_4) ∧ (add27V (scale27V 1 (mul27V hLow_5 hLow_5)) (scale27V 880 e576V_5) = scale27V 3648 hLow_5) ∧ (scale27V 1 (mul27V hLow_6 hLow_6) = scale27V 432 hLow_6) ∧ (add27V (scale27V 1 (mul27V (mul27V hLow_7 hLow_7) hLow_7)) (scale27V 700416 hLow_7) = add27V (scale27V 2784 (mul27V hLow_7 hLow_7)) (scale27V 52224 e576V_7)) ∧ (scale27V 1 (mul27V hLow_8 hLow_8) = scale27V 384 hLow_8) ∧ (hLow_9 = zero27V) ∧ (scale27V 1 (mul27V hLow_10 hLow_10) = scale27V 672 hLow_10)) := by
  refine ⟨?_, ?_, ⟨minpoly_hLow_0, minpoly_hLow_1, minpoly_hLow_2, minpoly_hLow_3, minpoly_hLow_4, minpoly_hLow_5, minpoly_hLow_6, minpoly_hLow_7, minpoly_hLow_8, minpoly_hLow_9, minpoly_hLow_10⟩⟩
  · intro x
    apply int_nonneg_of_pos_mul (c := (24 : Int)) (by omega)
    rw [← quadForm120_scale 24 (matOf27 (v2fn low8V)) x]
    have heq : ∀ r c : Fin 120, 24 * matOf27 (v2fn low8V) r c = matOf27 (v2fn hLow_0) r c + matOf27 (v2fn hLow_1) r c + matOf27 (v2fn hLow_2) r c + matOf27 (v2fn hLow_3) r c + matOf27 (v2fn hLow_4) r c + matOf27 (v2fn hLow_5) r c + matOf27 (v2fn hLow_6) r c + matOf27 (v2fn hLow_7) r c + matOf27 (v2fn hLow_8) r c + matOf27 (v2fn hLow_9) r c + matOf27 (v2fn hLow_10) r c := by
      intro r c; unfold matOf27; rw [← v2fn_scale27V, Low_sum_11]; simp only [v2fn_add27V]
    rw [quadForm120_ext heq x]; repeat rw [quadForm120_add]
    have h0 := psd_hLow_0 x
    have h1 := psd_hLow_1 x
    have h2 := psd_hLow_2 x
    have h3 := psd_hLow_3 x
    have h4 := psd_hLow_4 x
    have h5 := psd_hLow_5 x
    have h6 := psd_hLow_6 x
    have h7 := psd_hLow_7 x
    have h8 := psd_hLow_8 x
    have h9 := psd_hLow_9 x
    have h10 := psd_hLow_10 x
    omega
  · intro a r c; rcases a with ⟨av, hav⟩; match av, hav with
    | 0, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_0 low8V hLow_0 24 proj_hLow_0 proj_hLow_0' r c
    | 1, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_1 low8V hLow_1 24 proj_hLow_1 proj_hLow_1' r c
    | 2, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_2 low8V hLow_2 24 proj_hLow_2 proj_hLow_2' r c
    | 3, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_3 low8V hLow_3 24 proj_hLow_3 proj_hLow_3' r c
    | 4, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_4 low8V hLow_4 24 proj_hLow_4 proj_hLow_4' r c
    | 5, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_5 low8V hLow_5 24 proj_hLow_5 proj_hLow_5' r c
    | 6, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_6 low8V hLow_6 24 proj_hLow_6 proj_hLow_6' r c
    | 7, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_7 low8V hLow_7 24 proj_hLow_7 proj_hLow_7' r c
    | 8, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_8 low8V hLow_8 24 proj_hLow_8 proj_hLow_8' r c
    | 9, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_9 low8V hLow_9 24 proj_hLow_9 proj_hLow_9' r c
    | 10, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_10 low8V hLow_10 24 proj_hLow_10 proj_hLow_10' r c
    | _ + 11, h => omega

-- THEOREM 8: Universal full 120 x 120 PSD of 6 G_upp across all 11 isotypic blocks
def hUpp_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 120, 120, -120, -120, 0, 0, 0, 60, -60, -60, 60, -60, -60, 60, 60⟩
private theorem proj_hUpp_0 : mul27V e576V_0 upp6V = scale27V 4 hUpp_0 := rfl
private theorem proj_hUpp_0' : mul27V upp6V e576V_0 = scale27V 4 hUpp_0 := rfl
private theorem minpoly_hUpp_0 : scale27V 1 (mul27V hUpp_0 hUpp_0) = scale27V 2880 hUpp_0 := rfl
def tUpp_0_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, -2, -2, 0, 0, 0, 1, -1, -1, 1, -1, -1, 1, 1⟩
private theorem sos_hUpp_0 : scale27V 4 hUpp_0 = scale27V 5 (mul27V tUpp_0_0 tUpp_0_0) := rfl
private theorem psd_hUpp_0 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_0)) x :=
  psd_of_sq1 hUpp_0 tUpp_0_0 4 5 (by omega) (by omega) sos_hUpp_0 x
def hUpp_1 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 234, -78, -78, 234, 78, -78, -78, 234, 234, -78, -78, 78, -78, 78, -78⟩
private theorem proj_hUpp_1 : mul27V e576V_1 upp6V = scale27V 4 hUpp_1 := rfl
private theorem proj_hUpp_1' : mul27V upp6V e576V_1 = scale27V 4 hUpp_1 := rfl
private theorem minpoly_hUpp_1 : scale27V 1 (mul27V hUpp_1 hUpp_1) = scale27V 3744 hUpp_1 := rfl
def tUpp_1_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, -1, 3, 1, -1, -1, 3, 3, -1, -1, 1, -1, 1, -1⟩
private theorem sos_hUpp_1 : scale27V 8 hUpp_1 = scale27V 13 (mul27V tUpp_1_0 tUpp_1_0) := rfl
private theorem psd_hUpp_1 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_1)) x :=
  psd_of_sq1 hUpp_1 tUpp_1_0 8 13 (by omega) (by omega) sos_hUpp_1 x
def hUpp_2 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 576, -192, -192, 576, 192, -192, -192, -288, -288, 96, 96, -96, 96, -96, 96⟩
private theorem proj_hUpp_2 : mul27V e576V_2 upp6V = scale27V 4 hUpp_2 := rfl
private theorem proj_hUpp_2' : mul27V upp6V e576V_2 = scale27V 4 hUpp_2 := rfl
private theorem minpoly_hUpp_2 : scale27V 1 (mul27V hUpp_2 hUpp_2) = scale27V 4608 hUpp_2 := rfl
def tUpp_2_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, 2, -2, -2, -3, -3, 1, 1, -1, 1, -1, 1⟩
private theorem sos_hUpp_2 : scale27V 1 hUpp_2 = scale27V 2 (mul27V tUpp_2_0 tUpp_2_0) := rfl
private theorem psd_hUpp_2 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_2)) x :=
  psd_of_sq1 hUpp_2 tUpp_2_0 1 2 (by omega) (by omega) sos_hUpp_2 x
def hUpp_3 : Vec27 := ⟨1152, -1152, 0, 0, -216, 216, -288, 288, 216, -216, 0, 0, 576, 320, -320, -576, 0, -128, 128, -36, 36, 44, -44, 180, 52, -180, -52⟩
private theorem proj_hUpp_3 : mul27V e576V_3 upp6V = scale27V 4 hUpp_3 := rfl
private theorem proj_hUpp_3' : mul27V upp6V e576V_3 = scale27V 4 hUpp_3 := rfl
private theorem minpoly_hUpp_3 : add27V (scale27V 1 (mul27V (mul27V hUpp_3 hUpp_3) hUpp_3)) (scale27V 28159488 hUpp_3) = add27V (scale27V 10368 (mul27V hUpp_3 hUpp_3)) (scale27V 21710592 e576V_3) := rfl
def tUpp_3_0 : Vec27 := ⟨85212, -85212, 0, 0, -18333, 18333, -21303, 21303, 18333, -18333, 0, 0, 42606, 25066, -25066, -42606, 0, -8770, 8770, -1485, 1485, 3211, -3211, 13707, 4937, -13707, -4937⟩
def tUpp_3_1 : Vec27 := ⟨5292, -5292, 0, 0, -810, 810, -1323, 1323, 594, -594, 216, -216, 2751, 1517, -1517, -2751, 0, -617, 617, -546, 546, 332, -332, 735, 118, -735, -118⟩
def tUpp_3_2 : Vec27 := ⟨576, -576, 0, 0, 54, -54, -144, 144, -54, 54, 0, 0, 288, 64, -64, -288, 0, -112, 112, -99, 99, 25, -25, 63, -49, -63, 49⟩
private theorem sos_hUpp_3 : scale27V 3284517654 hUpp_3 = add27V (add27V (scale27V 48 (mul27V tUpp_3_0 tUpp_3_0)) (scale27V 16994 (mul27V tUpp_3_1 tUpp_3_1))) (scale27V 236971 (mul27V tUpp_3_2 tUpp_3_2)) := rfl
private theorem psd_hUpp_3 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_3)) x :=
  psd_of_sq3 hUpp_3 tUpp_3_0 tUpp_3_1 tUpp_3_2 3284517654 48 16994 236971 (by omega) (by omega) (by omega) (by omega) sos_hUpp_3 x
def hUpp_4 : Vec27 := ⟨432, 432, -18, 432, -18, -18, 432, 432, -18, -18, -18, -18, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63, 63⟩
private theorem proj_hUpp_4 : mul27V e576V_4 upp6V = scale27V 4 hUpp_4 := rfl
private theorem proj_hUpp_4' : mul27V upp6V e576V_4 = scale27V 4 hUpp_4 := rfl
private theorem minpoly_hUpp_4 : add27V (scale27V 1 (mul27V hUpp_4 hUpp_4)) (scale27V 107568 e576V_4) = scale27V 16416 hUpp_4 := rfl
def tUpp_4_0 : Vec27 := ⟨48, 48, -2, 48, -2, -2, 48, 48, -2, -2, -2, -2, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7⟩
def tUpp_4_1 : Vec27 := ⟨4, 4, 0, 4, 0, 0, 4, 4, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1⟩
private theorem sos_hUpp_4 : scale27V 608 hUpp_4 = add27V (scale27V 3 (mul27V tUpp_4_0 tUpp_4_0)) (scale27V 249 (mul27V tUpp_4_1 tUpp_4_1)) := rfl
private theorem psd_hUpp_4 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_4)) x :=
  psd_of_sq2 hUpp_4 tUpp_4_0 tUpp_4_1 608 3 249 (by omega) (by omega) (by omega) sos_hUpp_4 x
def hUpp_5 : Vec27 := ⟨576, 576, -144, 576, -144, -144, -288, -288, 72, 72, 72, 72, 36, 36, 36, 36, 36, 36, 36, -18, -18, -18, -18, -18, -18, -18, -18⟩
private theorem proj_hUpp_5 : mul27V e576V_5 upp6V = scale27V 4 hUpp_5 := rfl
private theorem proj_hUpp_5' : mul27V upp6V e576V_5 = scale27V 4 hUpp_5 := rfl
private theorem minpoly_hUpp_5 : scale27V 1 (mul27V hUpp_5 hUpp_5) = scale27V 8640 hUpp_5 := rfl
def tUpp_5_0 : Vec27 := ⟨32, 32, -8, 32, -8, -8, -16, -16, 4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1⟩
private theorem sos_hUpp_5 : scale27V 80 hUpp_5 = scale27V 3 (mul27V tUpp_5_0 tUpp_5_0) := rfl
private theorem psd_hUpp_5 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_5)) x :=
  psd_of_sq1 hUpp_5 tUpp_5_0 80 3 (by omega) (by omega) sos_hUpp_5 x
def hUpp_6 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 672, -224, 224, -672, 0, 224, -224, 336, -336, 112, -112, 0, -112, 0, 112⟩
private theorem proj_hUpp_6 : mul27V e576V_6 upp6V = scale27V 4 hUpp_6 := rfl
private theorem proj_hUpp_6' : mul27V upp6V e576V_6 = scale27V 4 hUpp_6 := rfl
private theorem minpoly_hUpp_6 : scale27V 1 (mul27V hUpp_6 hUpp_6) = scale27V 4032 hUpp_6 := rfl
def tUpp_6_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, 2, -6, 0, 2, -2, 3, -3, 1, -1, 0, -1, 0, 1⟩
private theorem sos_hUpp_6 : scale27V 9 hUpp_6 = scale27V 28 (mul27V tUpp_6_0 tUpp_6_0) := rfl
private theorem psd_hUpp_6 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_6)) x :=
  psd_of_sq1 hUpp_6 tUpp_6_0 9 28 (by omega) (by omega) sos_hUpp_6 x
def hUpp_7 : Vec27 := ⟨1296, 1296, 162, -432, -54, -54, 0, 0, 162, 162, -54, -54, 891, 243, 243, 891, -297, 27, 27, 189, 189, -99, -99, -63, 261, -63, 261⟩
private theorem proj_hUpp_7 : mul27V e576V_7 upp6V = scale27V 4 hUpp_7 := rfl
private theorem proj_hUpp_7' : mul27V upp6V e576V_7 = scale27V 4 hUpp_7 := rfl
private theorem minpoly_hUpp_7 : add27V (scale27V 1 (mul27V (mul27V hUpp_7 hUpp_7) hUpp_7)) (scale27V 52835328 hUpp_7) = add27V (scale27V 12960 (mul27V hUpp_7 hUpp_7)) (scale27V 113965056 e576V_7) := rfl
def tUpp_7_0 : Vec27 := ⟨58752, 58752, 11466, -19584, -3822, -3822, 0, 0, 11466, 11466, -3822, -3822, 46575, 11703, 11703, 46575, -15525, 1911, 1911, 9255, 9255, -5633, -5633, -3085, 14351, -3085, 14351⟩
def tUpp_7_1 : Vec27 := ⟨4428, 4428, 360, -1476, -120, -120, 0, 0, 288, 288, -96, -96, 2715, 851, 851, 2715, -905, 27, 27, 573, 573, -275, -275, -191, 741, -191, 741⟩
def tUpp_7_2 : Vec27 := ⟨792, 792, -36, -264, 12, 12, 0, 0, -36, -36, 12, 12, 342, 126, 126, 342, -114, -6, -6, 93, 93, -23, -23, -31, 77, -31, 77⟩
private theorem sos_hUpp_7 : scale27V 2388234272 hUpp_7 = add27V (add27V (scale27V 45 (mul27V tUpp_7_0 tUpp_7_0)) (scale27V 31413 (mul27V tUpp_7_1 tUpp_7_1))) (scale27V 437619 (mul27V tUpp_7_2 tUpp_7_2)) := rfl
private theorem psd_hUpp_7 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_7)) x :=
  psd_of_sq3 hUpp_7 tUpp_7_0 tUpp_7_1 tUpp_7_2 2388234272 45 31413 437619 (by omega) (by omega) (by omega) (by omega) sos_hUpp_7 x
def hUpp_8 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 216, -72, -72, 216, -72, 72, 72, -108, -108, 36, 36, 36, -108, 36, -108⟩
private theorem proj_hUpp_8 : mul27V e576V_8 upp6V = scale27V 4 hUpp_8 := rfl
private theorem proj_hUpp_8' : mul27V upp6V e576V_8 = scale27V 4 hUpp_8 := rfl
private theorem minpoly_hUpp_8 : scale27V 1 (mul27V hUpp_8 hUpp_8) = scale27V 2304 hUpp_8 := rfl
def tUpp_8_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, -2, -2, 6, -2, 2, 2, -3, -3, 1, 1, 1, -3, 1, -3⟩
private theorem sos_hUpp_8 : scale27V 16 hUpp_8 = scale27V 9 (mul27V tUpp_8_0 tUpp_8_0) := rfl
private theorem psd_hUpp_8 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_8)) x :=
  psd_of_sq1 hUpp_8 tUpp_8_0 16 9 (by omega) (by omega) sos_hUpp_8 x
def hUpp_9 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 408, -136, 136, -408, 0, 136, -136, -408, 408, -136, 136, 0, 136, 0, -136⟩
private theorem proj_hUpp_9 : mul27V e576V_9 upp6V = scale27V 4 hUpp_9 := rfl
private theorem proj_hUpp_9' : mul27V upp6V e576V_9 = scale27V 4 hUpp_9 := rfl
private theorem minpoly_hUpp_9 : scale27V 1 (mul27V hUpp_9 hUpp_9) = scale27V 4896 hUpp_9 := rfl
def tUpp_9_0 : Vec27 := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -1, 1, -3, 0, 1, -1, -3, 3, -1, 1, 0, 1, 0, -1⟩
private theorem sos_hUpp_9 : scale27V 9 hUpp_9 = scale27V 34 (mul27V tUpp_9_0 tUpp_9_0) := rfl
private theorem psd_hUpp_9 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_9)) x :=
  psd_of_sq1 hUpp_9 tUpp_9_0 9 34 (by omega) (by omega) sos_hUpp_9 x
def hUpp_10 : Vec27 := ⟨1152, -1152, 0, 0, 0, 0, 576, -576, 0, 0, 0, 0, 240, -80, 80, -240, 0, -160, 160, 120, -120, 40, -40, -120, 200, 120, -200⟩
private theorem proj_hUpp_10 : mul27V e576V_10 upp6V = scale27V 4 hUpp_10 := rfl
private theorem proj_hUpp_10' : mul27V upp6V e576V_10 = scale27V 4 hUpp_10 := rfl
private theorem minpoly_hUpp_10 : add27V (scale27V 1 (mul27V hUpp_10 hUpp_10)) (scale27V 69120 e576V_10) = scale27V 12672 hUpp_10 := rfl
def tUpp_10_0 : Vec27 := ⟨144, -144, 0, 0, 0, 0, 72, -72, 0, 0, 0, 0, 30, -10, 10, -30, 0, -20, 20, 15, -15, 5, -5, -15, 25, 15, -25⟩
def tUpp_10_1 : Vec27 := ⟨24, -24, 0, 0, 0, 0, 12, -12, 0, 0, 0, 0, 6, -2, 2, -6, 0, -4, 4, 3, -3, 1, -1, -3, 5, 3, -5⟩
private theorem sos_hUpp_10 : scale27V 198 hUpp_10 = add27V (scale27V 1 (mul27V tUpp_10_0 tUpp_10_0)) (scale27V 30 (mul27V tUpp_10_1 tUpp_10_1)) := rfl
private theorem psd_hUpp_10 (x : Fin 120 → Int) : 0 ≤ quadForm120 (matOf27 (v2fn hUpp_10)) x :=
  psd_of_sq2 hUpp_10 tUpp_10_0 tUpp_10_1 198 1 30 (by omega) (by omega) (by omega) sos_hUpp_10 x
def hUppV (a : Fin 11) : Vec27 := match a.val with
  | 0 => hUpp_0
  | 1 => hUpp_1
  | 2 => hUpp_2
  | 3 => hUpp_3
  | 4 => hUpp_4
  | 5 => hUpp_5
  | 6 => hUpp_6
  | 7 => hUpp_7
  | 8 => hUpp_8
  | 9 => hUpp_9
  | _ => hUpp_10
private theorem Upp_sum_11 : scale27V 144 upp6V = (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V (add27V hUpp_0 hUpp_1) hUpp_2) hUpp_3) hUpp_4) hUpp_5) hUpp_6) hUpp_7) hUpp_8) hUpp_9) hUpp_10) := rfl
theorem thm08_global_upper_72_gram_psd_universal_120x120 :
    (∀ x : Fin 120 → Int, 0 ≤ quadForm120 (matOf27 (v2fn upp6V)) x) ∧
    (∀ a : Fin 11, ∀ r c : Fin 120, matMul120 (matOf27 (v2fn (e576V a))) (matOf27 (v2fn upp6V)) r c = 4 * matOf27 (v2fn (hUppV a)) r c) ∧
    ((scale27V 1 (mul27V hUpp_0 hUpp_0) = scale27V 2880 hUpp_0) ∧ (scale27V 1 (mul27V hUpp_1 hUpp_1) = scale27V 3744 hUpp_1) ∧ (scale27V 1 (mul27V hUpp_2 hUpp_2) = scale27V 4608 hUpp_2) ∧ (add27V (scale27V 1 (mul27V (mul27V hUpp_3 hUpp_3) hUpp_3)) (scale27V 28159488 hUpp_3) = add27V (scale27V 10368 (mul27V hUpp_3 hUpp_3)) (scale27V 21710592 e576V_3)) ∧ (add27V (scale27V 1 (mul27V hUpp_4 hUpp_4)) (scale27V 107568 e576V_4) = scale27V 16416 hUpp_4) ∧ (scale27V 1 (mul27V hUpp_5 hUpp_5) = scale27V 8640 hUpp_5) ∧ (scale27V 1 (mul27V hUpp_6 hUpp_6) = scale27V 4032 hUpp_6) ∧ (add27V (scale27V 1 (mul27V (mul27V hUpp_7 hUpp_7) hUpp_7)) (scale27V 52835328 hUpp_7) = add27V (scale27V 12960 (mul27V hUpp_7 hUpp_7)) (scale27V 113965056 e576V_7)) ∧ (scale27V 1 (mul27V hUpp_8 hUpp_8) = scale27V 2304 hUpp_8) ∧ (scale27V 1 (mul27V hUpp_9 hUpp_9) = scale27V 4896 hUpp_9) ∧ (add27V (scale27V 1 (mul27V hUpp_10 hUpp_10)) (scale27V 69120 e576V_10) = scale27V 12672 hUpp_10)) := by
  refine ⟨?_, ?_, ⟨minpoly_hUpp_0, minpoly_hUpp_1, minpoly_hUpp_2, minpoly_hUpp_3, minpoly_hUpp_4, minpoly_hUpp_5, minpoly_hUpp_6, minpoly_hUpp_7, minpoly_hUpp_8, minpoly_hUpp_9, minpoly_hUpp_10⟩⟩
  · intro x
    apply int_nonneg_of_pos_mul (c := (144 : Int)) (by omega)
    rw [← quadForm120_scale 144 (matOf27 (v2fn upp6V)) x]
    have heq : ∀ r c : Fin 120, 144 * matOf27 (v2fn upp6V) r c = matOf27 (v2fn hUpp_0) r c + matOf27 (v2fn hUpp_1) r c + matOf27 (v2fn hUpp_2) r c + matOf27 (v2fn hUpp_3) r c + matOf27 (v2fn hUpp_4) r c + matOf27 (v2fn hUpp_5) r c + matOf27 (v2fn hUpp_6) r c + matOf27 (v2fn hUpp_7) r c + matOf27 (v2fn hUpp_8) r c + matOf27 (v2fn hUpp_9) r c + matOf27 (v2fn hUpp_10) r c := by
      intro r c; unfold matOf27; rw [← v2fn_scale27V, Upp_sum_11]; simp only [v2fn_add27V]
    rw [quadForm120_ext heq x]; repeat rw [quadForm120_add]
    have h0 := psd_hUpp_0 x
    have h1 := psd_hUpp_1 x
    have h2 := psd_hUpp_2 x
    have h3 := psd_hUpp_3 x
    have h4 := psd_hUpp_4 x
    have h5 := psd_hUpp_5 x
    have h6 := psd_hUpp_6 x
    have h7 := psd_hUpp_7 x
    have h8 := psd_hUpp_8 x
    have h9 := psd_hUpp_9 x
    have h10 := psd_hUpp_10 x
    omega
  · intro a r c; rcases a with ⟨av, hav⟩; match av, hav with
    | 0, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_0 upp6V hUpp_0 4 proj_hUpp_0 proj_hUpp_0' r c
    | 1, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_1 upp6V hUpp_1 4 proj_hUpp_1 proj_hUpp_1' r c
    | 2, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_2 upp6V hUpp_2 4 proj_hUpp_2 proj_hUpp_2' r c
    | 3, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_3 upp6V hUpp_3 4 proj_hUpp_3 proj_hUpp_3' r c
    | 4, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_4 upp6V hUpp_4 4 proj_hUpp_4 proj_hUpp_4' r c
    | 5, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_5 upp6V hUpp_5 4 proj_hUpp_5 proj_hUpp_5' r c
    | 6, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_6 upp6V hUpp_6 4 proj_hUpp_6 proj_hUpp_6' r c
    | 7, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_7 upp6V hUpp_7 4 proj_hUpp_7 proj_hUpp_7' r c
    | 8, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_8 upp6V hUpp_8 4 proj_hUpp_8 proj_hUpp_8' r c
    | 9, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_9 upp6V hUpp_9 4 proj_hUpp_9 proj_hUpp_9' r c
    | 10, _ => exact thm02_wf4_commutant_full_120x120_bridge e576V_10 upp6V hUpp_10 4 proj_hUpp_10 proj_hUpp_10' r c
    | _ + 11, h => omega

-- THEOREM 9: Independent 7-orbit 3-term sparse integer SoS for 600(72 I_12 - H_alt)
def orbSize (o : Nat) : Int := (cond (Nat.ble 13 o) (cond (Nat.ble 20 o) (cond (Nat.ble 23 o) (cond (Nat.ble 25 o) (cond (Nat.ble 26 o) (576 : Int) (1152 : Int)) (cond (Nat.ble 24 o) (576 : Int) (1152 : Int))) (cond (Nat.ble 21 o) (cond (Nat.ble 22 o) (1152 : Int) (1152 : Int)) (192 : Int))) (cond (Nat.ble 16 o) (cond (Nat.ble 18 o) (cond (Nat.ble 19 o) (192 : Int) (576 : Int)) (cond (Nat.ble 17 o) (576 : Int) (1152 : Int))) (cond (Nat.ble 14 o) (cond (Nat.ble 15 o) (96 : Int) (288 : Int)) (288 : Int)))) (cond (Nat.ble 6 o) (cond (Nat.ble 9 o) (cond (Nat.ble 11 o) (cond (Nat.ble 12 o) (96 : Int) (1152 : Int)) (cond (Nat.ble 10 o) (1152 : Int) (384 : Int))) (cond (Nat.ble 7 o) (cond (Nat.ble 8 o) (384 : Int) (192 : Int)) (192 : Int))) (cond (Nat.ble 3 o) (cond (Nat.ble 4 o) (cond (Nat.ble 5 o) (576 : Int) (576 : Int)) (144 : Int)) (cond (Nat.ble 1 o) (cond (Nat.ble 2 o) (384 : Int) (24 : Int)) (24 : Int)))))
def countInRow (r o : Nat) : Int := (List.range 120).foldl (fun acc c => if symOidNat r c == o then acc + 1 else acc) 0
def countBaseRows (base : Nat) : Int := (List.range 120).foldl (fun acc r => if applyWordNat ((word1 r).map Fin.val) r == base then acc + 1 else acc) 0
def checkOrbSizes : Bool :=
  (countBaseRows 0 == 24) && (countBaseRows 2 == 96) &&
  allNat 27 (fun o => 24 * countInRow 0 o + 96 * countInRow 2 o == orbSize o)
def sparse7Defs : List (Int × List (Nat × Int)) := [
  (8, [(0, 2), (12, -1), (13, -1)]),
  (8, [(0, 2), (12, -1), (14, -1)]),
  (2, [(0, 2), (12, -1), (23, -1)]),
  (50, [(0, 1), (40, 1), (80, 1)]),
  (4, [(2, 2), (3, -1), (8, -1)]),
  (2, [(2, 2), (9, -1), (11, -1)]),
  (1, [(2, 2), (10, -1), (29, -1)]),
]
def checkSparse7ExactDiv : Bool :=
  allNat 27 (fun o =>
    let num := sparse7Defs.foldl (fun acc (w, terms) =>
      terms.foldl (fun acc1 (a, va) => terms.foldl (fun acc2 (b, vb) =>
        if symOidNat a b == o then acc2 + w * 1152 * va * vb else acc2) acc1) acc) 0
    num % orbSize o == 0 && num / orbSize o == v2fn uppSparse600V o)
theorem thm09_independent_sparse_7orbit_sos_upper_72 :
    checkOrbSizes = true ∧ checkSparse7ExactDiv = true ∧
    (∀ i j : Fin 12, gramLaurentEntry uppSparse600V i.val j.val = targetUpp600Entry i.val j.val) := by
  refine ⟨rfl, rfl, fun i j => ?_⟩
  have h := gram_all3_eq i j; rw [gramTriple_eq] at h; exact congrArg (fun t => t.2.2) h

-- THEOREM 10: Universal global twisted-ghost gap 16 s^2 <= ||v^tw||^2 <= 48 s^2
theorem thm10_global_twisted_ghost_gap_universal (s x0 x1 x2 x3 : Int)
    (h0 : x0 * x0 ≤ s * s) (h1 : x1 * x1 ≤ s * s) (h2 : x2 * x2 ≤ s * s) (h3 : x3 * x3 ≤ s * s) :
    let vtw2 := 24 * (s * s) + 2 * ((x0 + x1 + x2 + x3) * (x0 + x1 + x2 + x3)) -
                2 * (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3)
    16 * (s * s) ≤ vtw2 ∧ vtw2 ≤ 48 * (s * s) := by
  intro vtw2
  have hsq : 0 ≤ (x0 + x1 + x2 + x3) * (x0 + x1 + x2 + x3) := int_mul_self_nonneg _
  have hpair : ∀ a b : Int, a * a ≤ s * s → b * b ≤ s * s → 2 * (a * b) ≤ 2 * (s * s) := by
    intro a b ha hb; have hdiff : 0 ≤ (a - b) * (a - b) := int_mul_self_nonneg (a - b)
    have hexp : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
      simp only [Int.sub_mul, Int.mul_sub]; have c : b * a = a * b := Int.mul_comm b a; rw [c]; omega
    omega
  have p01 := hpair x0 x1 h0 h1; have p02 := hpair x0 x2 h0 h2; have p03 := hpair x0 x3 h0 h3
  have p12 := hpair x1 x2 h1 h2; have p13 := hpair x1 x3 h1 h3; have p23 := hpair x2 x3 h2 h3
  have hcross : (x0 + x1 + x2 + x3) * (x0 + x1 + x2 + x3) - (x0 * x0 + x1 * x1 + x2 * x2 + x3 * x3) =
      2 * (x0 * x1) + 2 * (x0 * x2) + 2 * (x0 * x3) + 2 * (x1 * x2) + 2 * (x1 * x3) + 2 * (x2 * x3) := by
    simp only [Int.add_mul, Int.mul_add]
    have c10 : x1 * x0 = x0 * x1 := Int.mul_comm _ _; have c20 : x2 * x0 = x0 * x2 := Int.mul_comm _ _
    have c30 : x3 * x0 = x0 * x3 := Int.mul_comm _ _; have c21 : x2 * x1 = x1 * x2 := Int.mul_comm _ _
    have c31 : x3 * x1 = x1 * x3 := Int.mul_comm _ _; have c32 : x3 * x2 = x2 * x3 := Int.mul_comm _ _
    rw [c10, c20, c30, c21, c31, c32]; omega
  dsimp [vtw2]; constructor <;> omega

-- Universal Moore-Penrose pseudoinverse kernel-characterization bridge (ker G = im P_ker)
private def id1V : Vec27 := ⟨1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩
private def genPInvNat (g k : Nat) : Nat :=
  match g with | 0 => genP0Nat k | 1 => genP1Nat (genP1Nat (genP1Nat k)) | 2 => genP2Nat k | _ => genP3Nat k
private theorem genP_left_inv_chk : allNat 4 (fun g => all120 (fun k => genPInvNat g (genPNat g k) == k)) = true := rfl
private theorem genP_inj (g : Fin 4) {a b : Fin 120} (h : genP g a = genP g b) : a = b := by
  have ha := beq_iff_eq.mp (all120_true (allNat_true genP_left_inv_chk g.val g.isLt) a.val a.isLt)
  have hb := beq_iff_eq.mp (all120_true (allNat_true genP_left_inv_chk g.val g.isLt) b.val b.isLt)
  have hv : genPNat g.val a.val = genPNat g.val b.val := congrArg Fin.val h
  exact Fin.ext (by rw [← ha, hv, hb])
private theorem applyWord_inj (wd : List (Fin 4)) {a b : Fin 120} (h : applyWord wd a = applyWord wd b) : a = b := by
  induction wd generalizing a b with
  | nil => exact h
  | cons g tl ih => simp only [applyWord] at h; exact genP_inj g (ih h)
private theorem id1V_base0_chk : all120 (fun c => v2fn id1V (symOidNat 0 c) == if 0 == c then 1 else 0) = true := rfl
private theorem id1V_base2_chk : all120 (fun c => v2fn id1V (symOidNat 2 c) == if 2 == c then 1 else 0) = true := rfl
theorem id1V_eq_delta (r c : Fin 120) : matOf27 (v2fn id1V) r c = if r = c then 1 else 0 := by
  unfold matOf27
  rw [← symOid_applyWord (word1 r.val) r c]
  have hiff : (r = c) ↔ (applyWord (word1 r.val) r = applyWord (word1 r.val) c) :=
    ⟨fun h => congrArg _ h, fun h => applyWord_inj (word1 r.val) h⟩
  rcases stage1_to_base r with h0 | h2
  · rw [h0]
    have hc := beq_iff_eq.mp (all120_true id1V_base0_chk (applyWord (word1 r.val) c).val (applyWord (word1 r.val) c).isLt)
    rw [hc]; by_cases heq : r = c
    · have hval : (applyWord (word1 r.val) c).val = 0 := by rw [← heq, h0]
      rw [hval]; simp [heq]
    · have hne : (applyWord (word1 r.val) c).val ≠ 0 := by
        intro hv; apply heq; apply hiff.mpr; rw [h0]; exact Fin.ext hv.symm
      have hbf : ((0 : Nat) == (applyWord (word1 r.val) c).val) = false := beq_false_of_ne (fun h => hne h.symm)
      simp [heq, hbf]
  · rw [h2]
    have hc := beq_iff_eq.mp (all120_true id1V_base2_chk (applyWord (word1 r.val) c).val (applyWord (word1 r.val) c).isLt)
    rw [hc]; by_cases heq : r = c
    · have hval : (applyWord (word1 r.val) c).val = 2 := by rw [← heq, h2]
      rw [hval]; simp [heq]
    · have hne : (applyWord (word1 r.val) c).val ≠ 2 := by
        intro hv; apply heq; apply hiff.mpr; rw [h2]; exact Fin.ext hv.symm
      have hbf : ((2 : Nat) == (applyWord (word1 r.val) c).val) = false := beq_false_of_ne (fun h => hne h.symm)
      simp [heq, hbf]
private def countFin (r : Fin 120) : List (Fin 120) → Int
  | [] => 0 | x :: xs => (if r = x then 1 else 0) + countFin r xs
private theorem foldl_delta (l : List (Fin 120)) (r : Fin 120) (f : Fin 120 → Int) :
    l.foldl (fun acc c => acc + (if r = c then 1 else 0) * f c) 0 = countFin r l * f r := by
  induction l with
  | nil => simp [countFin]
  | cons a tl ih =>
    simp only [List.foldl_cons, Int.zero_add, countFin]
    rw [foldl_add_shift tl (fun c => (if r = c then 1 else 0) * f c), ih, Int.add_mul]
    by_cases h : r = a
    · subst h; simp
    · simp [h]
private theorem countFin_eq_foldl (r : Fin 120) (l : List (Fin 120)) :
    countFin r l = l.foldl (fun acc c => acc + if r.val == c.val then 1 else 0) 0 := by
  induction l with
  | nil => rfl
  | cons a tl ih =>
    simp only [countFin, List.foldl_cons, Int.zero_add]
    rw [foldl_add_shift tl (fun c => if r.val == c.val then 1 else 0), ← ih]
    by_cases h : r = a
    · subst h; simp
    · have hne : (r.val == a.val) = false := beq_false_of_ne (fun hv => h (Fin.ext hv))
      simp [h, hne]
private theorem countFin_range_chk : all120 (fun r => (List.range 120).foldl (fun acc c => acc + if r == c then (1 : Int) else 0) 0 == 1) = true := rfl
private theorem sumFin120_delta (r : Fin 120) (z : Fin 120 → Int) :
    sumFin120 (fun c => matOf27 (v2fn id1V) r c * z c) = z r := by
  have heq : ∀ c : Fin 120, matOf27 (v2fn id1V) r c * z c = (if r = c then 1 else 0) * z c := fun c => by rw [id1V_eq_delta]
  rw [sumFin120_ext heq]; unfold sumFin120; rw [foldl_delta, countFin_eq_foldl]
  have hmap : ∀ (l : List (Fin 120)) (acc : Int),
      l.foldl (fun a c => a + if r.val == c.val then (1 : Int) else 0) acc =
      (l.map Fin.val).foldl (fun a c => a + if r.val == c then (1 : Int) else 0) acc := by
    intro l; induction l with | nil => intro _; rfl | cons x xs ih => intro acc; exact ih _
  rw [hmap, finRange_map_val, beq_iff_eq.mp (all120_true countFin_range_chk r.val r.isLt), Int.one_mul]
private theorem int_eq_of_pos_mul {c a b : Int} (hc : 0 < c) (h : c * a = c * b) : a = b := by
  have h1 : 0 ≤ c * (a - b) := by rw [Int.mul_sub, h]; omega
  have h2 : 0 ≤ c * (b - a) := by rw [Int.mul_sub, h]; omega
  have ha := int_nonneg_of_pos_mul hc h1; have hb := int_nonneg_of_pos_mul hc h2; omega
theorem ker_eq_im_of_pseudoinv
    (G Q P R : Vec27) (denQ denP scaleP : Int)
    (hscaleP : 0 < scaleP) (hdenQ : denQ = scaleP * denP)
    (hR : R = add27V (scale27V denQ id1V) (scale27V (-scaleP) P))
    (hQG : mul27V Q G = scale27V 1 R) (hGQ : mul27V G Q = scale27V 1 R)
    (z : Fin 120 → Int) (hz : ∀ r : Fin 120, sumFin120 (fun c => matOf27 (v2fn G) r c * z c) = 0) :
    ∀ r : Fin 120, denP * z r = sumFin120 (fun c => matOf27 (v2fn P) r c * z c) := by
  intro r
  have hmat := thm02_wf4_commutant_full_120x120_bridge Q G R 1 hQG hGQ
  have hzero_lhs : sumFin120 (fun c => matMul120 (matOf27 (v2fn Q)) (matOf27 (v2fn G)) r c * z c) = 0 := by
    have h1 : sumFin120 (fun c => matMul120 (matOf27 (v2fn Q)) (matOf27 (v2fn G)) r c * z c) =
        sumFin120 (fun c => sumFin120 (fun k => matOf27 (v2fn Q) r k * (matOf27 (v2fn G) k c * z c))) := by
      apply sumFin120_ext; intro c; unfold matMul120; rw [Int.mul_comm, ← sumFin120_mul_left]
      apply sumFin120_ext; intro k; rw [Int.mul_comm, Int.mul_assoc]
    rw [h1, sumFin120_swap]
    have h2 : ∀ k : Fin 120, sumFin120 (fun c => matOf27 (v2fn Q) r k * (matOf27 (v2fn G) k c * z c)) = 0 := by
      intro k; rw [sumFin120_mul_left, hz k, Int.mul_zero]
    rw [sumFin120_ext h2, sumFin120_zero]
  have hrhs : sumFin120 (fun c => matMul120 (matOf27 (v2fn Q)) (matOf27 (v2fn G)) r c * z c) =
      denQ * z r + (-scaleP) * sumFin120 (fun c => matOf27 (v2fn P) r c * z c) := by
    have h3 : ∀ c : Fin 120, matMul120 (matOf27 (v2fn Q)) (matOf27 (v2fn G)) r c * z c =
        denQ * (matOf27 (v2fn id1V) r c * z c) + (-scaleP) * (matOf27 (v2fn P) r c * z c) := by
      intro c; rw [hmat r c, Int.one_mul]; unfold matOf27; rw [hR, v2fn_add27V, v2fn_scale27V, v2fn_scale27V, Int.add_mul, Int.mul_assoc, Int.mul_assoc]
    rw [sumFin120_ext h3, sumFin120_add, sumFin120_mul_left, sumFin120_mul_left, sumFin120_delta]
  rw [hzero_lhs] at hrhs
  apply int_eq_of_pos_mul hscaleP
  have hstep : scaleP * (denP * z r) = scaleP * sumFin120 (fun c => matOf27 (v2fn P) r c * z c) := by
    rw [← Int.mul_assoc, ← hdenQ]; rw [Int.neg_mul] at hrhs; omega
  exact hstep

-- THEOREM 11: Exact rank-12 orthogonal nullspace projector & universal M* uniqueness constraints (via Moore-Penrose Q_low)
def pNullLowV : Vec27 := ⟨6, -6, 0, 0, 2, -2, 3, -3, 3, -3, 1, -1, 9, -3, 3, -9, 0, 1, -1, -6, 6, -2, 2, -1, 4, 1, -4⟩
def qLowV : Vec27 := ⟨539889741, -60712371, -67215015, -39828915, -137426343, 114763353, -68844339, 42529869, 239164425, 47437065, -27477687, -49163703, 1106097225, 37055449, -57396007, 285619017, 5796441, -91617007, 130652689, -183013557, -44352309, 14552515, -50816701, 60128067, 115351499, -64458813, 264017995⟩
private def rLowV : Vec27 := add27V (scale27V 7600158720 id1V) (scale27V (-90478080) pNullLowV)
private theorem qLow_low8_eq : mul27V qLowV low8V = scale27V 1 rLowV := rfl
private theorem low8_qLow_eq : mul27V low8V qLowV = scale27V 1 rLowV := rfl
private theorem pNull_annihilates_low8 : mul27V low8V pNullLowV = scale27V 1 zero27V := rfl
private theorem pNull_annihilates_low8' : mul27V pNullLowV low8V = scale27V 1 zero27V := rfl
private theorem pNull_idempotent : mul27V pNullLowV pNullLowV = scale27V 84 pNullLowV := rfl
private theorem pNullLow_link0_chk : all120 (fun c =>
    let z := fun r => v2fn pNullLowV (symOidNat r c)
    (z 0 + z 1 == 0) && (z 2 + z 9 == 0) && (z 3 + z 8 == 0) &&
    (z 4 + z 7 == 0) && (z 5 + z 6 == 0) && (z 2 + z 3 + z 4 + z 5 == 0)) = true := rfl
private theorem pair_zero_of_pNullLow (r1 r2 : Fin 120) (z : Fin 120 → Int)
    (hproj : ∀ r : Fin 120, 84 * z r = sumFin120 (fun c => matOf27 (v2fn pNullLowV) r c * z c))
    (hcol : ∀ c : Fin 120, matOf27 (v2fn pNullLowV) r1 c + matOf27 (v2fn pNullLowV) r2 c = 0) :
    z r1 + z r2 = 0 := by
  apply int_eq_of_pos_mul (c := (84 : Int)) (by omega)
  rw [Int.mul_add, hproj r1, hproj r2, ← sumFin120_add, Int.mul_zero]
  have hz0 : ∀ c : Fin 120, matOf27 (v2fn pNullLowV) r1 c * z c + matOf27 (v2fn pNullLowV) r2 c * z c = 0 := by
    intro c; rw [← Int.add_mul, hcol c, Int.zero_mul]
  rw [sumFin120_ext hz0, sumFin120_zero]
theorem thm11_mstar_12dim_kernel_and_uniqueness_constraints :
    (∀ r c : Fin 120, matMul120 (matOf27 (v2fn low8V)) (matOf27 (v2fn pNullLowV)) r c = 0) ∧
    (∀ r c : Fin 120, matMul120 (matOf27 (v2fn pNullLowV)) (matOf27 (v2fn pNullLowV)) r c = 84 * matOf27 (v2fn pNullLowV) r c) ∧
    (24 * pNullLowV.f0 + 96 * pNullLowV.f12 = 12 * 84) ∧
    (∀ z : Fin 120 → Int,
      (∀ r : Fin 120, sumFin120 (fun c => matOf27 (v2fn low8V) r c * z c) = 0) →
      (∀ r : Fin 120, 84 * z r = sumFin120 (fun c => matOf27 (v2fn pNullLowV) r c * z c)) ∧
      z ⟨0, by decide⟩ + z ⟨1, by decide⟩ = 0 ∧
      z ⟨2, by decide⟩ + z ⟨9, by decide⟩ = 0 ∧
      z ⟨3, by decide⟩ + z ⟨8, by decide⟩ = 0 ∧
      z ⟨4, by decide⟩ + z ⟨7, by decide⟩ = 0 ∧
      z ⟨5, by decide⟩ + z ⟨6, by decide⟩ = 0 ∧
      z ⟨2, by decide⟩ + z ⟨3, by decide⟩ + z ⟨4, by decide⟩ + z ⟨5, by decide⟩ = 0) := by
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro r c; have h := thm02_wf4_commutant_full_120x120_bridge low8V pNullLowV zero27V 1 pNull_annihilates_low8 pNull_annihilates_low8' r c
    have hz : matOf27 (v2fn zero27V) r c = 0 := v2fn_zero27V _
    rw [h, hz]; rfl
  · intro r c; exact thm02_wf4_commutant_full_120x120_bridge pNullLowV pNullLowV pNullLowV 84 pNull_idempotent pNull_idempotent r c
  · intro z hz
    have hproj := ker_eq_im_of_pseudoinv low8V qLowV pNullLowV rLowV 7600158720 84 90478080 (by omega) rfl rfl qLow_low8_eq low8_qLow_eq z hz
    have hc : ∀ c : Fin 120,
        (matOf27 (v2fn pNullLowV) ⟨0, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨1, by decide⟩ c = 0) ∧
        (matOf27 (v2fn pNullLowV) ⟨2, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨9, by decide⟩ c = 0) ∧
        (matOf27 (v2fn pNullLowV) ⟨3, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨8, by decide⟩ c = 0) ∧
        (matOf27 (v2fn pNullLowV) ⟨4, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨7, by decide⟩ c = 0) ∧
        (matOf27 (v2fn pNullLowV) ⟨5, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨6, by decide⟩ c = 0) ∧
        (matOf27 (v2fn pNullLowV) ⟨2, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨3, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨4, by decide⟩ c + matOf27 (v2fn pNullLowV) ⟨5, by decide⟩ c = 0) := by
      intro c; have h := all120_true pNullLow_link0_chk c.val c.isLt
      simp only [Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨h.1.1.1.1.1, h.1.1.1.1.2, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
    refine ⟨hproj, pair_zero_of_pNullLow _ _ z hproj (fun c => (hc c).1), pair_zero_of_pNullLow _ _ z hproj (fun c => (hc c).2.1),
      pair_zero_of_pNullLow _ _ z hproj (fun c => (hc c).2.2.1), pair_zero_of_pNullLow _ _ z hproj (fun c => (hc c).2.2.2.1),
      pair_zero_of_pNullLow _ _ z hproj (fun c => (hc c).2.2.2.2.1), ?_⟩
    apply int_eq_of_pos_mul (c := (84 : Int)) (by omega)
    simp only [Int.mul_add, Int.mul_zero]; rw [hproj ⟨2, by decide⟩, hproj ⟨3, by decide⟩, hproj ⟨4, by decide⟩, hproj ⟨5, by decide⟩]
    repeat rw [← sumFin120_add]
    have h4z : ∀ c : Fin 120, matOf27 (v2fn pNullLowV) ⟨2, by decide⟩ c * z c + matOf27 (v2fn pNullLowV) ⟨3, by decide⟩ c * z c +
        matOf27 (v2fn pNullLowV) ⟨4, by decide⟩ c * z c + matOf27 (v2fn pNullLowV) ⟨5, by decide⟩ c * z c = 0 := by
      intro c; have hs := (hc c).2.2.2.2.2; rw [← Int.add_mul, ← Int.add_mul, ← Int.add_mul, hs, Int.zero_mul]
    rw [sumFin120_ext h4z, sumFin120_zero]

-- THEOREM 12: Exact 2D Gamma kernel of 6 G_upp (universal Moore-Penrose Q_upp) & D_4 Z-span
def pNullUppV : Vec27 := ⟨2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, 2, 2, 2, 2, 2, 2, 2, -1, -1, -1, -1, -1, -1, -1, -1⟩
def qUppV : Vec27 := ⟨145031741030176, -50539006414624, -5397544186944, -10399723885824, 26460284725056, -24349531786944, -18217966272688, 18360397003312, -22074726256128, 15185805852672, -5056765878528, 8492518524672, 113164357415806, -10651619235914, 4358269486486, -24339174803234, -3847809522914, -18220412062574, 18299321460946, -10091059574783, 9675844846897, 477054963157, 3283514541157, 6658886196697, -19060485932183, -3735955431383, 11286459763897⟩
private def rUppV : Vec27 := add27V (scale27V 2364350128358400 id1V) (scale27V (-19702917736320) pNullUppV)
private theorem qUpp_upp6_eq : mul27V qUppV upp6V = scale27V 1 rUppV := rfl
private theorem upp6_qUpp_eq : mul27V upp6V qUppV = scale27V 1 rUppV := rfl
private theorem pNullUpp_annihilates_upp6 : mul27V upp6V pNullUppV = scale27V 1 zero27V := rfl
private theorem pNullUpp_annihilates_upp6' : mul27V pNullUppV upp6V = scale27V 1 zero27V := rfl
private theorem pNullUpp_idempotent : mul27V pNullUppV pNullUppV = scale27V 120 pNullUppV := rfl
private theorem pNullUpp_s0_const_chk : allNat 10 (fun k => all120 (fun c => v2fn pNullUppV (symOidNat k c) == v2fn pNullUppV (symOidNat 0 c))) = true := rfl
private theorem pNullUpp_triality_sum_chk : all120 (fun c => v2fn pNullUppV (symOidNat 0 c) + v2fn pNullUppV (symOidNat 40 c) + v2fn pNullUppV (symOidNat 80 c) == 0) = true := rfl
def gammaV1Nat (k : Nat) : Int := let i := k / 10; if Nat.ble 4 i then (if Nat.ble 8 i then 0 else -1) else 1
def gammaV2Nat (k : Nat) : Int := let i := k / 10; if Nat.ble 8 i then -2 else 1
def gammaV1 (k : Fin 120) : Int := gammaV1Nat k.val
def gammaV2 (k : Fin 120) : Int := gammaV2Nat k.val
def s0Shift (k : Nat) : Vec4 := (b120Elem k).2
private def blockIdx (k : Nat) : Nat := k / 40
private def genBlockPerm (g b : Nat) : Nat :=
  match g with
  | 0 => if b == 1 then 2 else if b == 2 then 1 else 0
  | 1 => if b == 0 then 2 else if b == 2 then 0 else 1
  | _ => b
private theorem genP_block_chk : allNat 4 (fun g => all120 (fun k => blockIdx (genPNat g k) == genBlockPerm g (blockIdx k))) = true := rfl
private theorem genP_block (g : Fin 4) (k : Fin 120) : blockIdx (genP g k).val = genBlockPerm g.val (blockIdx k.val) :=
  beq_iff_eq.mp (all120_true (allNat_true genP_block_chk g.val g.isLt) k.val k.isLt)
private def blkSumUpp (r : Fin 120) (t : Nat) : Int :=
  sumFin120 (fun c => if blockIdx c.val == t then v2fn upp6V (symOidNat r.val c.val) else 0)
private theorem genBlockPerm_bij_chk : allNat 4 (fun g => allNat 3 (fun a => allNat 3 (fun b => (genBlockPerm g a == genBlockPerm g b) == (a == b)))) = true := rfl
private theorem blkSumUpp_genP (g : Fin 4) (r : Fin 120) (t : Nat) (ht : t < 3) :
    blkSumUpp (genP g r) (genBlockPerm g.val t) = blkSumUpp r t := by
  unfold blkSumUpp; rw [← sumFin120_genP g]; apply sumFin120_ext; intro c
  rw [symOid_wf4_inv g r c, genP_block g c]
  have hc : blockIdx c.val < 3 := by unfold blockIdx; have := c.isLt; omega
  have hbij : (genBlockPerm g.val (blockIdx c.val) == genBlockPerm g.val t) = (blockIdx c.val == t) :=
    beq_iff_eq.mp (allNat_true (allNat_true (allNat_true genBlockPerm_bij_chk g.val g.isLt) (blockIdx c.val) hc) t ht)
  rw [hbij]
private theorem blkSumUpp_eq_base : (blkSumUpp ⟨0, by decide⟩ 0 = blkSumUpp ⟨0, by decide⟩ 1 ∧ blkSumUpp ⟨0, by decide⟩ 1 = blkSumUpp ⟨0, by decide⟩ 2) ∧
    (blkSumUpp ⟨2, by decide⟩ 0 = blkSumUpp ⟨2, by decide⟩ 1 ∧ blkSumUpp ⟨2, by decide⟩ 1 = blkSumUpp ⟨2, by decide⟩ 2) := ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
private theorem blkSumUpp_eq_genP (g : Fin 4) (r : Fin 120)
    (h : blkSumUpp (genP g r) 0 = blkSumUpp (genP g r) 1 ∧ blkSumUpp (genP g r) 1 = blkSumUpp (genP g r) 2) :
    blkSumUpp r 0 = blkSumUpp r 1 ∧ blkSumUpp r 1 = blkSumUpp r 2 := by
  rcases g with ⟨gv, hgv⟩
  match gv, hgv with
  | 0, hgv =>
    have h0 := blkSumUpp_genP ⟨0, hgv⟩ r 0 (by omega)
    have h1 := blkSumUpp_genP ⟨0, hgv⟩ r 1 (by omega)
    have h2 := blkSumUpp_genP ⟨0, hgv⟩ r 2 (by omega)
    change blkSumUpp (genP ⟨0, hgv⟩ r) 0 = blkSumUpp r 0 at h0
    change blkSumUpp (genP ⟨0, hgv⟩ r) 2 = blkSumUpp r 1 at h1
    change blkSumUpp (genP ⟨0, hgv⟩ r) 1 = blkSumUpp r 2 at h2
    exact ⟨by omega, by omega⟩
  | 1, hgv =>
    have h0 := blkSumUpp_genP ⟨1, hgv⟩ r 0 (by omega)
    have h1 := blkSumUpp_genP ⟨1, hgv⟩ r 1 (by omega)
    have h2 := blkSumUpp_genP ⟨1, hgv⟩ r 2 (by omega)
    change blkSumUpp (genP ⟨1, hgv⟩ r) 2 = blkSumUpp r 0 at h0
    change blkSumUpp (genP ⟨1, hgv⟩ r) 1 = blkSumUpp r 1 at h1
    change blkSumUpp (genP ⟨1, hgv⟩ r) 0 = blkSumUpp r 2 at h2
    exact ⟨by omega, by omega⟩
  | 2, hgv =>
    have h0 := blkSumUpp_genP ⟨2, hgv⟩ r 0 (by omega)
    have h1 := blkSumUpp_genP ⟨2, hgv⟩ r 1 (by omega)
    have h2 := blkSumUpp_genP ⟨2, hgv⟩ r 2 (by omega)
    change blkSumUpp (genP ⟨2, hgv⟩ r) 0 = blkSumUpp r 0 at h0
    change blkSumUpp (genP ⟨2, hgv⟩ r) 1 = blkSumUpp r 1 at h1
    change blkSumUpp (genP ⟨2, hgv⟩ r) 2 = blkSumUpp r 2 at h2
    exact ⟨by omega, by omega⟩
  | 3, hgv =>
    have h0 := blkSumUpp_genP ⟨3, hgv⟩ r 0 (by omega)
    have h1 := blkSumUpp_genP ⟨3, hgv⟩ r 1 (by omega)
    have h2 := blkSumUpp_genP ⟨3, hgv⟩ r 2 (by omega)
    change blkSumUpp (genP ⟨3, hgv⟩ r) 0 = blkSumUpp r 0 at h0
    change blkSumUpp (genP ⟨3, hgv⟩ r) 1 = blkSumUpp r 1 at h1
    change blkSumUpp (genP ⟨3, hgv⟩ r) 2 = blkSumUpp r 2 at h2
    exact ⟨by omega, by omega⟩
  | _ + 4, h => omega
private theorem blkSumUpp_eq_word (wd : List (Fin 4)) (r : Fin 120)
    (h : blkSumUpp (applyWord wd r) 0 = blkSumUpp (applyWord wd r) 1 ∧ blkSumUpp (applyWord wd r) 1 = blkSumUpp (applyWord wd r) 2) :
    blkSumUpp r 0 = blkSumUpp r 1 ∧ blkSumUpp r 1 = blkSumUpp r 2 := by
  induction wd generalizing r with
  | nil => exact h
  | cons g tl ih => simp only [applyWord] at h; exact blkSumUpp_eq_genP g r (ih (genP g r) h)
private theorem blkSumUpp_all_eq (r : Fin 120) : blkSumUpp r 0 = blkSumUpp r 1 ∧ blkSumUpp r 1 = blkSumUpp r 2 := by
  apply blkSumUpp_eq_word (word1 r.val) r
  rcases stage1_to_base r with h0 | h2
  · rw [h0]; exact blkSumUpp_eq_base.1
  · rw [h2]; exact blkSumUpp_eq_base.2
private theorem nat_ble_false {a b : Nat} (h : b < a) : Nat.ble a b = false := by
  cases hb : Nat.ble a b
  · rfl
  · have := Nat.le_of_ble_eq_true hb; omega
theorem thm12_gamma_2dim_kernel_and_d4_zspan_uniqueness :
    (∀ r c : Fin 120, matMul120 (matOf27 (v2fn upp6V)) (matOf27 (v2fn pNullUppV)) r c = 0) ∧
    (∀ r c : Fin 120, matMul120 (matOf27 (v2fn pNullUppV)) (matOf27 (v2fn pNullUppV)) r c = 120 * matOf27 (v2fn pNullUppV) r c) ∧
    (24 * pNullUppV.f0 + 96 * pNullUppV.f12 = 2 * 120) ∧
    (∀ z : Fin 120 → Int,
      (∀ r : Fin 120, sumFin120 (fun c => matOf27 (v2fn upp6V) r c * z c) = 0) →
      (∀ r : Fin 120, 120 * z r = sumFin120 (fun c => matOf27 (v2fn pNullUppV) r c * z c)) ∧
      (∀ k : Fin 10, z ⟨k.val, by omega⟩ = z ⟨0, by decide⟩) ∧
      (z ⟨0, by decide⟩ + z ⟨40, by decide⟩ + z ⟨80, by decide⟩ = 0)) ∧
    (∀ r : Fin 120, sumFin120 (fun c => v2fn upp6V (symOidNat r.val c.val) * gammaV1 c) = 0) ∧
    (∀ r : Fin 120, sumFin120 (fun c => v2fn upp6V (symOidNat r.val c.val) * gammaV2 c) = 0) ∧
    (∀ k : Fin 10, gammaV1 ⟨k.val, by omega⟩ = 1 ∧ gammaV2 ⟨k.val, by omega⟩ = 1) ∧
    (gammaV1 ⟨0, by decide⟩ * gammaV2 ⟨40, by decide⟩ - gammaV1 ⟨40, by decide⟩ * gammaV2 ⟨0, by decide⟩ ≠ 0) ∧
    (vNeg (s0Shift 1) = (1, 1, 0, 0)) ∧
    (vSub (s0Shift 9) (s0Shift 3) = (1, -1, 0, 0)) ∧
    (vNeg (s0Shift 9) = (0, 1, -1, 0)) ∧
    (vSub (s0Shift 9) (s0Shift 5) = (0, 0, 1, -1)) := by
  refine ⟨?_, ?_, rfl, ?_, ?_, ?_, by decide, by decide, rfl, rfl, rfl, rfl⟩
  · intro r c; have h := thm02_wf4_commutant_full_120x120_bridge upp6V pNullUppV zero27V 1 pNullUpp_annihilates_upp6 pNullUpp_annihilates_upp6' r c
    have hz : matOf27 (v2fn zero27V) r c = 0 := v2fn_zero27V _
    rw [h, hz]; rfl
  · intro r c; exact thm02_wf4_commutant_full_120x120_bridge pNullUppV pNullUppV pNullUppV 120 pNullUpp_idempotent pNullUpp_idempotent r c
  · intro z hz
    have hproj := ker_eq_im_of_pseudoinv upp6V qUppV pNullUppV rUppV 2364350128358400 120 19702917736320 (by omega) rfl rfl qUpp_upp6_eq upp6_qUpp_eq z hz
    refine ⟨hproj, ?_, ?_⟩
    · intro k; apply int_eq_of_pos_mul (c := (120 : Int)) (by omega)
      rw [hproj ⟨k.val, by omega⟩, hproj ⟨0, by decide⟩]; apply sumFin120_ext; intro c
      have hcol := beq_iff_eq.mp (all120_true (allNat_true pNullUpp_s0_const_chk k.val k.isLt) c.val c.isLt)
      unfold matOf27; rw [hcol]
    · apply int_eq_of_pos_mul (c := (120 : Int)) (by omega)
      simp only [Int.mul_add, Int.mul_zero]; rw [hproj ⟨0, by decide⟩, hproj ⟨40, by decide⟩, hproj ⟨80, by decide⟩]
      repeat rw [← sumFin120_add]
      have h3z : ∀ c : Fin 120, matOf27 (v2fn pNullUppV) ⟨0, by decide⟩ c * z c + matOf27 (v2fn pNullUppV) ⟨40, by decide⟩ c * z c + matOf27 (v2fn pNullUppV) ⟨80, by decide⟩ c * z c = 0 := by
        intro c; have hs := beq_iff_eq.mp (all120_true pNullUpp_triality_sum_chk c.val c.isLt)
        unfold matOf27; rw [← Int.add_mul, ← Int.add_mul]
        change (v2fn pNullUppV (symOidNat 0 c.val) + v2fn pNullUppV (symOidNat 40 c.val) + v2fn pNullUppV (symOidNat 80 c.val)) * z c = 0
        rw [hs, Int.zero_mul]
      rw [sumFin120_ext h3z, sumFin120_zero]
  · intro r; have ⟨h01, _⟩ := blkSumUpp_all_eq r
    have hdecomp : sumFin120 (fun c => v2fn upp6V (symOidNat r.val c.val) * gammaV1 c) = blkSumUpp r 0 + (-1) * blkSumUpp r 1 := by
      unfold blkSumUpp; rw [← sumFin120_mul_left, ← sumFin120_add]; apply sumFin120_ext; intro c
      have hc : c.val < 120 := c.isLt; unfold gammaV1 gammaV1Nat blockIdx
      by_cases h40 : c.val < 40
      · have a1 : c.val / 40 = 0 := by omega
        have a2 : Nat.ble 4 (c.val / 10) = false := nat_ble_false (by omega)
        simp [a1, a2]
      · by_cases h80 : c.val < 80
        · have a1 : c.val / 40 = 1 := by omega
          have a2 : Nat.ble 4 (c.val / 10) = true := Nat.ble_eq.mpr (by omega)
          have a3 : Nat.ble 8 (c.val / 10) = false := nat_ble_false (by omega)
          simp [a1, a2, a3]
        · have a1 : c.val / 40 = 2 := by omega
          have a2 : Nat.ble 4 (c.val / 10) = true := Nat.ble_eq.mpr (by omega)
          have a3 : Nat.ble 8 (c.val / 10) = true := Nat.ble_eq.mpr (by omega)
          simp [a1, a2, a3]
    rw [hdecomp, h01]; omega
  · intro r; have ⟨h01, h12⟩ := blkSumUpp_all_eq r
    have hdecomp : sumFin120 (fun c => v2fn upp6V (symOidNat r.val c.val) * gammaV2 c) = (blkSumUpp r 0 + blkSumUpp r 1) + (-2) * blkSumUpp r 2 := by
      unfold blkSumUpp; rw [← sumFin120_mul_left, ← sumFin120_add, ← sumFin120_add]; apply sumFin120_ext; intro c
      have hc : c.val < 120 := c.isLt; unfold gammaV2 gammaV2Nat blockIdx
      by_cases h40 : c.val < 40
      · have a1 : c.val / 40 = 0 := by omega
        have a2 : Nat.ble 8 (c.val / 10) = false := nat_ble_false (by omega)
        simp [a1, a2]
      · by_cases h80 : c.val < 80
        · have a1 : c.val / 40 = 1 := by omega
          have a2 : Nat.ble 8 (c.val / 10) = false := nat_ble_false (by omega)
          simp [a1, a2]
        · have a1 : c.val / 40 = 2 := by omega
          have a2 : Nat.ble 8 (c.val / 10) = true := Nat.ble_eq.mpr (by omega)
          simp [a1, a2]; rw [Int.mul_comm]
    rw [hdecomp, h01, h12]; omega

-- THEOREM 13: Exact BZ Trace Moments, Coleman-Weinberg Variance Surplus (+576 = 24^2), & Hermite-Rolle
def mulAddLaurPoly (a b acc0 : List (Int × Int)) : List (Int × Int) :=
  let z0 := shiftKey (0, 0, 0, 0)
  a.foldl (fun acc (k1, v1) => b.foldl (fun acc2 (k2, v2) => addTerm (k1 + k2 - z0) (v1 * v2) acc2) acc) acc0
def coeff0Mul (a b : List (Int × Int)) : Int :=
  let z2 := 2 * shiftKey (0, 0, 0, 0)
  a.foldl (fun acc (k1, v1) => b.foldl (fun acc2 (k2, v2) => if k1 + k2 == z2 then acc2 + v1 * v2 else acc2) acc) 0
def coeff0 (p : List (Int × Int)) : Int :=
  let z0 := shiftKey (0, 0, 0, 0)
  p.foldl (fun acc (k, v) => if k == z0 then acc + v else acc) 0
def sumSqCoeff (p : List (Int × Int)) : Int := p.foldl (fun acc (_, v) => acc + v * v) 0
def traceBZ (M : List (List (List (Int × Int)))) : Int :=
  (List.range 12).foldl (fun acc i => acc + coeff0 (matGet M i i)) 0
def traceMomentsRow (M : List (List (List (Int × Int)))) (i : Nat) : Int × Int × Int :=
  (List.range 12).foldl (fun (s2, s3, s4) j =>
    let mij := matGet M i j
    let m2ij := (List.range 12).foldl (fun a2 k => mulAddLaurPoly (matGet M i k) (matGet M k j) a2) []
    (s2 + sumSqCoeff mij, s3 + coeff0Mul m2ij (matGet M j i), s4 + sumSqCoeff m2ij)) (0, 0, 0)
def addTriple (a b : Int × Int × Int) : Int × Int × Int := (a.1 + b.1, a.2.1 + b.2.1, a.2.2 + b.2.2)
def traceMoments234 (M : List (List (List (Int × Int)))) : Int × Int × Int :=
  (List.range 12).foldl (fun acc i => addTriple acc (traceMomentsRow M i)) (0, 0, 0)
private theorem trAltRow_0 : traceMomentsRow hAltLit 0 = (768, 28512, 1182480) := rfl
private theorem trAltRow_1 : traceMomentsRow hAltLit 1 = (768, 28512, 1182480) := rfl
private theorem trAltRow_2 : traceMomentsRow hAltLit 2 = (768, 28512, 1182480) := rfl
private theorem trAltRow_3 : traceMomentsRow hAltLit 3 = (768, 28512, 1182480) := rfl
private theorem trAltRow_4 : traceMomentsRow hAltLit 4 = (768, 28512, 1182480) := rfl
private theorem trAltRow_5 : traceMomentsRow hAltLit 5 = (768, 28512, 1182480) := rfl
private theorem trAltRow_6 : traceMomentsRow hAltLit 6 = (768, 28512, 1182480) := rfl
private theorem trAltRow_7 : traceMomentsRow hAltLit 7 = (768, 28512, 1182480) := rfl
private theorem trAltRow_8 : traceMomentsRow hAltLit 8 = (768, 28512, 1182480) := rfl
private theorem trAltRow_9 : traceMomentsRow hAltLit 9 = (768, 28512, 1182480) := rfl
private theorem trAltRow_10 : traceMomentsRow hAltLit 10 = (768, 28512, 1182480) := rfl
private theorem trAltRow_11 : traceMomentsRow hAltLit 11 = (768, 28512, 1182480) := rfl
private theorem trOrdRow_0 : traceMomentsRow hOrdLit 0 = (720, 23328, 794448) := rfl
private theorem trOrdRow_1 : traceMomentsRow hOrdLit 1 = (720, 23328, 794448) := rfl
private theorem trOrdRow_2 : traceMomentsRow hOrdLit 2 = (720, 23328, 794448) := rfl
private theorem trOrdRow_3 : traceMomentsRow hOrdLit 3 = (720, 23328, 794448) := rfl
private theorem trOrdRow_4 : traceMomentsRow hOrdLit 4 = (720, 23328, 794448) := rfl
private theorem trOrdRow_5 : traceMomentsRow hOrdLit 5 = (720, 23328, 794448) := rfl
private theorem trOrdRow_6 : traceMomentsRow hOrdLit 6 = (720, 23328, 794448) := rfl
private theorem trOrdRow_7 : traceMomentsRow hOrdLit 7 = (720, 23328, 794448) := rfl
private theorem trOrdRow_8 : traceMomentsRow hOrdLit 8 = (720, 23328, 794448) := rfl
private theorem trOrdRow_9 : traceMomentsRow hOrdLit 9 = (720, 23328, 794448) := rfl
private theorem trOrdRow_10 : traceMomentsRow hOrdLit 10 = (720, 23328, 794448) := rfl
private theorem trOrdRow_11 : traceMomentsRow hOrdLit 11 = (720, 23328, 794448) := rfl
private theorem trAlt_234 : traceMoments234 hAltLit = (9216, 342144, 14189760) := by
  unfold traceMoments234; simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, trAltRow_0, trAltRow_1, trAltRow_2, trAltRow_3, trAltRow_4, trAltRow_5, trAltRow_6, trAltRow_7, trAltRow_8, trAltRow_9, trAltRow_10, trAltRow_11]; rfl
private theorem trOrd_234 : traceMoments234 hOrdLit = (8640, 279936, 9533376) := by
  unfold traceMoments234; simp only [List.range, List.range.loop, List.foldl_cons, List.foldl_nil, trOrdRow_0, trOrdRow_1, trOrdRow_2, trOrdRow_3, trOrdRow_4, trOrdRow_5, trOrdRow_6, trOrdRow_7, trOrdRow_8, trOrdRow_9, trOrdRow_10, trOrdRow_11]; rfl
def checkHermiteRolleWeights : Bool :=
  let dl : Int := 1722448; let lo0 : Int := 12383525; let lo1 : Int := 6023472; let lo2 : Int := 3401920; let lo3 : Int := -2550912; let lo4 : Int := 3161483
  let du : Int := 75393164; let hi0 : Int := 444903651; let hi1 : Int := -350885304; let hi2 : Int := 374567760; let hi3 : Int := 2638944; let hi4 : Int := 9853393
  (lo0 + lo2 + lo4 == 11 * dl) &&
  (24 * lo0 + lo1 + 50 * lo2 + lo3 + 8 * lo4 == 288 * dl) &&
  (576 * lo0 + 48 * lo1 + 2500 * lo2 + 100 * lo3 + 64 * lo4 == 9216 * dl) &&
  (13824 * lo0 + 1728 * lo1 + 125000 * lo2 + 7500 * lo3 + 512 * lo4 == 342144 * dl) &&
  (331776 * lo0 + 55296 * lo1 + 6250000 * lo2 + 500000 * lo3 + 4096 * lo4 == 14189760 * dl) &&
  (236600 * (50 * lo1 + 24 * lo3) == 27467 * (24 * 50 * dl)) &&
  (hi0 + hi2 + hi4 == 11 * du) &&
  (16 * hi0 + hi1 + 38 * hi2 + hi3 + 72 * hi4 == 288 * du) &&
  (256 * hi0 + 32 * hi1 + 1444 * hi2 + 76 * hi3 + 5184 * hi4 == 9216 * du) &&
  (4096 * hi0 + 768 * hi1 + 54872 * hi2 + 4332 * hi3 + 373248 * hi4 == 342144 * du) &&
  (65536 * hi0 + 16384 * hi1 + 2085136 * hi2 + 219488 * hi3 + 26873856 * hi4 == 14189760 * du) &&
  (2188648 * (38 * hi1 + 16 * hi3) == (-634617) * (16 * 38 * du))
theorem thm13_bz_trace_moments_and_hermite_rolle_weights :
    buildAllPetrieEntries false = hOrdLit ∧
    traceBZ hAltLit = 288 ∧ traceBZ hOrdLit = 288 ∧
    traceMoments234 hAltLit = (9216, 342144, 14189760) ∧
    traceMoments234 hOrdLit = (8640, 279936, 9533376) ∧
    (9216 - 8640 = 24 * 24) ∧
    checkHermiteRolleWeights = true := by
  exact ⟨hOrdLit_eq_derived, rfl, rfl, trAlt_234, trOrd_234, rfl, rfl⟩

-- THEOREM 14: D_4 Wilson-loop 90-deg vs 60-deg geometry & L=6 cubic-torus wrap diagnosis
def countPairType (targetDot : Int) : Nat :=
  (List.range 12).foldl (fun acc i => (List.range 12).foldl (fun acc2 j =>
    if i < j && vDot (posRoot i) (posRoot j) == targetDot then acc2 + 1 else acc2) acc) 0
def countL6WrapPairs : Nat :=
  (List.range 12).foldl (fun acc i => (List.range 12).foldl (fun acc2 j =>
    let ei := posRoot i; let ej := posRoot j
    if i < j && vDot ei ej == 0 then
      let s := vAdd ei ej
      if (3 * s.1) % 6 == 0 && (3 * s.2.1) % 6 == 0 && (3 * s.2.2.1) % 6 == 0 && (3 * s.2.2.2) % 6 == 0
      then acc2 + 1 else acc2
    else acc2) acc) 0
theorem thm14_wilson_loop_geometry_and_l6_counts :
    countPairType 0 = 18 ∧ (countPairType 1 + countPairType (-1) = 48) ∧
    countL6WrapPairs = 6 ∧ (18 - countL6WrapPairs = 12) ∧
    (6 ^ 4 / 2 = 648) ∧ (648 * 12 = 7776) ∧ (648 * 32 = 20736) ∧ (648 * 72 = 46656) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end D4GlobalCosetGapPositivstellensatz
