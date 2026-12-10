import Mathlib

abbrev Hardin229589Row (q k : ℕ) := Fin k → Fin q

def hardin229589BondDefects {q k : ℕ} (E : Finset (Fin k × Fin k))
    (r t : Hardin229589Row q k) : ℕ :=
  (E.filter fun e => r e.1 = t e.2).card

def hardin229589TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    Hardin229589Row q k → List (Hardin229589Row q k) → ℕ
  | _, [] => 0
  | r, t :: ts =>
    hardin229589BondDefects V r t + hardin229589BondDefects H t t +
      hardin229589TailDefects H V t ts

def hardin229589Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (Hardin229589Row q k) → ℕ
  | [] => 0
  | r :: rs => hardin229589BondDefects H r r + hardin229589TailDefects H V r rs

/-- No bonds join cells of a single column. -/
def hardin229589Within : Finset (Fin 4 × Fin 4) := ∅

/-- The row indices of the seven bonds from one column to the next. -/
def hardin229589Between : Finset (Fin 4 × Fin 4) :=
  {(0, 0), (1, 1), (2, 2), (3, 3), (1, 0), (2, 1), (3, 2)}

/-- Every smaller colour has already occurred in the chosen order. -/
def hardin229589Canonical {C : Type*} [LT C] {k : ℕ} (P : C → Fin k) : Prop :=
  ∀ i b, b < P i → ∃ j, j < i ∧ P j = b

/-- The literal count, using the row-major order of rank i*n+j. -/
def hardin229589Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun A : Fin 4 × Fin n → Fin 3 =>
    @hardin229589Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A) :=
    fun _ => by unfold hardin229589Canonical; infer_instance
  (Finset.univ.filter fun A : Fin 4 × Fin n → Fin 3 =>
    hardin229589Defects hardin229589Within hardin229589Between
      (List.ofFn fun j i => A (i, j)) = 1 ∧
    (@hardin229589Canonical (Fin 4 × Fin n)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 A)).card

/-- The empirical recurrence in OEIS A229589. The index is t+13. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ,
    (hardin229589Count (t + 13) : ℤ) =
      18 * hardin229589Count (t + 12) - 111 * hardin229589Count (t + 11) +
      282 * hardin229589Count (t + 10) - 333 * hardin229589Count (t + 9) +
      180 * hardin229589Count (t + 8) - 36 * hardin229589Count (t + 7)
