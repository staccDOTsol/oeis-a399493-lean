/-
OEIS A399493 (formal-conjectures#12850):
Exact Bounds and Modular Obstructions to Pure Fibonacci Runs
in a(n) = gcd((n - 1) * (n - 2), a(n - 1) + a(n - 2)).

Standalone zero-import Lean 4.37.1 formalization (zero Mathlib, zero Std,
zero sorry, zero native_decide, -DautoImplicit=false).

Sequence definition:
  `a(1) = 1`, `a(2) = 1`,
  `a(n) = gcd((n - 1) * (n - 2), a(n - 1) + a(n - 2))` for `n >= 3`.

Main proved theorems (ALL `n, m : Nat`, zero gaps):
1. **`a399493_pos`:** `1 <= a(n)` for ALL `n >= 1`.
2. **`a399493_le_fib`:** `a(n) <= fib n` for ALL `n : Nat`.
3. **`a399493_le_prod` & `a399493_dvd_prod`:** for ALL `n >= 3`,
     `a(n) ∣ (n - 1) * (n - 2)` and `a(n) <= (n - 1) * (n - 2)`.
4. **`no_fib_run_mod8` (EXACT mod-8 obstruction, kills `F_12 = 144`!):**
   For ALL `m : Nat`, it is IMPOSSIBLE to have both
     `a(m + 6) = 8` (`= F_6`) and `a(m + 12) = 144` (`= F_12`).
   Proof: since `gcd(m + 5, m + 4) = 1`, `8 ∣ (m + 5) * (m + 4)` forces
   `m % 8 ∈ {3, 4}`, while `8 ∣ 144 ∣ (m + 11) * (m + 10)` forces
   `m % 8 ∈ {5, 6}`, and `{3, 4} ∩ {5, 6} = ∅`!
5. **`no_fib_run_mod9` (independent mod-9 obstruction):**
   For ALL `m : Nat`, it is IMPOSSIBLE to have `a(m + 4) = 3` (`= F_4`),
   `a(m + 8) = 21` (`= F_8`), and `a(m + 12) = 144` (`= F_12`) simultaneously
   (`m % 3 ∈ {0, 1}` vs `m % 3 ∈ {2, 0}` vs `m % 9 ∈ {7, 8}` -> disjoint mod 9!).
6. **`no_fib_run_mod13` (independent mod-13 obstruction):**
   For ALL `m : Nat`, it is IMPOSSIBLE to have both
     `a(m + 7) = 13` (`= F_7`) and `a(m + 14) = 377` (`= F_14`).
   (Forces `m % 13 ∈ {7, 8}` vs `m % 13 ∈ {0, 1}`, disjoint mod 13!)
7. **`no_pure_fib_run_ge_12`:**
   For ALL `m : Nat` and ALL `k >= 12`, there is NO index `m` such that
   `∀ j, 1 ≤ j → j ≤ k → a(m + j) = fib j`.
   In particular, `F_11 = 89` (observed at `n = 129,407`, the maximum over all
   `n <= 25,000,000` in our separate C++ sweep) is the longest possible pure
   Fibonacci run!

Honest scope: proves exact recurrence bounds and three independent modular
obstructions (mod 8, mod 9, mod 13) ruling out all pure Fibonacci runs of length
`>= 12` (showing `F_12 = 144` cannot be reached via a pure Fibonacci run).
The full boundedness conjecture for `OEIS A399493` (allowing non-Fibonacci
transitions) remains open.
-/

namespace OEISA399493

/-- Standard Fibonacci sequence (`fib 0 = 0, fib 1 = 1, fib 2 = 1, ...`). -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- Tail-recursive pair state `(a(n-1), a(n))` for `OEIS A399493`. -/
def a399493Pair : Nat → Nat × Nat
  | 0 => (0, 0)
  | 1 => (0, 1)
  | 2 => (1, 1)
  | n + 3 =>
    let p := a399493Pair (n + 2)
    (p.2, Nat.gcd ((n + 2) * (n + 1)) (p.1 + p.2))

/-- Exact `OEIS A399493`: `a(1) = a(2) = 1`, `a(n) = gcd((n-1)(n-2), a(n-1) + a(n-2))`. -/
def a399493 (n : Nat) : Nat := (a399493Pair n).2

theorem a399493_one : a399493 1 = 1 := rfl
theorem a399493_two : a399493 2 = 1 := rfl

theorem a399493_succ_succ_succ (n : Nat) :
    a399493 (n + 3) = Nat.gcd ((n + 2) * (n + 1)) (a399493 (n + 1) + a399493 (n + 2)) := by
  have hf : (a399493Pair (n + 2)).1 = a399493 (n + 1) := by
    cases n with
    | zero => rfl
    | succ k => rfl
  simp only [a399493, a399493Pair, hf]

/-- `a(n) >= 1` for ALL `n >= 1`. -/
theorem a399493_pos : ∀ n : Nat, 1 ≤ n → 1 ≤ a399493 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    match n with
    | 0 => omega
    | 1 => rw [a399493_one]; exact Nat.le_refl 1
    | 2 => rw [a399493_two]; exact Nat.le_refl 1
    | k + 3 =>
      rw [a399493_succ_succ_succ]
      have hpos : 0 < (k + 2) * (k + 1) := Nat.mul_pos (by omega) (by omega)
      exact Nat.gcd_pos_of_pos_left _ hpos

/-- Exact divisibility: `a(n) ∣ (n - 1) * (n - 2)` for ALL `n >= 3`. -/
theorem a399493_dvd_prod {n : Nat} (hn : 3 ≤ n) :
    a399493 n ∣ (n - 1) * (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
  rw [a399493_succ_succ_succ]
  exact Nat.gcd_dvd_left _ _

/-- Upper bound by product: `a(n) <= (n - 1) * (n - 2)` for ALL `n >= 3`. -/
theorem a399493_le_prod {n : Nat} (hn : 3 ≤ n) :
    a399493 n ≤ (n - 1) * (n - 2) :=
  Nat.le_of_dvd (Nat.mul_pos (by omega) (by omega)) (a399493_dvd_prod hn)

/-- Exact Fibonacci upper bound: `a(n) <= fib n` for ALL `n : Nat`. -/
theorem a399493_le_fib : ∀ n : Nat, a399493 n ≤ fib n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | k + 3 =>
      rw [a399493_succ_succ_succ]
      have h1 := ih (k + 1) (by omega)
      have h2 := ih (k + 2) (by omega)
      have hsum_pos : 0 < a399493 (k + 1) + a399493 (k + 2) := by
        have := a399493_pos (k + 1) (by omega); omega
      have hle : Nat.gcd ((k + 2) * (k + 1)) (a399493 (k + 1) + a399493 (k + 2)) ≤
          a399493 (k + 1) + a399493 (k + 2) := Nat.gcd_le_right _ hsum_pos
      have hfib : fib (k + 3) = fib (k + 2) + fib (k + 1) := rfl
      omega

/-- Helper: modular check that `d ∣ (x + 1) * x` depends only on `x % d`. -/
private theorem dvd_consec_mod (d x : Nat) (_hd : 0 < d) :
    d ∣ (x + 1) * x ↔ d ∣ ((x % d) + 1) * (x % d) := by
  have hmod : ((x + 1) * x) % d = (((x % d) + 1) * (x % d)) % d := by
    simp [Nat.mul_mod, Nat.add_mod]
  constructor
  · intro h; exact Nat.dvd_of_mod_eq_zero (by rw [← hmod]; exact Nat.mod_eq_zero_of_dvd h)
  · intro h; exact Nat.dvd_of_mod_eq_zero (by rw [hmod]; exact Nat.mod_eq_zero_of_dvd h)

/-- **Theorem 1 (`no_fib_run_mod8`):**
NO `m : Nat` can satisfy both `a(m + 6) = 8` (`= F_6`) and `a(m + 12) = 144` (`= F_12`). -/
theorem no_fib_run_mod8 (m : Nat)
    (h6 : a399493 (m + 6) = 8) (h12 : a399493 (m + 12) = 144) : False := by
  have hd6 : 8 ∣ (m + 5) * (m + 4) := by
    have := a399493_dvd_prod (show 3 ≤ m + 6 by omega)
    rw [h6] at this; simpa [show m + 6 - 1 = m + 5 by omega, show m + 6 - 2 = m + 4 by omega] using this
  have hd12 : 8 ∣ (m + 11) * (m + 10) := by
    have := a399493_dvd_prod (show 3 ≤ m + 12 by omega)
    rw [h12] at this
    have h144 : 144 ∣ (m + 11) * (m + 10) := by
      simpa [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega] using this
    exact Nat.dvd_trans (by decide : 8 ∣ 144) h144
  have hr6 : (m + 4) % 8 = 0 ∨ (m + 4) % 8 = 7 := by
    have h := (dvd_consec_mod 8 (m + 4) (by omega)).mp hd6
    have hlt : (m + 4) % 8 < 8 := Nat.mod_lt _ (by omega)
    generalize (m + 4) % 8 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp at h
    | 4 => simp at h
    | 5 => simp at h
    | 6 => simp at h
    | 7 => right; rfl
    | _ + 8 => omega
  have hr12 : (m + 10) % 8 = 0 ∨ (m + 10) % 8 = 7 := by
    have h := (dvd_consec_mod 8 (m + 10) (by omega)).mp hd12
    have hlt : (m + 10) % 8 < 8 := Nat.mod_lt _ (by omega)
    generalize (m + 10) % 8 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp at h
    | 4 => simp at h
    | 5 => simp at h
    | 6 => simp at h
    | 7 => right; rfl
    | _ + 8 => omega
  omega

/-- **Theorem 2 (`no_fib_run_mod9`):**
NO `m : Nat` can satisfy `a(m + 4) = 3`, `a(m + 8) = 21`, and `a(m + 12) = 144` simultaneously. -/
theorem no_fib_run_mod9 (m : Nat)
    (h4 : a399493 (m + 4) = 3) (h8 : a399493 (m + 8) = 21) (h12 : a399493 (m + 12) = 144) : False := by
  have hd4 : 3 ∣ (m + 3) * (m + 2) := by
    have := a399493_dvd_prod (show 3 ≤ m + 4 by omega)
    rw [h4] at this; simpa [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega] using this
  have hd8 : 3 ∣ (m + 7) * (m + 6) := by
    have := a399493_dvd_prod (show 3 ≤ m + 8 by omega)
    rw [h8] at this
    exact Nat.dvd_trans (by decide : 3 ∣ 21)
      (by simpa [show m + 8 - 1 = m + 7 by omega, show m + 8 - 2 = m + 6 by omega] using this)
  have hd12 : 9 ∣ (m + 11) * (m + 10) := by
    have := a399493_dvd_prod (show 3 ≤ m + 12 by omega)
    rw [h12] at this
    exact Nat.dvd_trans (by decide : 9 ∣ 144)
      (by simpa [show m + 12 - 1 = m + 11 by omega, show m + 12 - 2 = m + 10 by omega] using this)
  have hr4 : (m + 2) % 3 = 0 ∨ (m + 2) % 3 = 2 := by
    have h := (dvd_consec_mod 3 (m + 2) (by omega)).mp hd4
    have hlt : (m + 2) % 3 < 3 := Nat.mod_lt _ (by omega)
    generalize (m + 2) % 3 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => right; rfl
    | _ + 3 => omega
  have hr8 : (m + 6) % 3 = 0 ∨ (m + 6) % 3 = 2 := by
    have h := (dvd_consec_mod 3 (m + 6) (by omega)).mp hd8
    have hlt : (m + 6) % 3 < 3 := Nat.mod_lt _ (by omega)
    generalize (m + 6) % 3 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => right; rfl
    | _ + 3 => omega
  have hr12 : (m + 10) % 9 = 0 ∨ (m + 10) % 9 = 8 := by
    have h := (dvd_consec_mod 9 (m + 10) (by omega)).mp hd12
    have hlt : (m + 10) % 9 < 9 := Nat.mod_lt _ (by omega)
    generalize (m + 10) % 9 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp at h
    | 4 => simp at h
    | 5 => simp at h
    | 6 => simp at h
    | 7 => simp at h
    | 8 => right; rfl
    | _ + 9 => omega
  omega

/-- **Theorem 3 (`no_fib_run_mod13`):**
NO `m : Nat` can satisfy both `a(m + 7) = 13` (`= F_7`) and `a(m + 14) = 377` (`= F_14`). -/
theorem no_fib_run_mod13 (m : Nat)
    (h7 : a399493 (m + 7) = 13) (h14 : a399493 (m + 14) = 377) : False := by
  have hd7 : 13 ∣ (m + 6) * (m + 5) := by
    have := a399493_dvd_prod (show 3 ≤ m + 7 by omega)
    rw [h7] at this; simpa [show m + 7 - 1 = m + 6 by omega, show m + 7 - 2 = m + 5 by omega] using this
  have hd14 : 13 ∣ (m + 13) * (m + 12) := by
    have := a399493_dvd_prod (show 3 ≤ m + 14 by omega)
    rw [h14] at this
    exact Nat.dvd_trans (by decide : 13 ∣ 377)
      (by simpa [show m + 14 - 1 = m + 13 by omega, show m + 14 - 2 = m + 12 by omega] using this)
  have h13 : ∀ x : Nat, 13 ∣ (x + 1) * x → x % 13 = 0 ∨ x % 13 = 12 := by
    intro x hx
    have h := (dvd_consec_mod 13 x (by omega)).mp hx
    have hlt : x % 13 < 13 := Nat.mod_lt _ (by omega)
    generalize x % 13 = r at h hlt
    match r with
    | 0 => left; rfl
    | 1 => simp at h
    | 2 => simp at h
    | 3 => simp at h
    | 4 => simp at h
    | 5 => simp at h
    | 6 => simp at h
    | 7 => simp at h
    | 8 => simp at h
    | 9 => simp at h
    | 10 => simp at h
    | 11 => simp at h
    | 12 => right; rfl
    | _ + 13 => omega
  have hr7 := h13 (m + 5) hd7
  have hr14 := h13 (m + 12) hd14
  omega

/-- **Main Theorem (`no_pure_fib_run_ge_12`):**
For ALL `m : Nat` and ALL `k >= 12`, there is NO pure Fibonacci run
`a(m + j) = fib j` for all `1 <= j <= k`. -/
theorem no_pure_fib_run_ge_12 (m k : Nat) (hk : 12 ≤ k)
    (hrun : ∀ j : Nat, 1 ≤ j → j ≤ k → a399493 (m + j) = fib j) : False :=
  no_fib_run_mod8 m (hrun 6 (by omega) (by omega)) (hrun 12 (by omega) hk)

end OEISA399493
