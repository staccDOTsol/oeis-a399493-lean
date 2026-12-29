> **Support independent research (one-time or monthly):** [Sponsor on GitHub Sponsors](https://github.com/sponsors/staccDOTsol)

# oeis-a399493-lean

Standalone zero-import Lean `4.37.1` proof of exact recurrence bounds and three independent modular obstructions (mod 8, mod 9, mod 13) ruling out all pure Fibonacci runs of length `>= 12` in [OEIS A399493](https://oeis.org/A399493) ([google-deepmind/formal-conjectures#12850](https://github.com/google-deepmind/formal-conjectures/pull/12850)):

`a(1) = a(2) = 1`, `a(n) = gcd((n - 1) * (n - 2), a(n - 1) + a(n - 2))` for `n >= 3`.

## Proved theorems (ALL `n, m, k : Nat`, zero gaps)

1. **`a399493_pos`, `a399493_dvd_prod`, `a399493_le_prod`, `a399493_le_fib`:**
   `1 <= a(n) <= fib n`, `a(n) | (n - 1) * (n - 2)`, and `a(n) <= (n - 1) * (n - 2)`.
2. **`no_fib_run_mod8`:** No `m : Nat` satisfies both `a(m + 6) = 8` (`= F_6`) and `a(m + 12) = 144` (`= F_12`). (`8 | (m + 5)(m + 4)` forces `(m + 4) % 8 in {0, 7}`, while `8 | (m + 11)(m + 10)` forces `(m + 10) % 8 in {0, 7}`, which is impossible.)
3. **`no_fib_run_mod9`:** Independent mod-9 obstruction ruling out `a(m + 4) = 3`, `a(m + 8) = 21`, and `a(m + 12) = 144` simultaneously.
4. **`no_fib_run_mod13`:** Independent mod-13 obstruction ruling out `a(m + 7) = 13` and `a(m + 14) = 377` simultaneously.
5. **`no_pure_fib_run_ge_12`:** For all `m : Nat` and all `k >= 12`, no `m` has `a(m + j) = fib j` for all `1 <= j <= k`. In particular, `F_11 = 89` (observed at `n = 129,407`, the maximum over `n <= 25,000,000` in our C++ sweep) is the longest possible pure Fibonacci run.

## Honest scope

- **Proved:** Exact recurrence bounds and three independent modular obstructions (mod 8, mod 9, mod 13) ruling out all pure Fibonacci runs of length `>= 12`.
- **Open:** The full boundedness conjecture for `OEIS A399493` (allowing non-Fibonacci transitions) remains open.

## Verification

```sh
elan run leanprover/lean4:v4.37.1 lean -DautoImplicit=false OEISA399493.lean
shasum -a 256 -c SHA256SUMS.txt
```

- Lean `4.37.1` (`-DautoImplicit=false`): `0` errors, `0` warnings, `0` imports, `0` `set_option`, `0` `sorry`, `0` `native_decide`.
- `#print axioms`: `a399493_one`, `a399493_two` use `0` axioms; `a399493_succ_succ_succ` uses `[propext]`; all `8/8` headline theorems strictly `[propext, Classical.choice, Quot.sound]`.

## Author

Solo formalization by [@staccoverflow](https://x.com/staccoverflow).
