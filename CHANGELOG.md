# Changelog

## 2026-12-29T14:22:00Z

- Initial release of `oeis-a399493-lean`.
- Added `OEISA399493.lean` (`271` lines, `11,015` bytes, SHA256 `30c35750bdd77aab17b11af28a7fe0549965d08f1811eefb81ceac8de2390824`): standalone zero-import Lean `4.37.1` proof of exact recurrence bounds and three independent modular obstructions (mod 8, mod 9, mod 13) ruling out all pure Fibonacci runs of length `>= 12` in OEIS A399493 (`formal-conjectures#12850`).
- Added MIT `LICENSE`, `README.md`, `CHANGELOG.md`, and `SHA256SUMS.txt`.
- Verification: Lean `4.37.1` (`-DautoImplicit=false`) passes with `0` errors, `0` warnings, `0` `sorry`, `0` `native_decide`, `0` imports, and all exported theorems strictly within `[propext, Classical.choice, Quot.sound]`.
- 2026-12-29: Added GitHub Sponsors banner (one-time or monthly) at top of `README.md` and `.github/FUNDING.yml` (no code/proof files modified).
