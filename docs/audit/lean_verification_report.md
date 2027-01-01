# Lean 4 Formal Verification Report

**Toolchain:** `leanprover/lean4:v4.14.0` (`Lean (version 4.14.0, x86_64-w64-windows-gnu, commit 410fab728470, Release)`)  
**External Dependencies:** None (pure Lean 4 core; zero Mathlib dependencies)  
**Source File:** `lean/CyclicTransducer.lean` (namespace `Syracuse`)  
**Lake Configuration:** `lean/lakefile.lean` (`@[default_target] lean_lib «CyclicTransducer»`)

---

## 1. Summary of Static & Trust Hygiene Checks

A full pattern scan across `lean/CyclicTransducer.lean` confirmed:
- `sorry`: **0 occurrences** (only inside header documentation text explaining absence of gaps)
- `admit`: **0 occurrences**
- `axiom`: **0 declarations**
- `unsafe`: **0 declarations**
- `implemented_by` / `extern`: **0 declarations**
- `native_decide`: **0 uses**

All proofs depend exclusively on Lean 4's standard logical kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) or zero axioms (`rfl` / `decide`).

---

## 2. Theorem-by-Theorem Formal Verification & Axiom Matrix

| Manuscript Claim | Lean Declaration (`Syracuse.*`) | Compiles | Verified Axioms (`#print axioms`) | Assumptions / Notes |
| :--- | :--- | :---: | :--- | :--- |
| Table I: 18/20 active rules | `active_transitions_eq_eighteen` | Yes | None | Decidable finite enumeration |
| Table I: `|Q| = 5`, `|Γ| = 4` | `state_count_eq_five`, `symbol_count_eq_four` | Yes | None | Exact cardinality |
| `(D, $)`, `(D, @)` undefined | `unreachable_D_blank`, `unreachable_D_sentinel` | Yes | None | Definitional `rfl` |
| Deterministic operational steps | `step_deterministic`, `steps_deterministic` | Yes | None | Partial functional determinism |
| Rightward sweep framing | `steps_runListRight` | Yes | `propext`, `Quot.sound` | Matches `step` over arbitrary `Tape` |
| Leftward rewind to cell 0 | `steps_E_rewind_and_bounce` | Yes | `propext`, `Quot.sound` | Requires `t.get 0 = @` & non-`@` prefix |
| LSB encoding bijection | `bitsVal_posBits`, `posBits_eq_of_isPosBinary` | Yes | `propext`, `Quot.sound` | Arbitrary `n ≥ 1` |
| Bit-length power bounds | `posBits_len_bounds` | Yes | `propext`, `Quot.sound` | $2^{L-1} \le n < 2^L$ |
| $T$ vs $\widetilde{T}$ & fixed pt. `2` | `syracuseTilde_iter_oddCore`, `syracuseTilde_fixed_iff` | Yes | `propext`, `Quot.sound` | Proves $\widetilde{T}(n)=n \iff n=2$ |
| $\Delta\head \in \{1,2\}$ bounds | `syracuseTilde_len_bounds`, `headStep_bounds` | Yes | `propext`, `Classical.choice`, `Quot.sound` | Holds for all $n \ge 1$ |
| Exact carry-adder & no `D` exit | `runListRight_posBits_add`, `odd_core_pass_blank` | Yes | `propext`, `Classical.choice`, `Quot.sound` | Invariant $w + 2c(q') = 3b + c(q)$ |
| Single-word operational soundness | `word_pass_sound_blank` | Yes | `propext`, `Classical.choice`, `Quot.sound` | Arbitrary $n \ge 1$ on `Tape` with `$^2` |
| Two-word pipeline isolation | `two_words_pass_isolated` | Yes | `propext`, `Classical.choice`, `Quot.sound` | Composition across `gap ≥ 2` |
| Local soliton translation `v=2` | `soliton_pass_exact` | Yes | `propext`, `Classical.choice`, `Quot.sound` | Exact `2*d + 10` `steps` proof |
| Finite-horizon Regime I (Case 3) | `regime_I_finite_horizon` | Yes | `propext`, `Quot.sound` | Unconditional for any horizon $H$ |
| Conditional Regime I (Case 1) | `regime_I_conditional_infinite` | Yes | `propext`, `Quot.sound` | Explicit `FiniteDriftSupremum` premise |
| Infinite-sup obstruction (Case 2) | `infinite_supremum_obstruction` | Yes | `propext`, `Quot.sound` | Explicit `UnboundedDrift` premise |
| $\gap=1$ collision vs $\gap \ge 2$ | `gap_one_collides`, `write_separation_sound` | Yes | `propext`, `Quot.sound` | Proves $\gap \ge 2$ threshold |
| Word-length invariant | `identical_words_gap_invariant` | Yes | `propext`, `Quot.sound` | Derived from `headStep`, `tailStep` |
| Collatz equivalence ($T$ vs $\widetilde{T}$) | `collatz_hyp_equiv` | Yes | `propext`, `Quot.sound` | Logical equivalence of hypotheses |
| Conditional global soliton array | `collatz_implies_soliton_array` | Yes | `propext`, `Quot.sound` | Explicit `CollatzSyracuseHyp` premise |
| Preimage inverse algebra | `reverse_exactness` | Yes | `propext`, `Quot.sound` | Exact $(m \cdot 2^k - 1)/3 = n$ |
| C1.1 `<7,1>, S=2` fusion (`1000111`) | `bench_7_1_S2_pass2_fusion` | Yes | None | Actual `steps` evaluation (`rfl`) |
| C1.3 `<27,27>, S=3` Pass 6 fusion | `bench_27_27_S3_pass6_fusion` | Yes | None | Actual `steps` evaluation (`rfl`) |
| `<27,27>` 45-pass drift peak `8` | `bench_27_27_peak_45` | Yes | None | 5-step chunked `rfl` certification |

---

## 3. Formal Dependency Structure

```text
Unconditional Core Machine Layer (0 extra hypotheses)
 ├── delta / Config / step / steps (step_deterministic)
 ├── LSB binary & 2-adic algebra (oddCore_mul_pow, syracuseTilde_fixed_iff)
 ├── Operational pass soundness (word_pass_sound_blank, two_words_pass_isolated)
 ├── Local soliton rigid motion (soliton_pass_exact: 2d+10 steps)
 └── Finite-horizon Regime I & Word-Length Invariant (regime_I_finite_horizon, identical_words_gap_invariant)
       │
       ├──▶ [Branch A: FiniteDriftSupremum] ──▶ regime_I_conditional_infinite
       ├──▶ [Branch B: UnboundedDrift]      ──▶ infinite_supremum_obstruction
       └──▶ [Branch C: CollatzSyracuseHyp]  ──▶ collatz_implies_soliton_array
                                                 (proves FiniteDriftSupremum + frozen gaps)
```

---

## 4. Reproducibility Commands

```bash
cd lean
lake clean
lake build
```
Note: Clean build verification output and `lean4checker` availability are logged in the final verification run.
