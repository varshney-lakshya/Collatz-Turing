# Audit and Repair Change Log

This log records all significant mathematical, formal-verification, manuscript, bibliographic, and build corrections performed during the comprehensive project audit.

---

## 1. Lean 4 Formalization (`lean/CyclicTransducer.lean`, `lean/lakefile.lean`)

1. **`lean/lakefile.lean`:** Added `@[default_target]` to `lean_lib «CyclicTransducer»` so plain `lake build` compiles the formalization by default (previously `lake build` succeeded vacuously without compiling `CyclicTransducer.lean`).
2. **Operational Execution Model (`Section 2` & `3`):** Replaced disconnected numerical placeholders with an explicit semi-infinite `Tape` model (finite prefix + implicit `@^ω` right extension), `Config`, deterministic `step`, multi-step `steps`, composition lemmas (`steps_add`, `steps_compose`), extensional `TapeEq`, rightward frame soundness (`steps_runListRight`), horizon reflection (`step_A_horizon`), and non-destructive rewind (`steps_E_rewind_and_bounce`).
3. **Arithmetic & Unreachability Proofs (`Section 4` & `5`):** Added fuel-structural LSB binary encoding `posBits`, 2-adic decomposition (`oddCore_mul_pow`, `posBits_decomp`), Syracuse commutation (`syracuseTilde_iter_oddCore`), unique fixed point (`syracuseTilde_fixed_iff`), carry-adder soundness (`runListRight_posBits_add`, proving exit states stay in `{B, C}` so `(D, $)` and `(D, @)` are unreachable for all `n ≥ 1`), single-word operational correctness (`word_pass_sound_blank`), and two-word isolation (`two_words_pass_isolated`).
4. **Soliton Dynamics (`Section 6`):** Replaced trivial `def solitonTailVelocity := 2; rfl` with `soliton_pass_exact`, proving directly over `steps` that `@ $^d 01 @^ω` translates rigidly by `+2` cells in `2d + 10` steps for every `d : Nat`.
5. **Collision Safety & Collatz Dependency (`Section 7` & `8`):** Added `dMaxHorizon`, `regime_I_finite_horizon` (unconditional Case 3), `regime_I_conditional_infinite` (Case 1), `infinite_supremum_obstruction` (Case 2), `gap_one_collides` (correcting the earlier misleading `regime_I_collision_freedom` claim at `gap ≥ 1`), derived `identical_words_gap_invariant` from `headStep`/`tailStep`, and explicitly parameterized global soliton convergence on `CollatzSyracuseHyp` (`collatz_implies_soliton_array`, proved equivalent to `OddCollatzHyp` via `collatz_hyp_equiv`).
6. **Executable Benchmarks (`Section 9`):** Added kernel-verified execution traces `bench_7_1_S2_pass2_fusion` (establishing true fused output `@$$1000111@`), `bench_27_27_S3_pass6_fusion`, and `bench_27_27_peak_45` (`D_max(27,27) = 8`).

## 2. Manuscript & Bibliography (`paper/paper_revised.tex`, `paper/references_verified.bib`)

1. **Page-1 Footer Removal:** Removed `\thanks{...}` intro footnote on page 1 per author request, retaining clean `\IEEEauthorblockN`/`\IEEEauthorblockA` header and moving repository/DOI metadata to `Reproducibility Statement`.
2. **File Consolidation:** Replaced outdated `paper/syracuse_cyclic_array.tex` and `.pdf` with audited `paper/paper_revised.tex`, `paper/paper_revised.pdf`, and `paper/references_verified.bib` (`IEEEtran` 6 pages, 0 warnings, 0 overfull boxes).
3. **Mathematical & Numerical Repairs:**
   - Added Section II (Related Work) distinguishing `M'` from Pascal Michel (2014) `(5, 4)` scalar machines and classical RTM literature (Bennett, Morita et al., Axelsen & Glück).
   - Fixed cumulative drift index convention ($\Delta_i(0)=0$, $\tau=0..t-1$) and replaced unjustified $\max_{t\ge 0}$ with $\sup_{t\ge 0}$, explicitly separating Cases 1–5.
   - Corrected Section VII empirical values (`<7, 1>, S=2` fuses into `1000111`, step 24; `<27, 27>` true peak at Pass 33 has `L = 13`, `D_max = 8`, `S_min = 10`, `min gap = 7` for `S = 15`).
   - Replaced all 3 inaccurate/fabricated citations (`baiocchi2001`, `michel2010`, `yokoyama2020`) with verified primary references.

## 3. Build & Repository Documentation (`Makefile`, `README.md`, `docs/audit/`)

1. Updated `Makefile` (`MAIN = paper_revised`, added `lean` target, `bibtex` step, `preflight` checks).
2. Updated `README.md` to reflect audited theorems, `paper/paper_revised.*`, and `docs/audit/` reports.
3. Created `docs/audit/{mathematical_audit.md, lean_verification_report.md, citation_audit.md, change_log.md}`.
