# Autonomous Multi-Trajectory Syracuse Transducers: Collision-Free Tape Architectures, Drift Invariants, and Conditional Soliton Arrays

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24223304.svg)](https://doi.org/10.5281/zenodo.24223304)
[![Lean 4](https://img.shields.io/badge/Lean_4-v4.14.0-blue.svg)](https://leanprover.github.io/)
[![Formal Verification](https://img.shields.io/badge/Verification-0_sorry-success.svg)](lean/CyclicTransducer.lean)
[![Format](https://img.shields.io/badge/Format-IEEEtran_6_pages-blue.svg)](paper/syracuse_transducer.pdf)
[![License: MIT](https://img.shields.io/badge/License-MIT-yellow.svg)](LICENSE)

This repository provides the formal mathematical specification, **pure Lean 4 operational and arithmetic formalization (`leanprover/lean4:v4.14.0`, zero external dependencies, zero `sorry`s, standard axioms only)**, Python discrete-event regression suite, primary-source BibTeX bibliography, and IEEE manuscript (`paper/syracuse_transducer.tex` / `paper/syracuse_transducer.pdf`) for the autonomous 5-state, 4-symbol cyclic Syracuse transducer `M'`.

---

## 1. System Model and Audited Theoretical Scope

Machine `M'` operates on a semi-infinite tape over `ℕ` (`Γ = {@, $, 0, 1}`, `Q = {A, B, C, D, E}`):

```text
T_0 = @ w(N_1) $^S_1 w(N_2) $^S_2 ... w(N_n) $^S_n @^ω
```

- **Exact Single-Pass Map:** Each pass over an isolated positive integer `n ≥ 1` computes `T̃(n) = (3 * odd(n) + 1) / 2`, related to the accelerated Syracuse map `T` via `odd(T̃^t(n)) = T^t(odd(n))`, with unique positive fixed point `n = 2` (`01₂`).
- **Undefined Cells Unreachability:** Carry states `{B, C, D}` maintain exact invariant `w + 2·c(q') = 3·b + c(q)` (`c(B)=2, c(C)=1, c(D)=0`). Because every positive binary word terminates in MSB `1`, exit into `(D, $)` or `(D, @)` is proved unreachable for all `n ≥ 1`.
- **Exact Collision Boundary:** Between interior words `N_i` and `N_{i+1}`, `gap_t ≥ 2` is both necessary and sufficient for isolated non-interfering execution (`two_words_pass_isolated`, `gap_one_collides`).
- **Five Drift Regimes:** Unrestricted `D_max = sup_{t ≥ 0} Δ_i(t)` is not assumed finite unconditionally. Finite-horizon `D_max^(H)` holds unconditionally (`regime_I_finite_horizon`); infinite supremum `D_max = +∞` admits no fixed finite initial buffer (`infinite_supremum_obstruction`); and under the explicit Collatz hypothesis `CollatzSyracuseHyp`, `D_max` is proved finite and all trajectories settle into rigid `v = 2` travelling solitons (`collatz_implies_soliton_array`).

![Single-word tape cell coordinates and bit-serial execution](paper/figures/fig1_tape_execution.png)
![Space-time inter-word displacement mechanics](paper/figures/fig2_drift_mechanics.png)

---

## 2. Transition Function Specification (`M'`)

| State | `@` | `$` | `0` | `1` | Role |
| :---: | :---: | :---: | :---: | :---: | :--- |
| **A** | `(@, L, E)` | `($, R, A)` | `($, R, A)` | `($, R, B)` | Leading-zero erasure, odd-core entry, horizon reflection |
| **B** | `(0, R, C)` | `(0, R, C)` | `(0, R, C)` | `(1, R, B)` | Carry `c = 2` addition / flush step 1 |
| **C** | `(1, R, A)` | `(1, R, A)` | `(1, R, D)` | `(0, R, B)` | Carry `c = 1` addition / flush step 2 |
| **D** | `⊥` | `⊥` | `(0, R, D)` | `(1, R, C)` | Carry `c = 0` internal zero propagation |
| **E** | `(@, R, A)` | `($, L, E)` | `(0, L, E)` | `(1, L, E)` | Non-destructive leftward rewind to left wall `@` |

---

## 3. Repository Structure

```text
Collatz-Turing/
|-- paper/
|   |-- syracuse_transducer.tex        # IEEEtran 6-page manuscript (LaTeX source)
|   |-- syracuse_transducer.pdf        # Compiled 6-page IEEEtran PDF (0 overfull boxes)
|   |-- references.bib                 # Primary-source BibTeX database
|   `-- figures/
|       |-- fig1_tape_execution.png    # Single-word execution illustration
|       `-- fig2_drift_mechanics.png   # Space-time drift mechanics
|-- lean/
|   |-- lakefile.lean                  # Lake build configuration (@[default_target])
|   |-- lean-toolchain                 # Pinned to leanprover/lean4:v4.14.0
|   `-- CyclicTransducer.lean          # Full operational & arithmetic Lean 4 proofs
|-- simulator/
|   `-- verify_cyclic_transducer.py    # Discrete-event Python regression suite
|-- docs/
|   |-- notes.txt                      # Original working notes
|   |-- challenge.txt                  # Benchmark definitions and open challenges
|   `-- audit/
|       |-- mathematical_audit.md      # Complete proof, assumption, and adversarial audit
|       |-- lean_verification_report.md# Theorem traceability & #print axioms results
|       |-- citation_audit.md          # Bibliographic & prior-art verification report
|       `-- change_log.md              # Full modification history and justifications
|-- Makefile                           # Automated Lean, Python, and PDF build targets
|-- CITATION.cff                       # Citation metadata
|-- LICENSE                            # MIT License
`-- README.md                          # Reproduction guide
```

---

## 4. Exact Reproduction Guide

### 4.1 Compiling the Lean 4 Formalization
Requires `elan` / Lean `v4.14.0` (automatically selected by `lean/lean-toolchain`). Zero external packages are required.
```bash
cd lean
lake clean
lake build
```
Single-file check (or paste into [live.lean-lang.org](https://live.lean-lang.org/)):
```bash
cd lean
lake env lean CyclicTransducer.lean
```

### 4.2 Running the Python Regression Simulator
```bash
python simulator/verify_cyclic_transducer.py
```

### 4.3 Building the IEEE Manuscript (`pdflatex` + `bibtex`)
```bash
cd paper
pdflatex -interaction=nonstopmode syracuse_transducer.tex
bibtex syracuse_transducer
pdflatex -interaction=nonstopmode syracuse_transducer.tex
pdflatex -interaction=nonstopmode syracuse_transducer.tex
```
Or run everything via `make preflight` (on Unix/GNU Make environments).

---

## 5. Author

**Lakshya Varshney**  
Department of Electronics and Telecommunication Engineering  
COEP Technological University, Pune 411005, Maharashtra, India  
Email: [contact.lakshyavarshney@gmail.com](mailto:contact.lakshyavarshney@gmail.com)  
ORCID: [0009-0004-7688-1091](https://orcid.org/0009-0004-7688-1091)  
GitHub: [@varshney-lakshya](https://github.com/varshney-lakshya)
