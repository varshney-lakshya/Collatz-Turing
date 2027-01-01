# Literature Search and Citation Verification Audit

**Scope:** All bibliographic references in the audited manuscript `paper/paper_revised.tex` and `paper/references_verified.bib`, plus prior-art novelty analysis against small Collatz Turing machines and reversible Turing machine literature.

---

## 1. Citation Verification Table

| Key | Bibliographic Status | Primary Record Checked | Supported Claim in Paper | Audit Action |
| :--- | :--- | :--- | :--- | :--- |
| `lagarias1985` | **Verified** | J. C. Lagarias, *Amer. Math. Monthly* 92(1):3–23 (1985) | Standard Collatz / Syracuse formulation | Retained in `references_verified.bib` |
| `terras1976` | **Verified** | R. Terras, *Acta Arithmetica* 30(3):241–252 (1976) | Stopping-time framing of $3x+1$ | Retained |
| `conway1972` | **Verified** | J. H. Conway, *Proc. 1972 Number Theory Conf.*, pp. 49–52 | Undecidability of generalized Collatz maps | Retained |
| `margenstern2000` | **Verified** | M. Margenstern, *Theor. Comput. Sci.* 231(2):217–251 (2000) | Small Turing machine decidability frontiers | Retained |
| `woods2009` | **Verified** | D. Woods & T. Neary, *Theor. Comput. Sci.* 410(4–5):443–450 (2009) | Survey of small universal TM state-symbol complexity | Retained |
| `baiocchi2001` (old) | **Fabricated / Incorrect** | Old entry cited *Complex Systems* 13(1):33–48 (actual author: Hillol Kargupta) | Intended cellular automata simulation of $3x+1$ | **Replaced** with C. Baiocchi & M. Margenstern, *Proc. LCCS'2001*, Univ. Paris 12, pp. 37–45, 2001 |
| `michel2010` (old) | **Fabricated / Mismatched** | Old entry cited *Proc. 6th MCU, LNCS 6140, pp. 110–123* (LNCS 6140 is CPAIOR 2010) | Small Collatz Turing machines & closest `(5, 4)` baseline | **Replaced** with P. Michel, *"Simulation of the Collatz $3x+1$ function by Turing machines,"* arXiv:1409.7322 / HAL `hal-01067747` (2014) |
| `bennett1973` | **Verified** | C. H. Bennett, *IBM J. Res. Dev.* 17(6):525–532 (1973), DOI `10.1147/RD.176.0525` | Foundational logically reversible Turing machine model | **Added** to support reversible comparison |
| `morita1989` | **Verified** | K. Morita, A. Shirasaki, Y. Gono, *IEICE Trans.* E72(3):223–228 (1989) | 1-tape 2-symbol reversible Turing machine architecture | **Added** |
| `fredkin1982` | **Verified** | E. Fredkin & T. Toffoli, *Int. J. Theor. Phys.* 21(3–4):219–253 (1982) | Conservative reversible logic foundations | Retained |
| `yokoyama2020` (old) | **Fabricated / Mismatched** | Old entry cited *T. Yokoyama, LNCS 12227, pp. 3–18* (LNCS 12227 pp. 3–32 is Marek Perkowski) | Function universality and semantics of reversible Turing machines | **Replaced** with H. B. Axelsen & R. Gl\"uck, *Acta Informatica* 53(5), 2016, DOI `10.1007/s00236-015-0253-y` (pages omitted as unverified) |
| `moura2021` | **Verified** | L. de Moura & S. Ullrich, *CADE-28*, LNCS 12699, pp. 625–635, DOI `10.1007/978-3-030-79876-5_37` | Lean 4 theorem prover & kernel verification | Retained (DOI added) |
| `wolfram2002` | **Verified** | S. Wolfram, *A New Kind of Science*, Wolfram Media, ISBN `978-1579550080` (2002) | Open cellular automaton embedding context | Retained (ISBN added) |
| `varshney2026notes` | **Artifact Record** | Zenodo DOI `10.5281/zenodo.24223304`, Nov. 2026 (matches local `CITATION.cff`) | Software/proof archive citation (non-peer-reviewed artifact) | Clearly labeled as artifact archive |

---

## 2. Prior-Art Novelty Analysis

- **Closest Known State-Symbol Footprint:** Pascal Michel (2014, arXiv:1409.7322) constructed a **5-state, 4-symbol** halting Collatz simulator (and a 3-state, 4-symbol non-halting simulator) operating on scalar integers in base $3$.
- **Distinction & Scoped Novelty of $\mathcal{M}'$:** Machine $\mathcal{M}'$ does **not** claim unconstrained minimal state count for scalar Collatz simulation (Michel's non-halting $3 \times 4$ machine has fewer states). Instead, $\mathcal{M}'$ contributes a cyclic multi-trajectory pipelined architecture in LSB-first binary $\{0, 1\}$ with dynamic buffer `$` and stationary boundary `@` whose novelty lies in analyzing and formally proving inter-word spatial drift, the $\gap_t \ge 2$ isolation boundary, finite-horizon vs. conditional collision-safety regimes, and rigid $v = 2$ soliton array formation.
- **State Minimality Boundary:** Because unconstrained 4-state impossibility under equivalent binary pipelined assumptions has not been proved, 5-state minimality is explicitly scoped as an open problem rather than a claimed theorem.
