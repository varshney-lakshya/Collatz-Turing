# Mathematical Proof, Assumption, and Adversarial Audit

**Target System:** Autonomous 5-state, 4-symbol cyclic Syracuse transducer $\mathcal{M}'$  
**Audited Manuscript:** `paper/syracuse_transducer.tex`  
**Audit Standard:** Adversarial first-principles verification separating unconditional local/finite-horizon theorems from conditional global claims and open problems.

---

## 1. Reconstructed Mathematical Specification

1. **Domains & Operators:**
   - Operand domain: $\mathbb{Z}_{\ge 1} = \{1, 2, 3, \dots\}$ (positive integers); odd cores $\oddcore(n) \in 2\mathbb{N}+1$; 2-adic valuation $\nu_2(n) \in \mathbb{N}$ with $n = \oddcore(n)\cdot 2^{\nu_2(n)}$.
   - Accelerated Syracuse map: $T(m) = (3m+1)/2^{\nu_2(3m+1)}$ on odd $m \ge 1$.
   - Single-pass transducer map: $\widetilde{T}(n) = (3\,\oddcore(n) + 1)/2$ on $\mathbb{Z}_{\ge 1}$, mapping into $\mathbb{Z}_{\ge 2}$.
   - Proven link (`lem:syracuse_commute`): $\oddcore(\widetilde{T}^t(n)) = T^t(\oddcore(n))$ for all $n \ge 1, t \ge 0$, and unique fixed point $\widetilde{T}(n) = n \iff n = 2$.
   - Non-injectivity: $\widetilde{T}(1) = \widetilde{T}(2) = 2$; local invertibility requires retaining $\nu_2(n)$ via tape shift $\Delta\tail$.
2. **Tape & Alphabet:**
   - $\Gamma = \{@, \$, 0, 1\}$, $Q = \{A, B, C, D, E\}$, semi-infinite cells $\mathbb{N}$.
   - Cell $0$ holds stationary left reflector `@`. Active positive integers are encoded LSB-first in $\{0,1\}^*$ ending in MSB `1` of length $L(n) = \lfloor \log_2 n \rfloor + 1$. Adjacent words are separated by `$^{S_i}$. Cells beyond the finite active prefix hold infinite right-absorbing sentinel `@^\omega`.
3. **One Pass:** Starts at $(A, 1, \tau)$, sweeps rightward across all words, reflects at $(A, @)$ into leftward rewind state $E$, and finishes when $(E, @) = (@, R, A)$ bounces at cell $0$ back to $(A, 1, \tau')$.

---

## 2. Complete 20-Cell Transition Audit Table

| State | Read | Write | Dir | Next | Mathematical Purpose / Boundary Behavior |
| :---: | :---: | :---: | :---: | :---: | :--- |
| **A** | `@` | `@` | `L` | **E** | Right horizon reflection; initiates non-destructive leftward rewind |
| **A** | `$` | `$` | `R` | **A** | Traverse inter-word delimiter blank unchanged |
| **A** | `0` | `$` | `R` | **A** | Erase trailing zero to blank (`Δtail` contribution `+1`, divides power of 2) |
| **A** | `1` | `$` | `R` | **B** | Consume odd-core LSB `1` (`m = 2x+1`), inject carry `c = 2` (`3x + 2`) |
| **B** | `0` | `0` | `R` | **C** | Carry `c = 2` on `0`: `3(2r) + 2 = 0 + 2(3r + 1)` → emit `0`, next `c = 1` |
| **B** | `1` | `1` | `R` | **B** | Carry `c = 2` on `1`: `3(2r+1) + 2 = 1 + 2(3r + 2)` → emit `1`, next `c = 2` |
| **B** | `$` | `0` | `R` | **C** | Carry `c = 2` flush step 1 into buffer `$` |
| **B** | `@` | `0` | `R` | **C** | Terminal-word carry `c = 2` flush step 1 into `@^\omega` horizon |
| **C** | `0` | `1` | `R` | **D** | Carry `c = 1` on `0`: `3(2r) + 1 = 1 + 2(3r + 0)` → emit `1`, next `c = 0` |
| **C** | `1` | `0` | `R` | **B** | Carry `c = 1` on `1`: `3(2r+1) + 1 = 0 + 2(3r + 2)` → emit `0`, next `c = 2` |
| **C** | `$` | `1` | `R` | **A** | Terminal carry `c = 1` flush completes word; enters `$` / next word in **A** |
| **C** | `@` | `1` | `R` | **A** | Terminal-word carry `c = 1` flush completes into `@^\omega`; exits in **A** |
| **D** | `0` | `0` | `R` | **D** | Carry `c = 0` on `0`: `3(2r) + 0 = 0 + 2(3r + 0)` → emit `0`, next `c = 0` |
| **D** | `1` | `1` | `R` | **C** | Carry `c = 0` on `1`: `3(2r+1) + 0 = 1 + 2(3r + 1)` → emit `1`, next `c = 1` |
| **D** | `$` | `⊥` | `—` | `—` | Undefined; proved unreachable (`isFlushState`) since MSB of $n \ge 1$ is `1` |
| **D** | `@` | `⊥` | `—` | `—` | Undefined; proved unreachable since reading MSB `1` never returns **D** |
| **E** | `0` | `0` | `L` | **E** | Non-destructive leftward rewind over `0` |
| **E** | `1` | `1` | `L` | **E** | Non-destructive leftward rewind over `1` |
| **E** | `$` | `$` | `L` | **E** | Non-destructive leftward rewind over `$` |
| **E** | `@` | `@` | `R` | **A** | Left wall cell $0$ bounce; begins next computational pass at cell $1$ |

---

## 3. Proof-Obligation Table

| Claim | Required Assumptions | Proof Strategy | Status | Remaining Gap |
| :--- | :--- | :--- | :--- | :--- |
| $\bot$ unreachability & single-word soundness | $n \ge 1$, buffer $\ge 2$ blanks (`$^2$) | Structural induction on `posBits x` with carry invariant $w + 2c(q') = 3b + c(q)$ | **Proved** (Theorem 1) | None |
| Displacement bounds ($\Delta\tail = z+1$, $\Delta\head \in \{1,2\}$) | Word isolation up to pass $t$ | Binary length bounds $2^{L-1} \le n < 2^L$ applied to $m < \widetilde{T}(m) \le 2m$ | **Proved** (Lemma 2) | None |
| Exact threshold $\gap_t \ge 2$ (necessary & sufficient) | Interior adjacent words on semi-infinite tape | Frame theorem + witness trace on State `B` carry flush at `gap = 1` | **Proved** (Lemma 3) | None |
| Regime I Case 1 (unrestricted finite $\sup$) | Explicit $\mathcal{D}_{\max}(N_i, N_{i+1}) < +\infty$ | Induction on $t \ge 0$ with $\Delta_i(0) = 0$ baseline | **Proved (Conditional)** | Finiteness of $\mathcal{D}_{\max}$ is open without $\mathcal{H}_{\mathrm{Collatz}}$ |
| Regime I Case 2 (infinite $\sup$ obstruction) | $\mathcal{D}_{\max}(N_i, N_{i+1}) = +\infty$ | For any $S_i \in \mathbb{N}$, unboundedness yields $t$ with $\Delta_i(t) > S_i - 2$ | **Proved** (Theorem 2.2) | Existence of infinite $\mathcal{D}_{\max}$ pair open |
| Regime I Case 3 (finite horizon $H$) | $H \in \mathbb{N}$, $S_i \ge \mathcal{D}_{\max}^{(H)} + 2$ | Max over finite domain $\{0,\dots,H\}$ always exists in $\mathbb{N}$ | **Proved (Unconditional)** | None |
| Word-length invariant ($\Delta\gap_t = -\Delta L_t$) | Identical words $N_i = N_{i+1}$, isolated to $t$ | Telescoping sum via $L(n_t) = z_t + L(m_t)$ | **Proved** (Proposition 2) | None |
| Local soliton propagation ($v = 2$) | Configuration $\mathcal{C}(d) = @\,\$^d\,\texttt{01}\,@^\omega$ | Exact $2d+10$ step operational execution (`soliton_pass_exact`) | **Proved (Unconditional)** | None |
| Global soliton array & $\mathcal{D}_{\max} < \infty$ | Explicit Collatz hypothesis $\mathcal{H}_{\mathrm{Collatz}}$ | Finite arrival $t^* = \max \sigma_i$, then constant $\Delta_i(t) = \Delta_i(t^*)$ | **Proved (Conditional)** | Depends on Collatz conjecture |
| Reversible companion $\mathcal{M}'_{\mathrm{rev}}$ | Left-to-right sequential uncoupling | Algebraic inverse $n = (m \cdot 2^k - 1)/3$ proved; automaton open | **Open Construction** | Concrete 1D RTM transition table unconstructed |
| 4-state impossibility (state minimality) | Equivalent $\Gamma = \{@, \$, 0, 1\}$, cyclic pipelining | Framed explicitly as open problem | **Open Problem** | Formal search / lower bound proof needed |

---

## 4. Adversarial Review Findings & Resolutions (Q1–Q15)

| # | Severity | Original Defect Location | Mathematical Explanation | Resolution Implemented | Contribution Impact |
| :-: | :---: | :--- | :--- | :--- | :--- |
| 1 | **Critical** | `syracuse_cyclic_array.tex` Sec. VII | Claimed Lean verified operational semantics & drift, but `CyclicTransducer.lean` only checked arithmetic inequalities on disconnected constants without `Config`/`step`. | Built full `Tape`, `Config`, `step`, `steps`, `word_pass_sound_blank`, `two_words_pass_isolated`, and `soliton_pass_exact` proofs. | Restores 100% formal soundness. |
| 2 | **Critical** | `syracuse_cyclic_array.tex` Eq. (5) & Thm. 1 | Used $\max_{t\ge 0}$ assuming finiteness of $\mathcal{D}_{\max}$; summed $\tau=0..t$ missing $\Delta_i(0)=0$ baseline (allowing $\mathcal{D}_{\max} < 0$ and invalid $S_i < 2$). | Re-indexed $\Delta_i(t) = \sum_{\tau=0}^{t-1}(\dots)$ with $\Delta_i(0)=0$, replaced $\max$ by $\sup$, and separated Cases 1–5 cleanly. | Fixes foundational index and finiteness bugs. |
| 3 | **High** | `CyclicTransducer.lean` `regime_I_collision_freedom` | Proved `S > D_max ⇒ gap ≥ 1` as "collision freedom", even though `gap = 1` **collides** when flushing in State `B`. | Proved `gap_one_collides` and `write_separation_sound` establishing `gap ≥ 2` as exact boundary. | Clarifies true threshold. |
| 4 | **High** | `syracuse_cyclic_array.tex` Sec. VI-A (C1.1) | Stated `<7, 1>, S=2` fused into `100011` at Pass 2; actual execution emits terminal carry bit into cell 9, fusing into **`1000111`** (step 24 overrun). | Verified in both Python and Lean (`bench_7_1_S2_pass2_fusion`); corrected manuscript to `1000111` (`@$$1000111@`). | Fixes factual simulation error. |
| 5 | **High** | `syracuse_cyclic_array.tex` Sec. VI-C | Claimed `D_max(27,27)+2 = 7` and `gap_t >= 10` for `S=15`; full orbit of `27` peaks at Pass 33 (`n=4616`, `L=13`), giving **`D_max = 8`**, `S_min = 10`, and `min gap = 7`. | Verified across all 45 passes in Python and Lean (`bench_27_27_peak_45`); corrected manuscript values. | Fixes factual orbit bound error. |
| 6 | **Medium** | `syracuse_cyclic_array.tex` Lemma 1 | Missing time index on $k_t = \nu_2(3\oddcore(N)+1)$ and confused $T^{t-1}(N)$ with $\widetilde{T}^t(N)$. | Proved Lemma 1 (`lem:syracuse_commute`) and indexed $n_{i,t}, m_{i,t}, z_{i,t}$ explicitly. | Eliminates notation ambiguity. |
| 7 | **Medium** | `syracuse_cyclic_array.tex` Sec. II-B | Described carry in `{0, 1}` with `D` handling "internal zero propagation", obscuring the exact invariant `c ∈ {2, 1, 0}` (`B, C, D`). | Derived exact carry equation $w + 2c(q') = 3b + c(q)$ and proved `(D, $)/(D, @)` unreachability. | Strengthens Section IV. |
| 8 | **Medium** | `syracuse_cyclic_array.tex` Sec. VII | Had 3 fabricated/mismatched bibliography entries (`baiocchi2001`, `michel2010`, `yokoyama2020`). | Replaced with verified citations (`citation_audit.md`) and added Related Work vs Pascal Michel (2014). | Prevents citation rejection. |
| 9 | **Low** | `lean/lakefile.lean` | Missing `@[default_target]` caused plain `lake build` to skip `CyclicTransducer.lean`. | Added `@[default_target]` and verified clean build. | Ensures full build reproducibility. |
