# The finite Hermite window does not minimize the finite Balian–Low energy in odd dimension d ≥ 5

**Conjecture V.2 of Lammers and Stampe, in the form quoted by Park (arXiv:2612.12331, p. 2), has two clauses for odd d: the nonvanishing clause is true for every odd d, and the minimality clause is true for d = 1 and d = 3 and false for every odd d ≥ 5.**

Version 1.0.1, 2026-12-30.

## Statement

Let N = d^2. The difference energy of a vector f of length N is E_N(f) = ‖Df‖² + ‖DFf‖², where D is the cyclic difference operator and F is the unitary discrete Fourier transform. A window f is admissible if its d^2 translates and modulates by multiples of d form an orthonormal basis. Put A_d = d^2 E_N, and let a_d be the minimum of A_d over the admissible windows. Let g_{0,d} be the finite Hermite function, that is, the positive unit ground state of E_N, and let f_d be the finite Hermite window, the admissible window whose finite Zak transform has the phases of the finite Zak transform of g_{0,d}. These are the definitions (1.1)–(1.5) of Park (arXiv:2612.12331).

The conjecture says that for odd d the finite Zak transform of g_{0,d} has no zero and that f_d minimizes E_N among admissible windows. We use Conjecture V.2 in the form quoted by Park, p. 2; all statements below refer to this form.

- **Theorem A.** For every odd d ≥ 5, f_d is not a critical point of A_d on the admissible windows. Turning one entry of its Zak transform decreases A_d with derivative at most −1/4. In particular f_d is not a local minimum.
- **Theorem B.** For every odd d ≥ 5 the finite Zak transform of g_{0,d} has no zero, and its phases differ from those of the Gaussian Zak transform by at most 0.3968/d^2.
- **Theorem C.** For every odd d ≥ 5, A_d(f_d) − a_d ≥ 1/25.
- **Theorem D.** As d → ∞ through the odd integers, lim inf (A_d(f_d) − a_d) ≥ 0.0629198067247.
- **Proposition 6.1.** For d = 1 and d = 3 the finite Zak transform of g_{0,d} has no zero and f_d is a minimizer. For d = 3 the minimizer is unique up to a constant phase, and a_3 = 7.57573264609….

## How each statement is supported

| Statement | Written proof | Lean 4 | `verify.py` |
|---|---|---|---|
| f_d is not critical and not a local minimum | Theorem A, every odd d ≥ 5 | **formalized for all sufficiently large odd d** | constants for d ≥ 21; interval enclosures for d = 5, …, 19 |
| the minimality clause is false | Theorem 1.1, every odd d ≥ 5 | **formalized** as the negation of the statement for all odd d | as above |
| lim inf ≥ 0.0629198067247 | Theorem D | **formalized**, also as A_d(f_d) − a_d ≥ 0.0629198067247 for all sufficiently large odd d | exact sum over 295680 edges |
| nonvanishing, distance 0.3968/d^2 | Theorem B, every odd d ≥ 5 | nonvanishing for large odd d (Park's library) | constants for d ≥ 21; interval enclosures for d = 5, …, 19 |
| A_d(f_d) − a_d ≥ 1/25 | Theorem C, every odd d ≥ 5 | — | constants for d ≥ 21; explicit windows for d = 5, …, 19 |
| d = 1 and d = 3 | Proposition 6.1 | d = 1 formalized | positive definiteness for d = 3 |

"Sufficiently large" in the Lean statements means that a threshold exists; its value is not explicit, because the constants of the library are not. The explicit range d ≥ 5, the constant 0.3968, and the case d = 3 rest on the written proof and on `verify.py`.

## Relation to earlier work

| | Park, arXiv:2612.12331 | this work |
|---|---|---|
| zeros of the Zak transform of g_{0,d} | none for all sufficiently large odd d | none for every odd d |
| A_d(f_d) / a_d | tends to 1 | not used |
| A_d(f_d) − a_d | at most 7π log log d + O(1) | at least 1/25 for every odd d ≥ 5; lower limit at least 0.0629198067247 |
| exact or local optimality of f_d | not asserted ("The result does not assert exact or local optimality in a fixed dimension", p. 1) | true for d = 1, 3; false for every odd d ≥ 5 |

Since a_d grows like 2π log d, a bounded gap is compatible with a quotient tending to 1, as Park also points out.

The repository [DelicateNorman/pc-90240-critical](https://github.com/DelicateNorman/pc-90240-critical) (December 2026) cites Theorems 1.1 and 4.1 of Park and treats a different problem, lattices on the real line near the critical cell area.

## The Lean 4 theorems

The project in `lean/` depends on Park's library `BLTAudit`, repository [JosiahPark/balian-low-palomar](https://github.com/JosiahPark/balian-low-palomar), license CC0 1.0, at the fixed commit `c89bc3c62cc67e590500236703ad9074b38275ea`, and through it on Mathlib v4.36.0. The library is downloaded by `lake`; no file of it is contained in this archive. The definitions of the energy, of admissible windows, of the finite Zak transform, of g_{0,d}, f_d and a_d are those of the library.

```lean
theorem hermiteCand_not_critical :
    ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d → ¬ IsCriticalWindow (hermiteCand d)

theorem gap_eventually : ∃ D : ℕ, ∀ (d : ℕ) [NeZero d], D ≤ d → Odd d →
    aMin d + 0.0629198067247 ≤ scaledEnergy (hermiteCand d)

theorem minimality_clause_false : ¬ ∀ (d : ℕ) [NeZero d], Odd d →
    ∀ f : ZMod (d * d) → ℂ, Admissible f → energy (hermiteCand d) ≤ energy f
```

| Theorem (namespace `FHG`) | Statement |
|---|---|
| `hermiteCand_not_critical` | for large odd d, f_d is not a critical point |
| `hermiteCand_not_isLocalMinOn` | for large odd d, f_d is not a local minimum on the admissible windows |
| `gap_eventually`, `liminf_gap` | Theorem D, as an inequality for large odd d and as a lower limit |
| `minimality_clause_false` | the minimality clause for all odd d is false |
| `minimality_clause_one` | for d = 1 the window f_1 is a minimizer |
| `nonvanishing_clause_eventually` | the nonvanishing clause for large odd d (theorem of the library, restated) |

`IsCriticalWindow f` means: along every smooth curve of admissible windows through f, the derivative of A_d at f is zero whenever it exists. No proof contains `sorry` or uses `native_decide`. The theorems depend on the three standard axioms `propext`, `Classical.choice` and `Quot.sound`.

## Files

| File | Content |
|---|---|
| `MANUSCRIPT.pdf`, `MANUSCRIPT.tex` | the paper (12 pages) and its LaTeX source |
| `lean/FiniteHermiteGabor/` | nine Lean modules; `Main.lean` contains the final theorems |
| `lean/CheckAxioms.lean` | prints the final statements and their axioms |
| `lean/lean-toolchain`, `lean/lakefile.toml`, `lean/lake-manifest.json` | Lean 4.36.0 and all dependencies at fixed revisions |
| `verify.py` | exact verification program, Python standard library only |
| `data/windows_d5_19.json` | rational windows with smaller energy than f_d for d = 5, …, 19 |
| `data/patch383_octant.txt` | the 18336 integers of the patch in Theorem D |
| `CITATION.cff`, `.zenodo.json` | citation and archive metadata |
| `SHA256SUMS.txt` | SHA-256 values of the other files |
| `LICENSE`, `.gitattributes` | MIT License; line-ending rules |

## Checking the formal proof

[elan](https://github.com/leanprover/elan) selects the toolchain from `lean-toolchain`. In the folder `lean`:

```
lake exe cache get                                   # prebuilt Mathlib files
lake build                                           # compiles BLTAudit and this project
lake env lean CheckAxioms.lean                       # prints the statements and their axioms
```

The library compiles in about three minutes and the modules of this project in less than one minute on a computer with 12 cores; one process needs up to 8 GB of memory.

The modules can be replayed in the Lean kernel one at a time:

```
for m in CoreLimit Window PatchGain Noncritical Symmetry PatchEval PatchData PatchCheck Main; do
  lake env leanchecker FiniteHermiteGabor.$m || echo "$m failed"
done
```

A check with the type checker `nanoda`, which permits exactly the three standard axioms (the export has about 430 MB):

```
lake env leanexport FiniteHermiteGabor -- FHG.hermiteCand_not_critical FHG.hermiteCand_not_isLocalMinOn FHG.gap_eventually FHG.liminf_gap FHG.minimality_clause_false FHG.minimality_clause_one FHG.nonvanishing_clause_eventually > export.txt
echo '{"export_file_path": "export.txt", "permitted_axioms": ["propext", "Classical.choice", "Quot.sound"], "unpermitted_axiom_hard_error": true, "nat_extension": true, "string_extension": true, "pp_to_stdout": true, "print_success_message": true}' > nanoda.json
lake env nanoda_bin nanoda.json
```

The last line is `Checked 58327 declarations with no errors`.

## Checking the written proofs

Python 3.9 or later is required. The run takes a few seconds.

```
python3 -I verify.py                # exit status 0 if every check passes
python3 -I verify.py --force-fail   # damages one datum in each of the 8 layers; exit status 1 when all are rejected
```

The first command ends with `CHECKS=104 FloatOps=0 AstDiv=0 BAD=0` and `EXIT=0`, the second with `PLANTED=8 REJECTED=8 EXIT=1`. All numbers are integers, fractions, or intervals with end points in 2^(−224) ℤ and outward rounding. The layers are

1. the interval arithmetic itself, on known values;
2. the energy identity between E_N and its form in Zak coordinates, for d = 3 and 5;
3. d = 1 and d = 3 (Proposition 6.1);
4. d = 5, 7, …, 19 (Theorems A, B and C);
5. d ≥ 21: the constants of Sections 3 and 4 (Theorem B);
6. d ≥ 21: the torque of Theorem A and the eight-point patch of Theorem C;
7. the patch with 147456 points of Theorem D;
8. the agreement of `data/patch383_octant.txt` with the table in the Lean source.

To rebuild the PDF, run `pdflatex MANUSCRIPT.tex` three times.

## Open questions

- whether A_d(f_d) − a_d is bounded, whether it converges, and the value of its limit;
- the asymptotic expansion of a balanced phase function far from the centre, including the order of its remainder term;
- whether windows close to f_d are trapped near a local minimum of A_d;
- a formal proof with the explicit range d ≥ 5.

## References

- M. Lammers and S. Stampe, *The finite Balian–Low conjecture*, SampTA 2015, IEEE, pp. 139–143. [doi:10.1109/SAMPTA.2015.7148867](https://doi.org/10.1109/SAMPTA.2015.7148867)
- A. Nigam, *Optimal Finite Gabor Windows and the Additive Gap of the Hermite Construction*, [GitHub release v1.0.0](https://github.com/AbhinavNigam123/finite-gabor-windows/releases/tag/v1.0.0), December 27, 2026.
- S. Nitzan and J.-F. Olsen, *Balian–Low type theorems in finite dimensions*, Math. Ann. 373 (2019), 643–677. [doi:10.1007/s00208-018-1719-3](https://doi.org/10.1007/s00208-018-1719-3)
- J. Park, *Relative asymptotic optimality of finite Hermite Gabor windows*, [arXiv:2612.12331v1](https://arxiv.org/abs/2612.12331v1), 2026.
- J. Park, Lean 4 libraries [balian-low-palomar](https://github.com/JosiahPark/balian-low-palomar) (used here) and [balian-low-asymptotics-hermitian-optimality](https://github.com/JosiahPark/balian-low-asymptotics-hermitian-optimality), CC0 1.0, 2026.
- X. Zhang and Z. Cui, *The photon cost just above one critical cell*, GitHub repository [pc-90240-critical](https://github.com/DelicateNorman/pc-90240-critical), 2026.
- The mathlib Community, *The Lean mathematical library*, CPP 2020, pp. 367–381. [doi:10.1145/3372885.3373824](https://doi.org/10.1145/3372885.3373824)

## Contact and license

Kangsu Kim (KΛRMA Research) · ORCID [0009-0003-3133-8151](https://orcid.org/0009-0003-3133-8151) · KARMA082@proton.me

Repository: https://github.com/karma012382/finite-hermite-gabor-noncritical-lean4

MIT License, see `LICENSE`. The Lean library of Park is used under CC0 1.0 and keeps its own license.

If you build on these results, please cite this release and let us know: https://thebenchmarque.com/karma-research#krForm

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.
