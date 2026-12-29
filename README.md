# Lower bounds 25, 28 and 31 for truncated binary polynomial multiplication of lengths 10, 11 and 12, with Lean 4 proofs

Let R(T_n) be the bilinear complexity over F₂ of the product of two binary polynomials of degree less than n modulo x^n. We prove R(T₁₀) ≥ 25, R(T₁₁) ≥ 28 and R(T₁₂) ≥ 31. The best lower bounds published before are 24, 27 and 29 (Wang, arXiv:2603.07280v11; Pokhriyal, arXiv:2612.34217v1, Section VIII). We also prove R(T₉) ≥ 22, which equals the bound published by Scientist42 (doi:10.5281/zenodo.24774918). With the published upper bounds this gives 22 ≤ R(T₉) ≤ 25, 25 ≤ R(T₁₀) ≤ 30, 28 ≤ R(T₁₁) ≤ 34 and 31 ≤ R(T₁₂) ≤ 38.

A bilinear algorithm with r products gives an ascending weight flag of length r: subspaces V₁ ⊂ … ⊂ V_n of F₂^r with dim V_i = i in which every vector of V_i outside V_{i−1} has weight at least i. Puncturing repeatedly at minimum-weight representatives shows that such a flag has length at least FG(n) = Σ_{j<n} ⌈(n−j)/2^j⌉, and that a flag of length exactly FG(n) has a fixed block normal form. For n = 9, 10, 11 this normal form is encoded as a CNF formula. The three formulas are unsatisfiable, which gives FG(n) + 1 = 22, 25, 28. Explicit flags of these lengths show that 22, 25 and 28 are the shortest flag lengths, so flags alone give no larger bound for these n.

Lean 4.37.1, with the core library Init only and without any axiom, proves R(T_n) ≥ FG(n) for every n, so R(T₁₂) ≥ 31 needs no computation outside the Lean kernel. It also proves, for every n, that unsatisfiability of the CNF formula implies R(T_n) ≥ FG(n) + 1. Two steps lie outside the kernel: the DIMACS numbering of the three formulas, which tools/DumpCNF.lean and the independent integer program verify.py reproduce byte for byte, and their unsatisfiability, which the verified checker cake_lpr confirms from LRAT proofs.

KΛRMA Research · Kangsu Kim · ORCID 0009-0003-3133-8151 · KARMA082@proton.me  
Version 1.0.0 · 2026-12-29 · MIT

## Results

| n | FG(n) | Previous lower bound | This package | How | Upper bound |
| ---: | ---: | --- | ---: | --- | ---: |
| 9 | 21 | 22 (Scientist42); 21 (Wang) | **22**, equal to Scientist42 | Lean reduction + LRAT | 25 |
| 10 | 24 | 24 (Wang) | **25** | Lean reduction + LRAT | 30 |
| 11 | 27 | 27 (Wang) | **28** | Lean reduction + LRAT | 34 |
| 12 | 31 | 29 (Pokhriyal, Section VIII) | **31** | Lean only | 38 |
| every n | FG(n) | | FG(n) | Lean only | |

The upper bounds are those of Pokhriyal (arXiv:2612.34217v1, Table I; the algorithms are in Tables VII and VIII); Scientist42 gives 25, 30 and 34 as well. For the flag lengths the package proves f₂(1..9) = 22, f₂(1..10) = 25 and f₂(1..11) = 28, where f₂(1..n) is the least length of an ascending weight flag. FG(1), …, FG(16) = 1, 3, 5, 8, 10, 13, 16, 19, 21, 24, 27, 31, 33, 36, 39, 42.

## What is proved inside and outside the Lean kernel

Inside the kernel (Lean 4.37.1, Init only, no axioms, no `sorry`, no `native_decide`):

1. `rank_ge_FG`: for every n, every bilinear F₂ algorithm for T_n has at least FG(n) products. `rank12_ge_31` is the case n = 12.
2. `rank_ge_FG_succ`: for every n, if the symbolic CNF `emitTightCNF n` is unsatisfiable, every algorithm has at least FG(n) + 1 products. `rank9_ge_22`, `rank10_ge_25`, `rank11_ge_28` are the cases n = 9, 10, 11.
3. `rank_of_dimacs`: the same conclusion from a numbered clause list d with `Printed key (emitTightCNF n) d` (every decoded clause of d belongs to the symbolic CNF) and `NumberUNSAT d`.
4. `flag9_22_witness`, `flag10_25_witness`, `flag11_28_witness`: explicit flags of lengths 22, 25, 28, checked by `decide +kernel`; with the hypotheses of item 2, `flag9_22`, `flag10_25`, `flag11_28` give the exact shortest lengths.

Outside the kernel:

5. That the clause lists of f9_21_tight.cnf, f10_24_tight.cnf and f11_27_tight.cnf are numbered forms of `emitTightCNF n` in the sense of `Printed`. The Lean program tools/DumpCNF.lean, the independent integer program verify.py and the shipped files agree byte for byte.
6. That the three DIMACS files are unsatisfiable. LRAT proofs of 68,444,546, 429,124,714 and 1,062,126,547 bytes are checked by cake_lpr, a proof checker verified in CakeML.

## Public Lean statements

All in [TruncPolyF2Lower/PublicAPI.lean](TruncPolyF2Lower/PublicAPI.lean), namespace `TruncPolyF2Lower`. The definitions there do not use the vocabulary of the library.

| Declaration | Statement |
| --- | --- |
| `MyT n a b k` | coefficient k of a·b mod x^n, that is ⊕_{t ≤ k} a_t b_{k−t} |
| `MyAlg n r U V W` | `MyT n a b k = ⊕_{c<r} ⟨U c, a⟩ ⟨V c, b⟩ W c k` for all a, b, k: a bilinear F₂ algorithm with r products |
| `fg n` | Σ_{j<n} (n − j + 2^j − 1) / 2^j with natural-number division, `fg_values : fg 9 = 21 ∧ fg 10 = 24 ∧ fg 11 = 27 ∧ fg 12 = 31` |
| `rank_ge_FG` | `MyAlg n r U V W → fg n ≤ r`, every n |
| `rank12_ge_31` | `MyAlg 12 r U V W → 31 ≤ r` |
| `rank9_ge_22`, `rank10_ge_25`, `rank11_ge_28` | `UNSAT (emitTightCNF n) → MyAlg n r U V W → 22 / 25 / 28 ≤ r` |
| `rank_ge_FG_succ`, `rank_of_dimacs` | the general forms of the previous line |
| `flag9_22`, `flag10_25`, `flag11_28` | `UNSAT (emitTightCNF n) → FlagExact n N` for N = 22, 25, 28 |
| `flag9_22_witness`, `flag10_25_witness`, `flag11_28_witness` | `Flag n N`, no hypothesis |
| `FG_eq_fg` | the library's `FG n` equals `fg n` |
| `alg_nonvacuous` | `MyAlg 1 1` holds for the one-product algorithm |

## How the proof works

| Step | Modules | Content |
| --- | --- | --- |
| Algorithms to flags | `Rank`, `Count`, `End`, `Main` | For a with first nonzero coefficient k, the coefficients k, …, n−1 of a·b determine b₀, …, b_{n−k−1} (`triangular`), so the vector (⟨u_c, a⟩)_c has weight at least n − k (`rank_slice`). The images of x^{n−i}, …, x^{n−1} span V_i (`rank_to_flag`, `standard_flag`). |
| Length bound and normal form | `Base`, `Blocks` | Shift identity wt(g+v) + wt(v) = wt(g) + 2·wt_{Ω∖supp g}(v) (`balance`). A minimum-weight head g gives wt_{Ω∖supp g}(v) ≥ wt(v)/2 on the lower flag (`min_wt_puncture_step`, `puncture`). Iterating gives blocks of sizes at least ⌈(n−s)/2^s⌉ (`iterated_puncture_blocks`); a flag of length FG(n) has blocks of exactly these sizes, no further coordinates, and columns sorted inside each block (`tight_fg_exact_partition`, `within_block_lex_equiv`, `normalize`). |
| Normal form to CNF | `Gate`, `Counter`, `Layout`, `CNF` | In the block with pivot level p, rows above p are 0, row p is 1, rows below p are free variables. For each nonzero combination of rows the weight condition is a cardinality constraint on XOR gates (`gates_ok`, `counter_ok`); non-strict lexicographic comparators order the columns in a block (`compare_ok`). `tight_flag_satisfies_cnf` and `rank_lower` close the reduction. |
| Witnesses | `Witness` | Rows `w9`, `w10`, `w11` checked by a verified Boolean checker (`ok_sound`) and `decide +kernel`. |
| Public statements | `PublicAPI` | Textbook definitions and the equality `FG_eq_fg`. |

The nine modules in `TruncPolyF2Lower/Support/` are an axiom-free arithmetic library (reflective checkers `nring` and `lin`, integer laws, finite sums, division and powers). They also contain results on (+,×)-chains that the reduction does not use.

## The CNF files

| File | Variables | Clauses | Free variables | Effective masks | SHA-256 |
| --- | ---: | ---: | ---: | ---: | --- |
| f9_21_tight.cnf | 59,782 | 115,954 | 127 | 509 | `850c656ecdc0d0bcc5d41029581ee8c6ad94007e11a3d4cdcf69b46b8fff9ced` |
| f10_24_tight.cnf | 157,229 | 305,992 | 165 | 1,021 | `990f109037e5870a390506df5b72dcf68fd531b26921126a4e3d27feb0496e54` |
| f11_27_tight.cnf | 399,704 | 779,293 | 207 | 2,045 | `8377b11d90c7fe0f54e75f44ef854d6ee173223b50dddda6509fdaa8ff150d96` |

Free variables are numbered first, column by column and then by increasing row; the other variables at their first occurrence. Repeated XOR clauses (79,836, 221,592 and 584,820) are written once. The .map files show the variable numbers of the free entries, with T and F for the fixed ones. Of the 2^n − 1 nonzero combinations, only the two whose condition holds automatically produce no clauses.

## Reproduction

Requirements: Python 3.8 or later; Lean 4.37.1 (elan reads `lean-toolchain`); bash; for the LRAT step, `cake_lpr`. `check.sh` runs `leanchecker`, `leanexport` and `nanoda_bin` from `$(lean --print-prefix)/bin`, the bin folder of the `lean` on `PATH` (or of `$LEAN`). That folder must contain `lean`, `leanchecker` and `leanexport` of the same Lean 4.37.1 build and a compatible `nanoda_bin`.

```sh
sha256sum -c SHA256SUMS.txt                     # all files of the archive
python3 verify.py                               # integers only; BAD=0 EXIT=0 (about 10 s)
python3 verify.py --force-fail                  # one fault per layer is refused; EXIT=1
python3 verify.py --n12                         # size of the tight CNF for n = 12 (not decided)
python3 build.py                                # 21 modules, source scan, AxScan, #print axioms; BUILD_OK
bash check.sh                                   # leanchecker --fresh, export, --from-export, nanoda; CHECK_OK
LEAN_PATH=build lean --run tools/DumpCNF.lean out    # writes the three CNFs (about 7 minutes)
python3 verify_lrat.py --lrat-dir LRAT_DIR      # 3/3 VERIFIED UNSAT EXIT=0
python3 verify_lrat.py --lrat-dir LRAT_DIR --force-fail    # a one-byte change is refused; EXIT=1
python3 tools/pdf_ascii.py MANUSCRIPT.pdf       # the commands in the PDF are plain ASCII
```

`LRAT_DIR` is the folder obtained by unpacking the certificate archive. On Windows, `--wsl` runs cake_lpr inside WSL and `--cake-lpr CMD` names the checker. cake_lpr exits with code 0 also when it rejects a proof, so verify_lrat.py reads the line `s VERIFIED UNSAT` from its output. The files written by tools/DumpCNF.lean can be compared with `cmp`, or with `sha256sum` against [data/CNF_LRAT_SHA256.txt](data/CNF_LRAT_SHA256.txt).

`build.py` writes into `build/` only. `check.sh` uses the `leanchecker`, `leanexport` and `nanoda_bin` binaries of the same toolchain; the export starts from the 455 declarations that no other declaration uses, whose dependency closure contains every declaration of the package.

## Open questions

The exact values of R(T₉), …, R(T₁₂) are open. It is not known whether f₂(1..12) ≥ 32; the tight CNF for n = 12 has 1,032,001 variables and 2,014,542 clauses and has not been decided. For n = 9, 10, 11 the witnesses show that ascending weight flags give no bound above FG(n) + 1, so a larger lower bound has to use more of the structure of T_n.

## Certificate archive

The LRAT proofs are distributed separately as `truncated-poly-rank-f2-lower-lrat-v1.0.0.tar.xz` (226,372,452 bytes, SHA-256 `dd9cbc65f4f417a1d7e327b42caea6aa565c82f2684580cd3dd6951a192047d0`). It contains f9_21_tight, f10_24_tight and f11_27_tight with the extensions .cnf, .lrat and .map, and a SHA256SUMS.txt; the same hashes are in [data/CNF_LRAT_SHA256.txt](data/CNF_LRAT_SHA256.txt). Unpack with `tar -xJf`. The ten unpacked files have 1,585,703,030 bytes.

## Files

| Path | Content |
| --- | --- |
| `TruncPolyF2Lower/` | 21 Lean modules (12 for the reduction and the public statements, 9 in `Support/`) |
| `tools/DumpCNF.lean` | writes the three DIMACS files from the Lean definitions |
| `tools/AxScan.lean` | axiom scan of every declaration of the package |
| `tools/nanoda.json` | nanoda configuration with `permitted_axioms: []` |
| `tools/pdf_ascii.py` | checks that commands in the PDF text are plain ASCII |
| `build.py`, `check.sh` | Lean build with axiom checks; independent kernel checks |
| `verify.py`, `verify_lrat.py` | integer checks; LRAT checks with cake_lpr |
| `data/CNF_LRAT_SHA256.txt` | SHA-256 of the CNF, LRAT and map files and of the certificate archive |
| `MANUSCRIPT.tex`, `MANUSCRIPT.pdf` | the paper |
| `SHA256SUMS.txt` | SHA-256 of every other file in this archive |

## Relation to previous work

Wang's certificates (arXiv:2603.07280v11, Table 6) give R(T_n) ≥ 13, 16, 19, 21, 24, 27 for n = 6, …, 11, the values FG(6), …, FG(11). Pokhriyal (arXiv:2612.34217v1, Section VIII) lists 21 (22 by Scientist42), 24 and 27 for n = 9, 10, 11 and derives R(T₁₂) ≥ 29 by the substitution method. Scientist42 (doi:10.5281/zenodo.24774918, version v2026.12.02) gives R(T₉) ≥ 22. The link between bilinear algorithms and linear codes goes back to Brockett and Dobkin and to Lempel and Winograd; the length bound applies the residual-code argument of Griesmer along the flag. The lower bounds of Kaminski and Bshouty (1989, 1990, 2006) and of Bshouty (1992) concern the full product and products modulo a polynomial, mostly asymptotically; Table 1 does not use them.

As of the literature check of 2026-12-29 (arXiv, Zenodo, and the GitHub repository of Wang's code), R(T₁₀) ≥ 25, R(T₁₁) ≥ 28 and R(T₁₂) ≥ 31 exceed every published lower bound known to us. R(T₉) ≥ 22 was published first by Scientist42 on 2026-12-03; this package gives an independent proof.

## Citation

KΛRMA Research (Kangsu Kim). *Lower bounds 25, 28 and 31 for truncated binary polynomial multiplication of lengths 10, 11 and 12, with Lean 4 proofs*, version 1.0.0, 2026-12-29. https://github.com/karma012382/truncated-poly-rank-f2-lower-lean4. See [CITATION.cff](CITATION.cff). The Zenodo DOI is added on deposit.

## AI-Assistance Disclosure

Large language models (Claude Opus, Gemini, and GPT/Codex) were used in proof search, exact-integer verification, Lean 4 formalization, and drafting. I directed the research, set the verification standards, reviewed all results, and take full responsibility for the content.

## License

MIT, see [LICENSE](LICENSE).
