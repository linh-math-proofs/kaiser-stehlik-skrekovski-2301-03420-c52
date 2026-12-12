# Unique rainbow facets in cyclic-polytope triangulations of the simplex

**Author:** Linh V. H. Le (ORCID: [0009-0009-4743-5806](https://orcid.org/0009-0009-4743-5806))  
**Zenodo Archive (Concept DOI):** [https://doi.org/10.5281/zenodo.24962948](https://doi.org/10.5281/zenodo.24962948)  
**Source Problem:** [arXiv:2301.03420](https://arxiv.org/abs/2301.03420)  
**Read:** [Overview](OVERVIEW.pdf) · [Research Note](RESEARCH_NOTE.pdf) · [Review Guide](REVIEW_GUIDE.md)

Kaiser, Stehlík and Škrekovski asked (Problem 1.2 of Criticality in Sperner's Lemma, Combinatorica 44 (2024)) whether every facet σ of a triangulation K of the d-simplex can be made the unique rainbow facet of some Sperner labelling of K. They answered yes for d ≤ 2 and no in general for every d ≥ 3, and conjectured (Conjecture 5.2) that the answer is yes whenever K is the triangulation associated with a cyclic polytope, obtained by removing a facet τ of C(n, d+1) and projecting the rest of the boundary onto τ. We prove this conjecture for every d ≥ 1 and every n ≥ d + 2. Via Gale's evenness criterion the problem becomes: for any two distinct Gale facets τ ≠ σ of C(n, D), find a D-colouring of {0, …, n−1} under which τ and σ are the only rainbow facets. We solve this by an explicit inductive colouring. Its core is the complementary even-dimensional case τ ⊔ σ = ℤ_{4k}, where colourings with monochromatic τ–σ boundary edges make every rainbow facet rigid by a domino-forcing parity argument; vertices outside τ ∪ σ, shared vertices, and odd dimension are handled by short reductions. The main theorem is also checked in Lean using only the standard axioms.

- **Axioms.** Every verified theorem depends only on Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` holds `sorry` stubs by design as the challenge specification.
- **Versions.** Lean `v4.35.0` (`leanprover/lean4:v4.35.0`) and Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679`.
- **Size.** 9 Lean modules (3,376 lines total), including the 195-line standalone specification [`Challenge.lean`](Challenge.lean).

## What is proved

The formal statement is fixed in [`Challenge.lean`](Challenge.lean) (195 lines, SHA-256 `5c4c239ceaa7f14c…`), which imports only Mathlib and contains the definitions, sanity anchors, and target theorem statement(s). What a human reviewer must check is only `Challenge.lean` and the Mathlib definitions it uses; Lean's kernel checks everything else.

| declaration | role | module |
|---|---|---|
| `KSS2301.answer` | exported answer / definition | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |
| `KSS2301.main_target` | main verified theorem | [`Challenge.lean`](Challenge.lean) / [`Solution.lean`](Solution.lean) |

**Dictionary to the paper:**

| Lean | Paper |
|---|---|
| `KSS2301.momentCurve` | Moment curve γ(t) = (t, t², …, t^D) |
| `KSS2301.IsCyclicFacet` | D-set F spanning a facet of C(n, D): a supporting affine hyperplane vanishes on γ(t_i), i ∈ F, and is positive on all other γ(t_j) |
| `KSS2301.IsGaleFacet` | Gale facet F ∈ 𝓕(n, D): |F| = D and an even number of elements of F lie strictly between any two non-elements |
| `KSS2301.IsRainbow` | Rainbow facet: a (d+1)-set on which the labelling is injective |
| `KSS2301.CyclicSpernerConjecture` | Theorem 1 (Conjecture 5.2 of Kaiser–Stehlík–Škrekovski), with Sperner labellings encoded as col (v k) = k |
| `KSS2301.gale_of_cyclic` | Lemma 2 (easy direction of Gale's evenness criterion) |
| `KSS2301.Gale` | Prefix-parity form (1) of the Gale condition: π_F has constant parity on the complement of F |
| `KSS2301.Valid` | (τ, σ)-colouring: τ and σ rainbow and no other Gale facet rainbow |
| `KSS2301.lemD` | Theorem 6 (tight colouring for complementary facets of C(4k, 2k)), proved in Lean by a different induction |
| `KSS2301.valid_unused` | Lemma 7 (deleting an unused vertex and copying a neighbour's colour) |
| `KSS2301.main_comb` | Theorem 3 (two prescribed Gale facets are the only rainbow ones under a suitable D-colouring) |
| `KSS2301.cyclicSperner` | Proof of Theorem 1 from Theorem 3 by permuting the palette |
| `KSS2301.main_target` | Final target: answer = true and CyclicSpernerConjecture holds |

**Scope:** Proves CyclicSpernerConjecture (with answer := true): for all d ≥ 1, n ≥ d + 2, every strictly increasing t : Fin n → ℝ, all facets τ ≠ σ of C(n, d+1) given by moment-curve supporting hyperplanes (IsCyclicFacet (d+1) t), and every injective enumeration v : Fin (d+1) → Fin n with image τ, there is col : Fin n → Fin (d+1) with col (v k) = k for all k, σ rainbow, and no facet ρ ∉ {τ, σ} of C(n, d+1) rainbow. The Sperner condition is encoded as col (v k) = k, which is equivalent to the Sperner condition on the Schlegel triangulation because every vertex outside τ projects into the interior of the simplex; this geometric equivalence is argued in prose. Checked independently using only the standard axioms (propext, Quot.sound, Classical.choice).

**Mechanization boundary:** Formalized in Lean: the full statement of Conjecture 5.2 in the encoding above (moment-curve facets via supporting hyperplanes, Sperner condition as col (v k) = k), the easy direction of Gale's evenness criterion, and the entire combinatorial theorem that any two distinct Gale facets of C(n, D) are the only rainbow facets of some D-colouring, for all n > D ≥ 1. Prose-only: the identification of Sperner labellings of the Schlegel triangulation with labellings satisfying col (v k) = k, the specific domino-forcing proof of the complementary case and the right-endpoint split presented in the Research Note (the Lean proof uses an equivalent earlier route), and the closing remark on explicit colourings.

See [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) for the verbatim specification, module map, and full trust-base audit.

## Verification status

| check | result |
|---|---|
| Lean kernel & Comparator | PASS — verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` (`0` `sorry` in proof modules; axioms: `propext`, `Quot.sound`, `Classical.choice`). |
| Static anti-cheating scan | PASS (`files=9 violations=0`) — comment-stripped scan for `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, and metaprogramming (`Challenge.lean` target stubs exempt from `sorry` only). |
| Frozen specification digests | `Challenge.lean` `5c4c239ceaa7f14c…`, `Defs.lean` `cfac05d6f9339a65…` (full SHA-256 in [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md)). |
| GitHub Actions preflight | [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar Mechanical Preflight on `main`. |
| Companion computational sanity check | PASS — [`scripts/verify_alt.py`](scripts/verify_alt.py) (finite/numerical checks accompanying the paper proof, not a formal proof; requires `pip install python-sat`). |

## How to verify

**Prerequisites:**
- **Lean / elan:** Install [elan](https://github.com/leanprover/elan) (automatically selects `leanprover/lean4:v4.35.0` from `lean-toolchain`). Allow ~7 GB of disk space for the prebuilt Mathlib `.olean` cache.
- **Comparator (optional full replay):** On Linux, `lake comparator --paranoid` uses `bubblewrap` (`bwrap`, e.g. `sudo apt install bubblewrap`).
- **Python 3.10+:** Install required packages: `pip install python-sat`.

```bash
git clone https://github.com/linh-math-proofs/kaiser-stehlik-skrekovski-2301-03420-c52
cd kaiser-stehlik-skrekovski-2301-03420-c52
lake exe cache get   # fetch prebuilt Mathlib .olean files
lake build
lake env lean --stdin <<< $'import Solution\n#print axioms KSS2301.main_target'
lake comparator --paranoid   # independent kernel & spec-equivalence check (Linux + bwrap)
python3 -m pip install python-sat
python3 scripts/verify_alt.py
```

## Repository layout

| path | what |
|---|---|
| [`OVERVIEW.pdf`](OVERVIEW.pdf) | Short standalone Overview of the result, obstruction, and proof mechanism |
| [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) / [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) | Complete self-contained Research Note (PDF and LaTeX source) |
| [`Challenge.lean`](Challenge.lean) | **Trusted specification** (standalone problem definitions, sanity anchors, and target theorem) |
| [`Defs.lean`](Defs.lean) | Shared definitions imported by proof modules (matching the definitions in `Challenge.lean`) |
| [`Solution.lean`](Solution.lean) | Top-level Lean 4 proof assembly |
| [`KSSCnt.lean`](KSSCnt.lean), [`KSSGeom.lean`](KSSGeom.lean), [`KSSLemD.lean`](KSSLemD.lean), [`KSSMain.lean`](KSSMain.lean), [`KSSRot.lean`](KSSRot.lean), [`KSSSurg.lean`](KSSSurg.lean) | Supporting Lean 4 proof modules |
| [`comparator.json`](comparator.json) | Comparator target declarations and permitted axiom list |
| [`formalization.yaml`](formalization.yaml) | Machine-readable formalization metadata (Palomar / Mathlib initiative schema v0.4) |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Pinned Lean toolchain and Mathlib dependency versions |
| [`REVIEW_GUIDE.md`](REVIEW_GUIDE.md) | Human review guide: verbatim specification, module map, anti-cheating scan, and trust base |
| [`scripts/verify_alt.py`](scripts/verify_alt.py) | Independent standalone verification script(s) |
| [`CITATION.cff`](CITATION.cff), [`LICENSE`](LICENSE) | Citation metadata and Apache-2.0 license |

## Trust base

You trust:
- the Lean `v4.35.0` kernel;
- Mathlib (`56a005855ea1`) and its pinned dependencies in `lake-manifest.json`;
- [`Challenge.lean`](Challenge.lean) (or the top-level theorem statements) and the Mathlib definitions it uses.

All proof modules are compiled from source and checked by Lean's kernel.

## Notes

- **AI assistance.** The proof search, computational verification, Lean formalization, and exposition were developed with extensive assistance from AI language models. AI systems are not authors; the author takes full responsibility for the released work.

## License

This repository is licensed under the Apache License, Version 2.0 (SPDX: `Apache-2.0`); see [`LICENSE`](LICENSE).

## Citation

Citation metadata is also provided in [`CITATION.cff`](CITATION.cff):

```bibtex
@misc{le_2026_kaiser_stehlik_skrekovski_2301_03420_c52,
  author       = {Linh V. H. Le},
  title        = {Unique rainbow facets in cyclic-polytope triangulations of the simplex},
  year         = {2026},
  doi          = {10.5281/zenodo.24962948},
  url          = {https://doi.org/10.5281/zenodo.24962948}
}
```
