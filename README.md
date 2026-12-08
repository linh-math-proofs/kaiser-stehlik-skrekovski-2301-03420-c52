# Criticality in Sperner's lemma for cyclic polytopes

**Author:** Linh V. H. Le · [1-Page Proof Overview (PDF)](proof-overview.pdf) · [Full Note (PDF)](NOTE.pdf) ([`NOTE.tex`](NOTE.tex))

Kaiser, Stehl'ik and Škrekovski conjectured (Criticality in Sperner's Lemma, Combinatorica 44 (2024), Conjecture 5.2) that if $K$ is a triangulation of the simplex $\Delta^d$ associated with a cyclic polytope, then for every facet $\sigma\in K$ there is a Sperner labelling of $K$ where $\sigma$ is the unique rainbow facet. We prove this for every $d\ge1$. In addition to the self-contained proof below, the main theorem is machine-checked in Lean 4 using only standard axioms.

## Verification

Requires [`elan`](https://github.com/leanprover/elan) (`leanprover/lean4:v4.35.0`):

```bash
lake exe cache get
lake build
```

`Challenge.lean` states the problem; `Solution.lean` proves it with zero `sorry` using only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Contact & License

Contact: `vhlinhle@gmail.com` · Licensed under [Apache-2.0](LICENSE).
