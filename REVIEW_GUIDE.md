# Review guide: Unique rainbow facets in cyclic-polytope triangulations of the simplex

This guide is for human readers auditing the formalization on GitHub without installing Lean. The accompanying mathematical exposition is in [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf).

- **Permanent archive (Zenodo Concept DOI):** [https://doi.org/10.5281/zenodo.24962948](https://doi.org/10.5281/zenodo.24962948)
- **Source problem:** [arXiv:2301.03420](https://arxiv.org/abs/2301.03420)
- **Pinned toolchain:** `leanprover/lean4:v4.35.0`, Mathlib `56a005855ea1`

## 1. The trusted specification

A single standalone specification file, [`Challenge.lean`](Challenge.lean), fixes what is proved. It imports only Mathlib submodules and contains the definitions, sanity anchors, and target theorem statement(s). **This is the only Lean file whose mathematical meaning a human reviewer needs to check; Lean's kernel and Comparator check everything else.**

| file | lines | SHA-256 |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 195 | `5c4c239ceaa7f14c4651d6fd57eb82d2ade38166bc09de88efe32f7f76077af4` |
| [`Defs.lean`](Defs.lean) | 92 | `cfac05d6f9339a65aa4d8a5ee265568a60eadc4971fc462dd821509f779bf6c2` |
| [`comparator.json`](comparator.json) | 15 | `574ada9bf29a105811baee69cb452a777016dd7a33fb02465e205c5a65ee4319` |

**Comparator verification contract (`comparator.json`):**

- **Target theorem(s):** `KSS2301.main_target`
- **Exported answer/definition(s):** `KSS2301.answer`
- **Permitted axioms:** `propext, Quot.sound, Classical.choice`

### Verbatim `Challenge.lean`

```lean
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Powerset

@[expose] public section

namespace KSS2301

/-- The `D`-dimensional moment curve `γ_D : ℝ → ℝ^D`, `t ↦ (t, t², …, t^D)` (`arXiv:2301.03420v3`,
Section 5, pp. 9, 11, citing Gale [7], Grünbaum [10], and Ziegler [26]). -/
def momentCurve (D : ℕ) (t : ℝ) : Fin D → ℝ :=
  fun k ↦ t ^ (k.val + 1)

/-- A `D`-element vertex subset `F ⊆ Fin n` is a facet of the `D`-dimensional cyclic polytope
`conv {γ_D(t₀), …, γ_D(t_{n-1})} ⊂ ℝ^D` (`t₀ < t₁ < … < t_{n-1}`, `1 ≤ D < n`) if there exists a
supporting affine hyperplane `a₀ + ∑_{k=0}^{D-1} a_k x_k = 0` vanishing on `γ_D(t_i)` for all
`i ∈ F` and strictly positive on `γ_D(t_j)` for all `j ∉ F` (`arXiv:2301.03420v3`, Section 2,
p. 5 & Section 5, p. 11). By `sanity_gale_evenness`, for every `StrictMono t` with `1 ≤ D < n`,
this coincides identically with Gale's evenness criterion (`IsGaleFacet D F`). -/
def IsCyclicFacet {n : ℕ} (D : ℕ) (t : Fin n → ℝ) (F : Finset (Fin n)) : Prop :=
  F.card = D ∧
  ∃ (a₀ : ℝ) (a : Fin D → ℝ),
    (∀ i ∈ F, a₀ + ∑ k : Fin D, a k * momentCurve D (t i) k = 0) ∧
    (∀ j ∉ F, 0 < a₀ + ∑ k : Fin D, a k * momentCurve D (t j) k)

/-- Gale's evenness criterion (Gale 1963 [7], cited in `arXiv:2301.03420v3`, Section 5, p. 9):
a `D`-element subset `F ⊆ Fin n` forms a facet of the `D`-dimensional cyclic polytope `C(n, D)` on
ordered vertices `0 < 1 < … < n - 1` iff for every pair of non-facet vertices `x < y` (`x, y ∉ F`),
the number of vertices of `F` strictly between `x` and `y` is even. -/
def IsGaleFacet {n : ℕ} (D : ℕ) (F : Finset (Fin n)) : Prop :=
  F.card = D ∧
  ∀ x y : Fin n, x ∉ F → y ∉ F → x < y →
    Even ((F.filter (fun z ↦ x < z ∧ z < y)).card)

instance instDecidableIsGaleFacet {n : ℕ} (D : ℕ) (F : Finset (Fin n)) :
    Decidable (IsGaleFacet D F) := by
  unfold IsGaleFacet
  infer_instance

/-- A `(d + 1)`-vertex simplex `F` is rainbow under `col : Fin n → Fin (d + 1)` if its `d + 1`
vertices receive pairwise distinct labels (`arXiv:2301.03420v3`, Section 1, p. 2). -/
def IsRainbow {n d : ℕ} (col : Fin n → Fin (d + 1)) (F : Finset (Fin n)) : Prop :=
  F.card = d + 1 ∧ Set.InjOn col (F : Set (Fin n))

/-- The 20 facets of Grünbaum's 2-neighbourly 4-polytope `H₈` on `8` vertices
`{A, B, C, D, E, F, G, Z} ≅ Fin 8` (`A=0, B=1, C=2, D=3, E=4, F=5, G=6, Z=7`), used in Lemma 5.1 &
Theorem 1.4 (`arXiv:2301.03420v3`, Section 5, p. 9) to refute Problem 1.2 for general
triangulations of `Δ^d` in dimensions `d ≥ 3`. -/
def h8Facets : Finset (Finset (Fin 8)) :=
  { {0, 1, 2, 3}, {0, 1, 2, 6}, {0, 1, 3, 4}, {0, 1, 4, 5}, {0, 1, 5, 7},
    {0, 1, 6, 7}, {0, 2, 3, 7}, {0, 2, 6, 7}, {0, 3, 4, 7}, {0, 4, 5, 7},
    {1, 2, 3, 4}, {1, 2, 4, 5}, {1, 2, 5, 6}, {1, 5, 6, 7}, {2, 3, 4, 5},
    {2, 3, 5, 6}, {2, 3, 6, 7}, {3, 4, 5, 6}, {3, 4, 6, 7}, {4, 5, 6, 7} }

/-- Conjecture 5.2 of Kaiser, Stehlík, and Škrekovski (*Combinatorica* 44(5):1041–1051, 2024;
`arXiv:2301.03420v3`, Section 5, PDF p. 11): Problem 1.2 has an affirmative answer whenever `K` is
a triangulation of `Δ^d` associated with a cyclic polytope `P` (obtained from `∂P` by removing a
facet `τ` and projecting `∂P \ {τ}` into `conv(V(τ)) ≅ Δ^d`).

Ambient dimension indexing note: by Section 2 (p. 5) and Proof of Theorem 1.4 (p. 10, where
removing facet `σ₀` from the `4`-polytope `H₈` yields a triangulation of `Δ³`), `conv(V(τ))` is a
`d`-simplex `Δ^d` (`|V(τ)| = d + 1`) when `P` is a `(d + 1)`-dimensional cyclic polytope
`C(n, d + 1)` (`1 ≤ d`, `d + 2 ≤ n`; equivalently, a `D`-dimensional cyclic polytope `C(n, D)` with
`2 ≤ D < n` triangulates `Δ^{D - 1}`). Every vertex `u ∉ τ` of `C(n, d + 1)` projects strictly into
the interior of `conv(V(τ))`, so for any vertex enumeration `v : Fin (d + 1) → Fin n` of `τ`, a
Sperner labelling of `K` is a map `col : Fin n → Fin (d + 1)` satisfying `∀ k, col (v k) = k`. -/
def CyclicSpernerConjecture : Prop :=
  ∀ (d n : ℕ), 1 ≤ d → d + 2 ≤ n →
    ∀ (t : Fin n → ℝ), StrictMono t →
      ∀ (τ σ : Finset (Fin n)),
        IsCyclicFacet (d + 1) t τ →
        IsCyclicFacet (d + 1) t σ →
        σ ≠ τ →
        ∀ (v : Fin (d + 1) → Fin n),
          Function.Injective v →
          Finset.univ.image v = τ →
          ∃ col : Fin n → Fin (d + 1),
            (∀ k : Fin (d + 1), col (v k) = k) ∧
            IsRainbow col σ ∧
            ∀ ρ : Finset (Fin n),
              IsCyclicFacet (d + 1) t ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow col ρ

/-- Sanity anchor 1 (Gale's Evenness Criterion [7], `arXiv:2301.03420v3`, Section 5, p. 9):
for every ambient dimension `1 ≤ D < n` and every strictly increasing sequence `t : Fin n → ℝ`,
a subset `F ⊆ Fin n` is a geometric supporting-hyperplane facet of the moment-curve cyclic polytope
`conv {γ_D(t_i)}` iff `F` satisfies Gale's combinatorial evenness criterion (`IsGaleFacet D F`). -/
theorem sanity_gale_evenness (D n : ℕ) (hD : 1 ≤ D) (hn : D < n)
    (t : Fin n → ℝ) (ht : StrictMono t) (F : Finset (Fin n)) :
    IsCyclicFacet D t F ↔ IsGaleFacet D F := by
  sorry

/-- Sanity anchor 2 (Source Lemma 5.1, `arXiv:2301.03420v3`, Section 5, pp. 9–10 — Grünbaum's `H₈`
counterexample): `H₈` has `20` facets of size `4`, and in every `4`-labelling `col : Fin 8 → Fin 4`
where `σ₀ = ABGZ = {0, 1, 6, 7}` and `σ₁ = CDEF = {2, 3, 4, 5}` are rainbow, at least one other
facet `ρ ∈ h8Facets` (`ρ ≠ σ₀`, `ρ ≠ σ₁`) is also rainbow. -/
theorem sanity_h8_lemma51_counterexample :
    h8Facets.card = 20 ∧
    (∀ F ∈ h8Facets, F.card = 4) ∧
    ∀ col : Fin 8 → Fin 4,
      IsRainbow (d := 3) col ({0, 1, 6, 7} : Finset (Fin 8)) →
      IsRainbow (d := 3) col ({2, 3, 4, 5} : Finset (Fin 8)) →
      ∃ ρ ∈ h8Facets,
        ρ ≠ ({0, 1, 6, 7} : Finset (Fin 8)) ∧
        ρ ≠ ({2, 3, 4, 5} : Finset (Fin 8)) ∧
        IsRainbow (d := 3) col ρ := by
  sorry

/-- Sanity anchor 3 (`C(8, 4)` vs. `H₈` at `d = 3, n = 8`, Gate-0 probe): like `H₈`, the
`4`-dimensional cyclic polytope `C(8, 4)` on `t i = (i : ℝ)` has `20` facets, including the
disjoint facets `τ = {0, 1, 2, 3}` and `σ = {4, 5, 6, 7}`, and admits an explicit Sperner labelling
(`col = ![0, 1, 2, 3, 3, 1, 2, 0]`) for which `σ` is the unique rainbow facet outside `τ`. -/
theorem sanity_c8_4_disjoint_unique_witness :
    let t : Fin 8 → ℝ := fun i ↦ (i.val : ℝ)
    let τ : Finset (Fin 8) := {0, 1, 2, 3}
    let σ : Finset (Fin 8) := {4, 5, 6, 7}
    (Finset.univ.filter (fun F : Finset (Fin 8) ↦ IsGaleFacet 4 F)).card = 20 ∧
    IsCyclicFacet 4 t τ ∧
    IsCyclicFacet 4 t σ ∧
    ∃ col : Fin 8 → Fin 4,
      (∀ k : Fin 4, col ⟨k.val, Nat.lt_trans k.isLt (by decide)⟩ = k) ∧
      IsRainbow (d := 3) col σ ∧
      ∀ ρ : Finset (Fin 8),
        IsCyclicFacet 4 t ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow (d := 3) col ρ := by
  sorry

/-- Sanity anchor 4 (Permutation- and parameter-free combinatorial reformulation):
`CyclicSpernerConjecture` is equivalent to the statement that for all `1 ≤ d`, `d + 2 ≤ n`, and
every pair of distinct Gale facets `τ ≠ σ` of `C(n, d + 1)`, there exists a `(d + 1)`-colouring
`col : Fin n → Fin (d + 1)` under which `τ` and `σ` are the only rainbow Gale facets. -/
theorem sanity_unique_pair_equiv :
    CyclicSpernerConjecture ↔
      ∀ (d n : ℕ), 1 ≤ d → d + 2 ≤ n →
        ∀ (τ σ : Finset (Fin n)),
          IsGaleFacet (d + 1) τ →
          IsGaleFacet (d + 1) σ →
          σ ≠ τ →
          ∃ col : Fin n → Fin (d + 1),
            IsRainbow col τ ∧
            IsRainbow col σ ∧
            ∀ ρ : Finset (Fin n),
              IsGaleFacet (d + 1) ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow col ρ := by
  sorry

/-- Sanity anchor 5 (Source Section 1, p. 2 & Theorem 1.3 — unconditional affirmative proofs in
dimensions `d = 1` and `d = 2`, and equivalence of `d ≥ 1` with `d ≥ 3`): the unique-rainbow-facet
property holds unconditionally for all `C(n, 2)` (`d = 1`, `n ≥ 3`) and all `C(n, 3)` (`d = 2`,
`n ≥ 4`), so `CyclicSpernerConjecture` (`∀ d ≥ 1`) is equivalent to restricting to `∀ d ≥ 3`. -/
theorem sanity_low_dims_and_d3_equiv :
    (∀ n : ℕ, 3 ≤ n →
      ∀ τ σ : Finset (Fin n),
        IsGaleFacet 2 τ → IsGaleFacet 2 σ → σ ≠ τ →
        ∃ col : Fin n → Fin 2,
          IsRainbow (d := 1) col τ ∧ IsRainbow (d := 1) col σ ∧
          ∀ ρ : Finset (Fin n), IsGaleFacet 2 ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow (d := 1) col ρ) ∧
    (∀ n : ℕ, 4 ≤ n →
      ∀ τ σ : Finset (Fin n),
        IsGaleFacet 3 τ → IsGaleFacet 3 σ → σ ≠ τ →
        ∃ col : Fin n → Fin 3,
          IsRainbow (d := 2) col τ ∧ IsRainbow (d := 2) col σ ∧
          ∀ ρ : Finset (Fin n), IsGaleFacet 3 ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow (d := 2) col ρ) ∧
    (CyclicSpernerConjecture ↔
      ∀ (d n : ℕ), 3 ≤ d → d + 2 ≤ n →
        ∀ (τ σ : Finset (Fin n)),
          IsGaleFacet (d + 1) τ →
          IsGaleFacet (d + 1) σ →
          σ ≠ τ →
          ∃ col : Fin n → Fin (d + 1),
            IsRainbow col τ ∧
            IsRainbow col σ ∧
            ∀ ρ : Finset (Fin n),
              IsGaleFacet (d + 1) ρ → ρ ≠ τ → ρ ≠ σ → ¬ IsRainbow col ρ) := by
  sorry

/-- Open truth polarity of `CyclicSpernerConjecture` (Conjecture 5.2): `true` if every triangulation
of `Δ^d` associated with a `(d + 1)`-dimensional cyclic polytope satisfies Problem 1.2; `false` if
some cyclic-polytope triangulation and facet admit no unique-rainbow-facet Sperner labelling. -/
def answer : Bool := sorry

/-- Main target: settle Conjecture 5.2 of Kaiser, Stehlík, and Škrekovski (*Combinatorica*
44(5):1041–1051, 2024; `arXiv:2301.03420v3`, Section 5, PDF p. 11) either affirmatively
(`answer = true`) or negatively (`answer = false`). -/
theorem main_target :
    if answer then CyclicSpernerConjecture else ¬ CyclicSpernerConjecture := by
  sorry

end KSS2301

end
```

## 2. Dictionary to the paper and mechanization boundary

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

- **Formalized scope:** Proves CyclicSpernerConjecture (with answer := true): for all d ≥ 1, n ≥ d + 2, every strictly increasing t : Fin n → ℝ, all facets τ ≠ σ of C(n, d+1) given by moment-curve supporting hyperplanes (IsCyclicFacet (d+1) t), and every injective enumeration v : Fin (d+1) → Fin n with image τ, there is col : Fin n → Fin (d+1) with col (v k) = k for all k, σ rainbow, and no facet ρ ∉ {τ, σ} of C(n, d+1) rainbow. The Sperner condition is encoded as col (v k) = k, which is equivalent to the Sperner condition on the Schlegel triangulation because every vertex outside τ projects into the interior of the simplex; this geometric equivalence is argued in prose. Checked independently using only the standard axioms (propext, Quot.sound, Classical.choice).
- **Mechanization boundary:** Formalized in Lean: the full statement of Conjecture 5.2 in the encoding above (moment-curve facets via supporting hyperplanes, Sperner condition as col (v k) = k), the easy direction of Gale's evenness criterion, and the entire combinatorial theorem that any two distinct Gale facets of C(n, D) are the only rainbow facets of some D-colouring, for all n > D ≥ 1. Prose-only: the identification of Sperner labellings of the Schlegel triangulation with labellings satisfying col (v k) = k, the specific domino-forcing proof of the complementary case and the right-endpoint split presented in the Research Note (the Lean proof uses an equivalent earlier route), and the closing remark on explicit colourings.
- **Statement divergences from source paper:** Two transparent differences between the Lean files and the Research Note. (1) The Schlegel projection is not formalized: Lean states the conclusion directly as the existence of a labelling col with col (v k) = k, σ rainbow and every other facet not rainbow, which the Research Note identifies with Sperner labellings of the associated triangulation in the proof of Theorem 1. (2) The Lean proof of the combinatorial core follows an earlier route: the complementary even-dimensional case (Lemma D, KSSLemD.lean) is proved by induction removing a local τ τ σ σ pattern with three recolouring rules, and shared vertices are handled by contracting monochromatic transition edges with an odd-dimensional base case, whereas the Research Note uses domino forcing with zero recolouring (Theorem 6) and a right-endpoint split of shared vertices (Proposition 8). Both prove the same combinatorial statement (Theorem 3 of the note, main_comb in Lean).

## 3. Proof architecture and module map

Defs.lean states the moment curve, cyclic facets via supporting hyperplanes, Gale facets, rainbow sets and CyclicSpernerConjecture. KSSGeom.lean proves gale_of_cyclic (supporting polynomials factor over their roots, so signs force the evenness condition), and KSSCnt.lean recasts the Gale condition through prefix-count parities with insertion and deletion lemmas. KSSRot.lean proves rotation invariance in even dimension, KSSLemD.lean proves Lemma D (tight colourings for complementary facets of C(2D, D), D even), KSSSurg.lean proves the unused-vertex, peeling and contraction surgeries, and KSSMain.lean combines them by strong induction into main_comb. Solution.lean transports main_comb to the geometric statement by permuting the palette along the enumeration of τ and proves main_target.

Total Lean source: **9 modules** (**3,376 lines**).

| module | lines | key declarations / role |
|---|---:|---|
| [`Challenge.lean`](Challenge.lean) | 195 | `momentCurve` (L18), `IsCyclicFacet` (L27), `IsGaleFacet` (L37), `IsRainbow` (L49), `h8Facets` (L56), `CyclicSpernerConjecture` (L74), +7 more |
| [`Defs.lean`](Defs.lean) | 92 | `momentCurve` (L18), `IsCyclicFacet` (L27), `IsGaleFacet` (L37), `IsRainbow` (L49), `h8Facets` (L56), `CyclicSpernerConjecture` (L74) |
| [`KSSCnt.lean`](KSSCnt.lean) | 469 | Prefix counts and a `ℕ`-indexed form of Gale's evenness criterion — `ifp` (L12), `ifn` (L15), `cnt` (L19), `cnt_succ` (L25), `cnt_succ_mem` (L28), `cnt_succ_not` (L31), +37 more |
| [`KSSGeom.lean`](KSSGeom.lean) | 156 | `even_of_prod_pos` (L19), `gale_of_cyclic` (L49) |
| [`KSSLemD.lean`](KSSLemD.lean) | 1137 | Lemma D: complementary pairs of Gale facets in even dimension — `cnt_add2` (L13), `cnt_add3` (L16), `cnt_add4` (L20), `cnt_pred` (L24), `cnt_full` (L29), `sc_pred` (L34), +23 more |
| [`KSSMain.lean`](KSSMain.lean) | 567 | Uncontraction of shared vertices and the main combinatorial theorem — `LinMono` (L16), `SGoal` (L21), `SGoal.symm` (L23), `insert_inj'` (L27), `gale_insert_n` (L42), `gale_insert_n1` (L81), +10 more |
| [`KSSRot.lean`](KSSRot.lean) | 250 | Cyclic rotation in even dimension — `sc` (L13), `pc` (L16), `sc_lt` (L18), `pc_lt` (L20), `sc_of_lt` (L22), `sc_last` (L24), +19 more |
| [`KSSSurg.lean`](KSSSurg.lean) | 434 | Surgery lemmas: deleting an unused vertex, peeling shared vertices, contracting an edge — `lt_of_up` (L12), `up_lt` (L15), `exists_lift` (L18), `rb_del` (L30), `rb_ins` (L38), `del_inj_mem` (L47), +7 more |
| [`Solution.lean`](Solution.lean) | 76 | `cyclicSperner` (L14), `answer` (L66), `main_target` (L68) |

## 4. Verification checks and anti-cheating scan

- **Static forbidden-token scan:** `files=9 violations=0` (strips Lean comments and string literals, then rejects `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe`, `opaque`, `partial def`, `csimp`, `skipKernelTC`, `Lean.Elab`, `Lean.Meta`, `IO.`, and `unsafeCast`; `Challenge.lean` target stubs exempt from `sorry` only).
- **Kernel & Comparator replay:** Verified with `lake build`, `leanchecker`, and `lake comparator --paranoid` against `comparator.json`.
- **CI mechanical preflight:** [`.github/workflows/palomar-preflight.yml`](.github/workflows/palomar-preflight.yml) runs Palomar's independent verification workflow on pushes to `main`.
- **Companion numerical/finite sanity check:** [`scripts/verify_alt.py`](scripts/verify_alt.py) (requires `pip install python-sat`) (accompanies the paper proof for finite/numerical cross-checks; not a formal proof).
- **Pinned Lake packages (`lake-manifest.json`):** `mathlib` (`56a005855e`), `plausible` (`dfa4f38190`), `LeanSearchClient` (`d6b4c7be5b`), `importGraph` (`a41f0e9a4d`), `proofwidgets` (`df72b022e5`), `aesop` (`4a174c490d`), `Qq` (`dce0ad79c4`), `batteries` (`66e469188f`), `Cli` (`c24fe6078c`)

## 5. Trust base and axioms

**Trusted:**
- The Lean `v4.35.0` kernel.
- Mathlib `56a005855ea17e0b0958f73ec801ae140b0a1679` and its dependencies pinned in `lake-manifest.json`.
- [`Challenge.lean`](Challenge.lean) and the Mathlib definitions it references.

**Not trusted:** All proof modules (`Solution.lean` and helper modules) are compiled from source and checked by Lean's kernel.

Every verified theorem depends only on Lean's three standard axioms: `propext` (propositional extensionality), `Classical.choice` (axiom of choice), and `Quot.sound` (soundness of quotient types). There is no `sorry`, no `native_decide`, and no custom axiom in any proof module (`Defs.lean`, `Solution.lean`, and helper modules); `Challenge.lean` uses `sorry` stubs by design as the problem specification.

To inspect the axioms locally after `lake build`:

```bash
lake env lean --stdin <<< $'import Solution\n#print axioms KSS2301.main_target'
```
