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
