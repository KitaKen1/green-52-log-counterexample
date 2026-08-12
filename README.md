# A Lean-checked counterexample to the logarithmic form of Green's Open Problem 52

This repository formalizes a negative answer to the **logarithmic strengthening** in
[Green's Open Problem 52](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf).
It proves that there are no universal constants giving an affine subspace of codimension
`O(log K)` in the stated covering problem over Boolean cubes.

**Try it in Lean4Web:** [Open the standalone proof in Lean4Web](https://live.lean-lang.org/#url=https%3A%2F%2Fraw.githubusercontent.com%2FKitaKen1%2Fgreen-52-log-counterexample%2Frefs%2Fheads%2Fmain%2Flean4web%2FGreen52LogCounterexampleLean4Web.lean)

This does **not** settle the first, qualitative `O_K(1)` question in Problem 52.
Only the second statement registered as `Green52.green_52_log` is refuted here.

The 2025 update in Green's problem list credits Kaave Hosseini and Ryan Alweiss with
independently pointing out that the logarithmic bound is too optimistic and records a
Hamming-ball counterexample. This repository is a Lean formalization of that negative
phenomenon, not a claim of discovering the counterexample.

## Main theorems

The Formal Conjectures version imports
`FormalConjectures/GreensOpenProblems/52.lean` and proves the literal negation of its
right-hand proposition:

```lean
theorem Green52.green_52_log_is_false :
    ¬ ∃ (C D : ℝ), ∀ (n K : ℕ) (A : Set (𝔽₂ n))
      (S : Finset (𝔽₂ n)),
      0 < K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
      ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)),
        (V : Set (𝔽₂ n)) ⊆ A + A ∧
        (n : ℝ) ≤ (Module.finrank (ZMod 2) V.direction : ℝ) +
          C * Real.log (K : ℝ) + D
```

It also supplies the solved repository-style statement:

```lean
theorem Green52.green_52_log_solved :
    answer(False) ↔ ∃ (C D : ℝ), ∀ (n K : ℕ) ...
```

The mathlib-only Lean4Web file proves the same expanded negation locally, without
depending on Formal Conjectures.

## Mathematical idea

For `t ≥ 1`, let the Boolean cube have coordinate dimension

```text
N = |𝔽₂^(t+t)| = 2^(2t).
```

Take `A` to be the Hamming ball of radius

```text
(N - 2^t) / 2.
```

The formal proof uses Walsh characters and their complements to construct an explicit
finite set `S` of centers with

```text
|S| ≤ 2N    and    A + S = 𝔽₂^N.
```

Parseval's identity provides the required Walsh character for every point of the cube.
Thus the covering set has only linear size, so `log |S| = O(log N) = O(t)`.

On the other hand, every vector in `A + A` has Hamming weight at most `N - 2^t`.
A pivot-coordinate lemma proved in Lean says that every nonempty affine subspace `V`
contains a vector whose Hamming weight is at least `dim V`. Consequently,

```text
dim V ≤ N - 2^t,
codim V ≥ 2^t = √N.
```

Since `2^t` eventually dominates every expression of the form
`C log |S| + D`, no universal real constants `C,D` can satisfy the logarithmic
conclusion of `Green52.green_52_log`.

## Files

| Directory | Lean version | Purpose |
|---|---:|---|
| `lean/` | `v4.27.0` | Formal Conjectures version, pinned to commit `8adf5b7d...` |
| `lean4web/` | `v4.34.0-rc1` | Self-contained mathlib-only proof for Lean4Web |

Each directory contains one proof file together with its `lakefile.toml`,
`lean-toolchain`, and generated `lake-manifest.json`.

## Verification

Formal Conjectures version:

```bash
cd lean
lake update
lake exe cache get
lake build
```

Lean4Web/mathlib version:

```bash
cd lean4web
lake update
lake exe cache get
lake build
```

Both final results are kernel checked. There is no `sorry`, `admit`, custom axiom,
`native_decide`, or `unsafe` theorem. The final `#print axioms` commands report only
Lean's standard axioms:

```text
[propext, Classical.choice, Quot.sound]
```

## Sources

- [Ben Green, Open problems (Problem 52 and its 2025 update)](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf)
- [Formal Conjectures: GreensOpenProblems/52.lean](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/52.lean)
- [Repository layout used as a model](https://github.com/KitaKen1/kahn-kalai-conjecture-7-counterexample)

## AI usage disclosure

This formalization was assisted by ChatGPT 5.6 sol and Codex GPT 5.6 sol with xhigh reasoning.
