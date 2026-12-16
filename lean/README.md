# Lean checks for "Sharp density thresholds for consecutive triples in stable sets"

This folder holds three Lean 4 files that check finite and arithmetic steps of the paper.
The proofs in the paper do not depend on these files, and the paper states that no step uses a numerical certificate.
The files are offered as a supplementary check of selected steps, not as a formalization of the paper.

## Contents

| File | Role |
|---|---|
| `Dyson.lean` | Finite sumset facts used in Section 5 (needs Mathlib) |
| `Chain.lean` | Finite-average algebra of the last-majority argument in Section 5 (needs Mathlib) |
| `Sharp.lean` | Exact rational arithmetic for Section 10 (Lean core only, no Mathlib) |
| `Dyson.txt`, `Chain.txt`, `Sharp.txt` | Output of `#print axioms` for each checked theorem |
| `lean-toolchain`, `lakefile.toml`, `lake-manifest.json` | Toolchain and dependency pins for a rebuild |

## What each file proves

### Dyson.lean (Section 5, "Two sumset facts" and "The last majority")

The setting is a finite abelian group `G` of order `2^n`, and all sizes are cardinalities.

- `half_sumset`: if nonempty `A` and `B` satisfy `2|A+B| < |G|`, then `2(|A|+|B|) <= |G|`.
  This is implication (11) of the paper, proved by the Dyson transform as in the text.
- `fiber_three`: let nonempty `A`, `B`, `C` satisfy `x + y` not in `C` for all `x` in `A` and `y` in `B`.
  Then any two of the three sizes sum to at most `|G|`.
  If one set has more than half of `G`, the other two together have at most half.
  This is the finite-group claim stated after display (12), with the three cases handled as in the text.

### Chain.lean (Section 5, "The last majority" and "Cancellation along the chain")

Measures are modelled by finite probability tables, so every integral becomes a finite weighted average.

- `overlap`: the level-by-level induction behind implication (15), for averages pushed through any number of finite levels.
- `cancel`: the pointwise bound `2(q_0+...+q_{N-2}) + q_{N-1} <= N min(2w,1)` along a chain of `N` terms.
- `last_majority`, `mass_bound` (with the helper lemma `layers`): integration of the layer inequality (14) on a finite grid, which gives bound (13).
- `chain_bound`: the integrated chain inequality, with conclusion `(6N-2)η <= N`, as in the proof of Theorem 7.
- `sixth`: if `(6N-2)η <= N` for every `N >= 1`, then `η <= 1/6`, as in the last sentence of Theorem 7.

The geometric facts enter `Chain.lean` only as named hypotheses.
These include inequality (10), the fiber claim after (12), the disjointness relations and the doubling relations between levels.

### Sharp.lean (Section 10, "The square and the nine-tenths calculation")

- `nine_tenths`: with `B = 2 - S_1` it checks `q = 4 - 4 + 3/2 = 3/2`.
  It also checks that `(1/12)∫_0^{4/5}(2-s)^2 ds` equals `196/1125` and exceeds `1/6` by `17/2250`.
  The integral is entered as its antiderivative `(4z - 2z^2 + z^3/3)/8`.
- `four_terms`: it checks `q = 17/6` from the moment matrix and the vector `(4,-7,6,2)`.
  It checks `z = 8(1 - 233/250) = 68/125` and the rational lower bound `16719835857871673/100135803222656250 > 1/6`.
  The bound uses the four-term geometric series and the coefficients `16, -56, 81, -56, 50/3` of `P(s)`.
  It also checks that the same bound minus its value at `z = 1/10000` still exceeds `1/6`, which the paper does not use.
- `table_floor`: three comparisons of decimal values with `1/6`.
  These values do not appear in this paper, so this theorem covers no statement of the paper.

## What the Lean files do not cover

- The analytic arguments are not formalized: the logarithmic limit, the stationary system, Haar measure, compactness and the torus reduction.
- The connected sumset inequality (10) is not formalized, and neither is the passage from measurable sets to finite grids.
- The prime-factor input is not formalized: formula (18), Mertens' theorem, the truncations and the conditional moment formulas.
- In Section 10 the files check rational arithmetic only.
  They do not check the moment matrix entries, the expansion of `P(s)`, the bound `1/(8-s) > 1/8` or the integration step.
- The comparison `196/1125 > 8/(6·8-2)` in Section 10 is not checked by any shipped file.
- Theorems 1 to 4 and their analytic proofs rest on the written arguments in the paper alone.

## Versions

- Lean 4.28.0 (`leanprover/lean4:v4.28.0`).
- Mathlib tag `v4.28.0`, commit `8f9d9cff6bd728b17a24e163c9402775d9e6a365`, as pinned in `lake-manifest.json`.
- The printouts come from an earlier run of these exact files with Lean 4.28.0 and a Mathlib v4.28.0 build.
- Each listed theorem depends only on the standard axioms `propext`, `Classical.choice` and `Quot.sound`.
- The files use no `sorry`, `admit` or `native_decide`; the numerical checks use `decide +kernel`.
- The `lakefile.toml` was written for this package and has not been run as a `lake build`.

## How to build

Install `elan`, then run these commands in this folder.
The `lean-toolchain` file selects Lean 4.28.0, and `lake-manifest.json` pins the Mathlib commit.

```sh
lake exe cache get          # download prebuilt Mathlib for the pinned commit
lake env lean Dyson.lean    # prints the axioms of half_sumset and fiber_three
lake env lean Chain.lean    # prints the axioms of the six Chain theorems
lean Sharp.lean             # Lean core only; Mathlib is not needed
```

Compare each output with the matching `.txt` file.
A successful check prints only the axiom lines, with no errors and no warnings.
`lake build` also compiles all three files, but it takes longer and needs more memory.
