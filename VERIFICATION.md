# Verifying the theorem

Install [elan](https://github.com/leanprover/elan) and run the commands in the repository root. The first run may download Lean 4.34.1. There are no external Lean packages.

## Direct check

```sh
lean --version
lean Hypercube.lean
```

The final line should read

```text
'LiminalBurning.linear_capacity' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Build and audit

On Linux, macOS or Git Bash, run `bash verify.sh`. The [GitHub workflow](.github/workflows/lean.yml) uses the same script. It fails if the build fails, the example in [Audit.lean](Audit.lean) fails to typecheck, or the axiom report differs from the line above.

In PowerShell, run the two commands individually and compare the final line with the expected output.

```powershell
lake build
lake env lean Audit.lean
```

## What Lean checks

The final declaration in [Hypercube.lean](Hypercube.lean) has the following type inside the namespace `LiminalBurning`.

```lean
theorem linear_capacity (n k : Nat) (hn : 160 ≤ n) (hk : 2 ≤ k) (hkn : k ≤ n) :
    Lives n k (n-2) ∧ ¬ Lives n k (n-1)
```

| Declarations | Role |
| --- | --- |
| `Valid`, `SameV`, `Far` | Represent subsets by distinct coordinates and test whether a target lies outside a spreading fire. |
| `ShowK`, `Hold` | Require a full fresh offer when possible and quantify over every legal reply, including earlier offers. |
| `relativeTo`, `Known`, `Lives` | Translate the first ignition to the origin and track survival through a given round. |
| `liftV`, `holes`, `upper` | Bound the number of possible penultimate replies. |
| `Broad`, `band`, `row`, `from_pair` | Construct the middle ranks and transport them to the actual second source. |
| `delayThrough`, `noDelay` | Establish the two conjuncts of the final theorem. |

The formal conclusion is a pair of strategy statements. The [mathematical proof](PROOF.md) explains why the normalized game models persistent play and why the two horizons determine its duration. Lean checks the theorem against these definitions. Interpreting the published game rules and assessing novelty require separate review.

## Rebuilding the paper

From `paper/`, run `tectonic main.tex` with [Tectonic](https://tectonic-typesetting.github.io/). This optional step may download TeX resources. The Lean checks do not depend on the paper build.
