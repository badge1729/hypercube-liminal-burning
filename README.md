# Persistent liminal burning on the hypercube with up to n choices

For every dimension $n\ge 160$ and every capacity $2\le k\le n$, optimal play on the hypercube $Q_n$ takes **exactly $n-1$ rounds**.

[Read the paper (PDF)](paper/main.pdf) · [Browse the proof](PROOF.md) · [Inspect the Lean source](Hypercube.lean) · [Verify locally](VERIFICATION.md)

## What persistence means

Fire spreads one edge at the start of each round. The Saboteur reveals $k$ previously unseen unburned vertices, or all remaining fresh vertices if fewer are available. The Arsonist ignites any revealed vertex that is still unburned. **An unused choice remains eligible in later rounds until it burns.**

For example, in dimension 160 the answer is 159 rounds whether the Saboteur offers two choices or 160. The same proof covers every intermediate capacity.

## Why the bounds meet

* **Survival through round $n-2$.** The Saboteur constructs $n$ distinct choices at every middle rank. No earlier choice is a subset of a later one. This keeps the next offers outside every spreading fire, whichever choices the Arsonist made.
* **Completion by round $n-1$.** Adding one auxiliary coordinate turns the possible final survivors into missing coordinates. Keeping the game alive would require two distinct penultimate replies, but the sources from rounds two through four allow at most one.

## Relation to prior work

Bonato, Marbach, Marcoux and Mishura asked about fixed capacities in [Section 6 of *Between burning and cooling*](https://arxiv.org/pdf/2505.10727#page=26). The [Omega Institute formalization](https://the-omega-institute.github.io/trureturing-mdbook/Problems/fixed-capacity-liminal-burning-large-hypercubes.html) gives $n-1$ for $k\ge2$ and $n\ge4k+5$ under persistent eligibility.

For $n\ge160$ the additional range here is $(n-5)/4 < k \le n$, including $k=n$. The earlier bound also covers some smaller dimensions. This proof leaves the optimal dimension threshold and capacities above $n$ open. We make no claim of priority.

## Quick check

With [elan](https://github.com/leanprover/elan) installed, run the following from this directory.

```sh
lean Hypercube.lean
```

The proof imports only `Init`. The [toolchain file](lean-toolchain) selects Lean 4.34.1. Run `bash verify.sh` for the Lake build, statement check and axiom audit.

## Authorship and provenance

**badge1729** · [MIT license](LICENSE) · [Citation metadata](CITATION.cff) · [LaTeX source](paper/main.tex)

AI agents assisted in developing the proof. The first construction required $n\ge4096$. Packing the coordinate labels more tightly reduced the sufficient threshold to 160.
