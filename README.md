# A 19-block lower bound for pair coverings

**General theorem.** Let $C(v,k,2)$ be the minimum number of blocks of size $k$ that cover all pairs of $v$ points. For integers $2\le k<v$,

$$
\boxed{15v\ge 56k\quad\Longrightarrow\quad C(v,k,2)\ge19.}
$$

The proof reduces a hypothetical covering to at most 18 weighted points. Counting forces eight points of degree four and ten of degree five. Their required intersections give a contradiction.

## An infinite family attaining the bound

For every positive integer $s$,

$$
\boxed{C(71s,19s,2)=19.}
$$

Copying each point of a known covering $s$ times gives 19 blocks. The general theorem excludes fewer blocks at every scale because $15(71s)-56(19s)=s>0$.

**Example at $s=1$.** For $C(71,19,2)=19$, Philip Morgan Brown [previously reported that his computational model excluded 18 blocks](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/SUMMARY.md#L49). The La Jolla archive credits Jan de Heer and Steve Muir with the 19-block construction in 2011.

[Read the proof](PROOF.md) · [Review the literature](LITERATURE.md) · [Inspect the example blocks](blocks.txt)

## Formal statements

[Audit.lean](Audit.lean) restates the problem using indexed blocks of exactly $k$ distinct points and every pair of distinct points. Its `IsLeast` statements check attainability as well as minimality.

| Result | Proof | Restatement |
|---|---|---|
| General lower bound | [`General.barrier19`](C71.lean#L353) | [`Review.bound`](Audit.lean#L16) |
| All positive scales | [`General.family_C71_19`](C71.lean#L601) | [`Review.family`](Audit.lean#L9) |

## Verification

For a quick check with Python 3 and its standard library, run `python3 verify.py`. This enumerates all 2,485 pairs, compares the one-based block list to Lean's zero-based rows and incidence masks, checks the numerical comparisons, and reads the [archived axiom output](axioms.txt). The general lower bound is proved in Lean.

To rebuild from the repository root with Elan, Git, Bash, GNU sha256sum and Python 3 installed, run

```sh
lake exe cache get
bash review.sh
```

Lean and mathlib are pinned to v4.19.0. The first command fetches the mathlib cache. The script checks file hashes, builds `C71`, runs `Audit.lean` and checks the fresh output. All 48 reported declarations must use only the standard axioms `propext`, `Classical.choice` and `Quot.sound` or a subset.

For this release, both Lean files were compiled directly with Lean 4.19.0 against the available mathlib build. The archived reports come from that run. The checks were local and have not undergone independent peer review.

## Credits

Adam Brink [previously used a support reduction preserving block loads](https://doi.org/10.5281/zenodo.24484544) for 14 blocks. No priority claim is made.

James S. directed the project. ChatGPT, Codex and Neon assisted with mathematical development, computation and formalization. The block list comes from the project's verification archive. Sources, attribution and search limitations are documented in the [literature review](LITERATURE.md).
