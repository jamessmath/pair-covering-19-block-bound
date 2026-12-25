# Prior work on the 19-block bound and its infinite family

**Review date — 25 December 2026.** The sources reviewed did not yield an earlier proof of the general bound $15v\ge56k\Rightarrow C(v,k,2)\ge19$ for $2\le k<v$ or the equality $C(71s,19s,2)=19$ for every positive integer $s$. This search establishes no priority. The example at $s=1$ has a prior construction and a computational exclusion reported by Philip Morgan Brown.

## Equivalent forms and the closest general comparison

A 19-block upper bound leaves the question of an 18-block covering. Regard the 18 block labels as vertices. Each point gives an edge consisting of the labels of its blocks. Edges intersect because every two points meet. Assigning each edge weight $1/k$ gives unit load at each label and fractional matching mass $v/k$. Repeated edges can be merged. This connects the question to intersecting hypergraphs, Mills numbers and all-to-all comparison.

Joanne Hall, Daniel Horsley and Douglas Stinson, [Bounds on data limits for all-to-all comparison from combinatorial designs](https://doi.org/10.1007/s10623-024-01418-6), [arXiv version](https://arxiv.org/pdf/2309.00213), Lemma 3.4, identify the optimal load $L(m)$ with the **minimum** ratio $k/v$ attainable by a pair covering using at most $m$ blocks. In Theorem 1.3 of the arXiv version their bound $L(m)\ge F(m)$ uses parameter 4 for both relevant values of $m$. Substitution gives

$$
F(18)=\frac{155+\sqrt{769}}{684}\approx0.26715036
<\frac{19}{71}\approx0.26760563
<\frac{15}{56}\approx0.26785714
<F(17)=\frac{147+\sqrt{937}}{646}\approx0.27493879.
$$

Thus that formula rules out 17 blocks at every scale. Even the strict inequality $L(18)>F(18)$ leaves the target undecided. The [arithmetic check](verify.py) compares the radicals by exact squaring.

**Consequence of the present theorem.** Every ratio feasible with at most 18 blocks is strictly greater than $15/56$. The trivial cases $k=v$ and $v=1$ have ratio one, and $k=1<v$ cannot cover pairs. Since the minimum is attained, Lemma 3.4 gives $L(18)>15/56$. This inference uses the cited paper and is outside the Lean development. The exact value of $L(18)$ remains undetermined by this argument.

Brown's [fractional matching preprint](https://doi.org/10.5281/zenodo.24997513), Theorem 1, bounds the mass by $q+2/(2q+1)$ on at most $q^2+q+2$ vertices. For $q=3$ it stops at 14 vertices. For $q=4$ it includes 18 but gives $38/9>71/19$. Thus it does not exclude the target mass. [Zixuan He](https://doi.org/10.5281/zenodo.25148057) discusses this invariant via voting thresholds and gives constructions improving upper bounds for the load. To exclude a covering one needs a lower bound on the load.

## Pair-covering bounds checked

| Source | Application to this question |
|---|---|
| [Gordon and Stinson, *Coverings*, Theorem 1.31](https://dmgordon.org/papers/hcd.pdf) and Hall–Horsley–Stinson §3 | The tabulated small-ratio classification runs through $13/4$. Here $71/19>13/4$. The Schönheim bound is $\lceil 4(71/19)\rceil=15$ at every scale, since $3<(71s-1)/(19s-1)\le4$. |
| [Todorov, 1989](https://doi.org/10.1007/BF02124682), Theorems 2.1, 3.1 and 4.4 | At scale one neither 19 nor 18 divides 70. More generally both $(71s-1)/(19s)$ and $(71s-1)/(19s-1)$ lie strictly between 3 and 4. In Theorem 4.4 the parameter $q\ge5$ would give $j=q(19s-1)-(71s-1)\ge24s-4$, incompatible with $19s\ge(j+1)(q^2-q+1)$. |
| [Bryant, Buchanan, Horsley, Maenhaut and Scharaschkin, 2011](https://doi.org/10.1007/s00493-011-2639-y), Theorems 3.4 and 4.2 | These give at most one above Schönheim, hence at most 16 here. At scale one $342$ does not divide $71\cdot72$ and $18$ does not divide 71. |
| [Horsley, *Generalising Fisher's inequality to coverings and packings*](https://arxiv.org/pdf/1409.0485), Theorems 1 and 14 | At scale one $r=4,d=2,n=3$. Theorem 1 gives $\lceil355/20\rceil=18$. In 14(a), $\alpha=5/6,\ \beta=5/42$ give $71[4(\alpha-\beta)+\alpha]/[1+19(\alpha-\beta)]=11005/612$, again rounding up to 18. Part (b) would need $40<12$ and (c) would need $2<3/2$. For $s\ge2$, $d=5s-3\ge n$. |
| [Horsley and Singh, *New lower bounds for t-coverings*](https://arxiv.org/pdf/1706.06825), Theorems 6 and 18 | At $t=2$ the subset size in this method is one. With the usual replication bound of four, the corresponding estimates reduce to the pair bounds above. |
| [Thomas James Ball, singleton bound, Theorem 1](https://doi.org/10.5281/zenodo.24912096) | The case $q=4$ needs $71s\ge4(19s-1)+1=76s-3$, false for every positive $s$. Larger orders also miss. Order three gives 12. |
| [Xiong, Max-Cut improvement](https://github.com/XtraSensei/covering-61-11-2/blob/a26be1c753741a28a2ecbb8648fe76d64e6e004c/C61-11-2-paper.tex) and [Gardiner, covering results](https://github.com/renidrag/covering) | Xiong's indicated divisible case needs $(v-1)/(k-1)$ integral. The $v=4k$ and integral-multiple families do not include this ratio. No matching all-scale theorem was located in the material checked. |

## The example at scale one and methodological precedents

| Question | Evidence | Interpretation |
|---|---|---|
| Can 19 blocks cover 71 points? | The [La Jolla Covering Repository data](https://github.com/dmgordo/LJCR/blob/459bcaf247bd8d34610d946b0465864f7d4dfa37/coverings/coverdata.json) record `C(71,19,2)` with `low_bd` 18 and `size` 19. The history credits Jan de Heer and Steve Muir on 16 March 2011. [Brown's archived table](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/live/live_t2.json) agrees under `71,19`. | The upper bound is longstanding. The [block list](blocks.txt) here is from the project's verification archive. Its identity with the 2011 list has not been established. |
| Has anyone already ruled out 18 blocks at 71 points? | **Yes, as a reported computation.** Philip Morgan Brown explicitly includes `(71,19;18)` in his [preprint, line 360](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/preprint/main.tex#L360) and [summary, line 49](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/SUMMARY.md#L49). | His pooled model excludes the cell. The original per-point model misses it, and adding block composition recovers it. This finite result deserves explicit credit even though it falls outside the 14 headline Lean cases. This review did not replay Brown's computation. |
| Does the earlier exclusion cover all scales? | Brown's [case list and formalization](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/preprint/main.tex#L375-L416) give finite instances, including $C(56,15,2)=19$. The model comparison lists a specific triple for 71. | In Brown's notation the minimum degree remains 4, but the excess per low point becomes $4(19s-1)-(71s-1)=5s-3$, and the total excess at 18 blocks becomes $58s$. A calculation with the values 2 and 58 at scale one does not certify the other scales. |
| Is reducing to a small weighted support new? | [Adam Brink, 2026](https://doi.org/10.5281/zenodo.24484544) describes rational linear algebra preserving block loads on at most 14 points, then counting and parity, for $3v\ge10k$. Brown also uses sparse weights and repeated intersections in [Three Cases of Füredi's Conjecture](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/three-cases-furedi/preprint/three-cases.tex). | These are methodological precedents. Brink's stated lower bound is 15 blocks. The present argument treats 18 blocks, forces eight points of degree four and ten of degree five, then eliminates repeated pairs through the latter. |

Duplicating every point gives an upper bound for all positive multiples. To see the logical gap for lower bounds, $C(8,2,2)=28$ because every pair needs its own block, while the lines of the affine plane of order four give $C(16,4,2)\le20$. A covering of a larger instance can separate copies. The [proof](PROOF.md) therefore applies its lower bound afresh at every scale.

## Scope and limits

Searches covered the literal parameters, variants such as `(71,19;18)`, scaled parameters, $71/19$, $19/71$, $56/15$, $15/56$, $L(18)$, the first Mills number, fractional matchings on 18 vertices, pair coverings, voting thresholds and all-to-all comparison. Sources included project repositories and their supporting files, arXiv, Hexagon, DOI records via DataCite and Crossref, Zenodo and citation searches via OpenAlex. The [16-value preprint](https://doi.org/10.5281/zenodo.25625788) concerns triples.

The live Covering Repository entry could not be read directly. The two snapshots above document the historical bounds and do not establish today's listing. For Todorov and Bryant et al. the theorem checks use [Brown's transcriptions](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/preprint/main.tex#L445-L465) alongside bibliographic records. Full texts of those articles and some earlier sources were unavailable. Brink and He were checked at the level of their public record descriptions. Some index queries timed out. Unindexed work, later revisions and indirect implications of other theorems may have been missed. The prior-work assessment is separate from the formal proof.
