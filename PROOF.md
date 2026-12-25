# An 18-block obstruction for pair coverings

Let $C(v,k,2)$ be the least number of $k$-element subsets of a $v$-element set that cover all its unordered pairs. Blocks may repeat. Repetitions cannot lower a minimum.

**Theorem.** If $2\le k<v$ and $15v\ge56k$, then $C(v,k,2)\ge19$.

The key is to replace the original points by at most 18 weighted points while preserving every block load. The weights can be rational, but the number of blocks shared by two points stays integral. The proof exploits both facts. See the [literature review](LITERATURE.md) for related support reductions and the example at scale one.

## 1. Reduce the support

Suppose a covering uses $b\le18$ blocks. Every point belongs to at least two blocks, since one block contains at most $k-1<v-1$ partners. Give each point weight $15/k$. Each block has load 15 and total weight is $15v/k\ge56$.

As long as more than $b$ weights are positive, their incidence vectors in $\mathbb Q^b$ are linearly dependent. Choose nonzero rational dependence coefficients $d_i$ on the positive support with $\sum_i d_i\le0$, reversing sign if needed. There is a positive coefficient, since the vectors are nonnegative and nonzero. Replace each supported weight $w_i$ by

$$
w_i-\lambda d_i,\qquad \lambda=\min_{d_j>0}w_j/d_j.
$$

All weights remain nonnegative. At least one vanishes, every block load is unchanged, and total weight cannot decrease. Iteration gives a support of size at most $b$ with positive weights of sum $T\ge56$.

## 2. Determine the degrees

Sum only over supported points. Write $p_i$ for the degree of point $i$ and $m_{ij}$ for the number of blocks containing both $i$ and $j$, so $m_{ii}=p_i$. Summing all block loads, then just those through $i$ and subtracting $T$, gives

$$
\sum_i p_i w_i=15b,\qquad
(p_i-1)w_i+\sum_{j\ne i}(m_{ij}-1)w_j=15p_i-T. \tag{1}
$$

All summands on the left of the second equation are nonnegative. Thus $p_i\ge4$ and $(p_i-1)w_i\le15p_i-T$.

Call the $a$ points of degree four low and the other $c$ points high. Let $L,R$ denote their respective total weights. Set $e_i=(p_i-5)w_i$ for high points and $E=\sum_{\rm high} e_i$. Then

$$
a+c\le b\le18,\qquad L+R=T,\qquad 0\le E=15b-5T+L\le L-10.
$$

Each low weight is at most $4/3$. Each high weight satisfies $w_i\le19/4+e_i/2$. For degree five this follows from (1). At degree six, (1) gives $w_i\le34/5<19/2$, which suffices since $e_i=w_i$. At degree seven or more, $e_i\ge2w_i$.

Consequently $10\le L\le4a/3$ forces $a\ge8$. In the other direction,

$$
56\le T\le L+\frac{19c}{4}+\frac E2
\le 2a+\frac{19(18-a)}4-5.
$$

At $a=9$ the right side is $223/4<56$ and it decreases thereafter. Thus $a=8$. Substituting $c\le9$ in $T\le 2a+19c/4-5$ would give $T\le215/4$, so $c=10$ and $b=18$.

Now $E\le2/3$. If any high point had degree at least six, its weight would be at most its $e_i$. Including the nine others would give

$$
R\le e_i+9\cdot19/4+(E-e_i)/2\le 9\cdot19/4+2/3<56-32/3\le R.
$$

Hence every high degree is five. The equations $4L+5R=270$ and $L+R=T$ imply

$$
L=5T-270,\quad R=270-4T,\quad T\le (270+32/3)/5=842/15<225/4. \tag{2}
$$

## 3. Rule out repeated pairs through a high point

Each low weight is at least $10-7(4/3)=2/3$. Each high weight is at least $56-32/3-9(19/4)=31/12>2$.

If a low point and a high point share at least two blocks, the excess $m_{ij}-1$ is at least one. At the low point, (1) then bounds the high weight by $60-T-3(2/3)\le2$, a contradiction.

If two distinct high points $i,j$ share at least two blocks, adding their two equations (1) gives $5(w_i+w_j)\le2(75-T)$. The other eight high weights are each at most $(75-T)/4$. Thus $5R\le12(75-T)$. Substituting $R=270-4T$ forces $T\ge225/4$, contradicting (2).

Every high point therefore meets each other supported point exactly once. Summing (1) over the ten high points yields $4R=10(75-T)$. With (2) this says $T=55$, contradicting $T\ge56$. This proves the theorem.

## 4. An infinite family attaining the bound

For the example at $s=1$, [Philip Morgan Brown](https://github.com/morganb180/ai-covering-designs/blob/e4ecb087c2def43328f7640240eb39cb42caee12/pair-covering-exact-values/SUMMARY.md#L49) previously reported a computational exclusion of 18 blocks. The argument above supplies a lower bound uniform in $s$.

The [19 blocks](blocks.txt) of size 19 cover all $\binom{71}{2}=2485$ pairs. Lean checks the block sizes and the incidence mask of every point, then checks that every pair of masks shares a set bit. [A separate Python check](verify.py) enumerates pairs directly.

For any positive integer $s$, replace each original point by $s$ distinct copies, keeping all copies together in each block. The 19 enlarged blocks have size $19s$. Copies of distinct points meet by the original covering property. Copies of one point meet in any block that contained it.

Finally $15(71s)-56(19s)=s>0$, so the theorem excludes all covers with fewer than 19 blocks at this same scale. Therefore

$$
\boxed{C(71s,19s,2)=19\quad\text{for every integer }s\ge1.}
$$

The formal counterparts are [`General.barrier19`](C71.lean#L353), [`General.family_C71_19`](C71.lean#L601), and [`Review.family`](Audit.lean#L9).
