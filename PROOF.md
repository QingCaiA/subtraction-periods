# Proof guide and statement audit

The hyperlinks point to Lean declarations. Names below are relative to `Subtraction`. A period may start after an arbitrary prefix. A **least** period minimizes over every such start. An **onset** is the first heap from which periodicity holds, minimized even over competing positive periods.

## Model

[`Basic.lean`](Subtraction/Basic.lean) represents a finite move set by a list of naturals. `Positive` excludes zero. Membership determines legality, so the universal claims also cover redundant listings. Constructions that bound the number of moves provide duplicate-free lists. Sorting the move labels plays no role in the recurrence.

* `IsSG S g` is the wall recurrence at every heap $n\ge 0$. For each $s\in S$ with $s\le n$, the target value $g(n-s)$ differs from $g(n)$. Each $v<g(n)$ occurs at some such target. These are the two clauses defining the minimum excluded value.
* [`Sink.IsSinkSG S g`](Subtraction/SinkBasic.lean) sets $g(0)=0$. At $n>0$ all moves are available and natural subtraction takes an overshoot to zero. Each rule has a uniqueness theorem, `unique_sg` or `Sink.unique_sink_sg`. Existence in the constructions is proved by exhibiting functions satisfying the entire recurrence.
* `Outcome g n` is the losing predicate $g(n)=0$. [`win_period` and `original_heaps`](Subtraction.lean#L93) connect this to the win bit beginning at positive heap one. The latter theorem requires between two and nine distinct positive moves. Numerical onsets in this note are heap labels, not indices into a reindexed array.
* `Tail f b p` requires $f(n+p)=f(n)$ for every $n\ge b$. `Period` adds $p>0$ and quantifies over $b$. `Least` and `Onset` implement the two minima above. `at_tail` pulls any eventual period back to the start of an already periodic tail. [`least_dvd`](Subtraction/Spectrum.lean#L11) reduces the second period modulo the least one.

## Four as the threshold

For a finite nonempty set, write $d=\min S$, $M=\max S$. The 1-layer in wall play is the losing set translated by $d$, by [Ferguson's pairing](Subtraction/Rigidity.lean#L93). In sink play [the pairing](Subtraction/SinkRigidity.lean#L73) says $g(n)=1$ exactly when $g(n+M)=0$ for $n>0$. Both facts have precedents. They identify two disjoint layers using only one outcome sequence and a move extremum.

Suppose the outcomes repeat with positive period $q$ from $b$, and let $z$ count losses in $[b,b+q)$. For sink take $b>0$. In the periodic region, zeros and ones each occupy $z$ residues. If $q\le 2z+1$, at most one residue remains. No allowed step can be a multiple of $q$, since it would then connect two sufficiently late losses. Consequently no sufficiently late position in the remaining residue can reach another value at least two. The mex rule forces value two there.

| Claim and hypotheses | Formal statement |
|---|---|
| Wall, $q\le 2z+1$. All values are at most two and $q$ is a period from $b+d+M$ | [`Rigidity.dense_tail`](Subtraction/Rigidity.lean#L352) |
| Sink, same inequality, $b>0$. The corresponding start is $b+M$ | [`SinkRigidity.dense_tail`](Subtraction/SinkRigidity.lean#L151) |
| Wall, the remaining positions have no legal edge between them after $b+d$. This suffices even without the count condition | [`Rigidity.independent_tail`](Subtraction/Rigidity.lean#L190) |
| Both rules, nonempty finite positive sets. A least outcome period at most three is also the least SG period | [Wall](Subtraction/Rigidity.lean#L249) and [sink](Subtraction/SinkRigidity.lean#L201), `small_period` and `small_least` |
| Both rules admit separation at four, neither admits it below four | [`threshold`](Subtraction.lean#L44) |

The more general wall lemma [`translated_layer_iff`](Subtraction/Rigidity.lean#L49) identifies the whole layer of value $j$ with the losing set shifted by $t$ exactly when all earlier heaps below $t$ have value less than $j$ and every shifted loss has value at least $j$. It is used for $j=1,t=d$.

## Why eight is missing from one spectrum

Assume wall play, $d\equiv2\pmod4$, outcome period four and SG period eight. Neither period has to be least. On a sufficiently late tail, a loss and its paired one occupy the two residues of a common parity. A move between two values at least two therefore has size $2\bmod4$.

Suppose $x,y$ agree modulo four but $g(x)>g(y)$. They must differ by four modulo eight, and $g(y)\ge2$ by the paired layers. Some move $s$ takes $x$ to value $g(y)$. The value at $y-s$ differs from $g(y)$ and is also at least two.

* If $g(y-s)<g(y)$, a second move $t$ takes $x-s$ to value $g(y-s)$. But $x-s-t$ has the residue of $x$ or $y$ modulo eight.
* If $g(y-s)>g(y)$, choose $t$ taking $y-s$ to value $g(y)$. A landing congruent to $x$ is impossible. A landing congruent to $y$ makes $y-t$ congruent to $x-s$ modulo eight, giving a forbidden move from $y$ to its own value.

This proves [`Exclusion.four_of_eight`](Subtraction/Exclusion.lean#L89). Its tail bound leaves room for both subtractions. For the specific losing set $P=\{0,1,4,16\}\cup\{24,28,\ldots\}$, heaps one and two [force the minimum move to be two](Subtraction/Spectrum.lean#L227). Hence eight is excluded. Divisibility by four follows from the outcome projection and `least_dvd`.

## Constructing the other periods

For $p=4k$, $k\ge8$, use $A=\{2,5,7,9,11,13,19,21\}$ and add $p-2$. The [wall word](Subtraction/Wall.lean#L7) begins with the 30 digits below, grouped for readability.

~~~text
0011 0213 2233 4455 0617 6672 0314 05
~~~

From heap 30 onward, read the next word at index $n\bmod p$, with the first digit at residue zero.

~~~text
0314 0213 0213 0213 0213 0412 (0312)^(k-6)
~~~

[`Wall.family_sg`](Subtraction/Wall.lean#L152) checks the mex rule at **all** heaps. For period $p$ from heap $b$ and steps at most $M$, [`of_window`](Subtraction/Wall.lean#L51) reduces the test to $n<b+M+p$. At larger heaps every option and the proposed value can be shifted back by $p$. Here the bound is $2p+28$.

For $p\ge60$, a check for period $p+4$ transfers to one for $p$. At $n<55$ keep $n$. At $55\le n<p+59$ use $n-4$. Thereafter use $n-8$. The short moves are at most 21 and the long move increases by four, so the inserted blocks preserve all the option values and their availability. The formal transfer lemma checks the three regions separately. Kernel reduction handles $8\le k\le15$.

The outcome is [exactly $P$](Subtraction/Spectrum.lean#L57). Any SG period is divisible by four. In the periodic word the value four at an index congruent to three modulo four occurs only at residue three modulo $p$. This forces [minimality](Subtraction/Spectrum.lean#L70). The mismatches at heaps 20 and 29 certify the [outcome onset 21](Subtraction/Spectrum.lean#L28) and SG onset 30.

| Scope | Statement |
|---|---|
| Every positive multiple of four except eight has a realization with outcome $P$, at most nine distinct moves and SG periodic from heap 32. For $p\ge16$ use $A\cup\{p-2\}$ | [`Wall.fixed_realization`](Subtraction/Spectrum.lean#L242) and [short certificates](Subtraction/Spectrum.lean#L108) |
| Necessity and sufficiency over unrestricted finite positive move sets with outcome $P$ | [`Wall.fixed_spectrum`](Subtraction/Spectrum.lean#L255) |
| The union over all wall games of least outcome period four and minimum move congruent to two modulo four gives the same spectrum | [`Wall.min_two_spectrum`](Subtraction/Spectrum.lean#L272) |
| For every bound there is a larger least SG period with the same outcome and both exact onsets held fixed | [`wall_unbounded`](Subtraction.lean#L58) |

The union statement allows the outcome to vary. It does not assert that each possible outcome has this spectrum.

## Same moves under both rules

For $p=4k$ and $k\ge11$ the base changes to $\{2,3,9,11,15,17,19,21\}$. Add $p-2$. [`Simultaneous.simultaneous`](Subtraction/Simultaneous.lean#L205) proves the table in the README. The wall losing set is now $\{0,1,5,6,13\}\cup\{n\ge26:n\equiv1\pmod4\}$. This is a second family.

The [wall certificate](Subtraction/Simultaneous.lean#L107) uses a fixed prefix of length 39. The [sink certificate](Subtraction/Sink.lean#L161) uses blocks of length $p$ and separately encodes the first three blocks and the repeating block. A local check sees only the current block and its predecessor. The proof reduces the block index to five cases and contracts the variable width by four. The [outcome onset](Subtraction/Sink.lean#L251) is $p+25$. The [SG onset](Subtraction/Sink.lean#L277) is $2p+36$. Again an isolated residue within a fixed class modulo four certifies minimality.

[`Simultaneous.realize`](Subtraction/Simultaneous.lean#L371) adds kernel-checked paired certificates for multipliers 1 through 10. [`joint_spectrum`](Subtraction.lean#L27) combines necessity and sufficiency. The same set works under both rules for each multiplier. The two SG sequences need not be identical to have the same least period.

## A limitation in sink play

[`Sink.first_loss`](Subtraction/Finite.lean#L58) locates the first positive loss at $M+1$. A loss at $n>0$ forces every move below $n$. At most $2^{n-1}$ subsets remain. The formal proof branches on membership and uses uniqueness for lists representing the same set. It constructs a covering list of possible least periods, which need not be minimal.

[`finite_at_loss`](Subtraction/Finite.lean#L71) gives that bound. [`fixed_finite`](Subtraction/Finite.lean#L84) applies to any prescribed outcome function. More generally, with outcome period $q>0$ from $b\ge0$, some positive loss occurs no later than $b+q$. [`fixed_tail_finite`](Subtraction/Finite.lean#L96) gives a list of length at most $2^{b+q-1}$. These are counting consequences of the known first-loss observation.

## Verification

`lakefile.toml` treats warnings as errors. All imports are internal or from Lean's bundled `Std`. Finite word tests use `decide +kernel` with explicit correctness lemmas. Increasing a recursion or heartbeat budget allows longer checks. It adds no theorem to the environment. The JavaScript wrapper orchestrates processes and checks coverage and hashes. Its output is not an input to a proof.

[`Audit.lean`](Audit.lean) requests the transitive axiom dependencies of all 79 named public theorems. [`verification.txt`](verification.txt) records the source hashes, exact versions, command results and union of dependencies. The permitted union consists of `propext`, `Classical.choice` and `Quot.sound`. The build has 11 project modules. The audit file is a separate client.

The aggregate prefix-mode checker exited abnormally on the development Windows host. The recorded procedure uses `leanchecker --fresh -v Subtraction`. This replays the root and its imported declarations in an empty environment with the Lean kernel. It uses the same kernel implementation as Lean. Replay checks proof terms, leaving the correctness of the human interpretation and the bibliographic assessment open to review.
