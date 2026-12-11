# Nonexistence of entropic realizations for the five registered rays of PC-5395

None of the extreme rays 333, 419, 612, 874 and 1313 of the five-variable Shannon cone contains the entropy vector of a finite probability law in its relative interior. The argument allows arbitrary real probabilities. A relative-interior realization of an extreme ray must have entropy vector $\lambda h$ for its listed generator $h$ and some $\lambda>0$. All Shannon expressions used below are homogeneous. [Registered problem](https://openrsi.foundation/openrsi-physics/#commons/p/PC-5395) · [Catalogue and earlier exclusions](https://arxiv.org/html/2402.14053v3#S8)

## Common information from two conditional independences

Let $S,T$ be finite random tuples and suppose $Z$ obeys $I(Z:S\mid T)=I(Z:T\mid S)=0$. Form the bipartite graph on their positive-probability values with an edge for each supported pair $(s,t)$. Let $G$ denote the connected component of the realized pair. Then $H(G\mid S)=H(G\mid T)=0$. On each edge, $p_{Z\mid S=s}=p_{Z\mid T=t}$ because both equal $p_{Z\mid S=s,T=t}$. These laws agree throughout the component, yielding $I(Z:ST\mid G)=0$. One $G$ works simultaneously for every $Z$ satisfying the two independences, since the graph depends only on the law of $(S,T)$. The conditional version applies to each positive-probability value of the conditioning variable.

## Rays 333, 419, 612 and 874

The table lists the tuples for the common-information argument. The two required conditional mutual informations are zero for each indicated $Z$, as computed from the listed generator. Letters $A,B,C,D,E$ correspond to catalogue indices 1 through 5. Juxtaposition denotes the joint tuple.

| Ray | $S$ | $T$ | $Z$ |
| --- | --- | --- | --- |
| 333 | $B$ | $CD$ | $E$ |
| 419 | $A$ | $DE$ | $B$ and $C$ |
| 612 | $A$ | $BE$ | $C$ and $D$ |
| 874 | $A$ | $B$ | $D$ and $E$ |

For each row, adjoin the common variable $G$. On the hypothetical six-variable entropy vector, impose elemental Shannon nonnegativity, $H(G\mid S)=H(G\mid T)=0$, and $I(Z:ST\mid G)=0$ for each indicated $Z$. After dividing by $\lambda$, the old subset coordinates equal the integer generator. The attached exact certificates express the zero linear functional as a sum of nonnegative multiples of the elemental Shannon expressions and rational multiples of the equality expressions. The equality terms sum to 1 on the normalized constraints. Each certificate would thus force $0\ge1$. The file includes a second, independent choice $(S,T)=(A,DE)$ for ray 874. [Exact certificates](nonexistence-certificates.json) · [Independent arithmetic replay](verify.py)

Rays 419 and 612 also give direct conditional-law contradictions. For ray 419, $I(A:D)=0$ and $I(B:C\mid DE)=0$. Hence $D$ is independent of $G$ and $p_{BC\mid DE}=p_{B\mid G}p_{C\mid G}$, so $I(D:BC)=0$. The generator gives $I(D:BC)=\lambda$. For ray 612, $I(A:B)=0$ and $I(C:D\mid BE)=0$. The same calculation with $p_{CD\mid BE}=p_{C\mid G}p_{D\mid G}$ forces $I(B:CD)=0$, where the generator gives $I(B:CD)=\lambda$.

## Ray 1313

In the following display the hypothetical entropy vector is $\lambda h_{1313}$. The identities are direct substitutions from the generator.

$$
\begin{aligned}
 I(C:A\mid BE)&=I(C:B\mid AE)=0,\\
 I(A:B\mid E)&=I(C:AB\mid E)=2\lambda,\\
 I(B:D\mid AE)&=I(C:D\mid AE)=0,\\
 I(E:BD)&=I(E:CD)=I(B:C)=0,\\
 I(B:D)&=\lambda.
\end{aligned}
$$

Conditioning on $E$, apply the common-information construction to $A,B$ and $C$. It gives a variable $G$ determined by both $(A,E)$ and $(B,E)$, with $I(C:AB\mid G,E)=0$. The chain rule and determinism give $I(C:G\mid E)=I(C:AB\mid E)=2\lambda$. Also

$$
 I(A:B\mid E)=H(G\mid E)+I(A:B\mid G,E).
$$

Consequently $H(G\mid E)=2\lambda$, $I(A:B\mid G,E)=0$ and $H(G\mid C,E)=0$. The original common-information construction also gives $I(A:C\mid G,E)=0$.

For $X=B$ and for $X=C$, use $I(X:D\mid AE)=0$, $I(X:A\mid GE)=0$ and $H(G\mid AE)=0$. The chain rule gives

$$
0\le I(X:D\mid GE)\le I(X:AD\mid GE)
 = I(X:A\mid GE)+I(X:D\mid AGE)=0.
$$

Since $G$ is determined by both $(B,E)$ and $(C,E)$, on each supported triple $(b,c,e)$ the conditional laws $p_{D\mid B=b,E=e}$ and $p_{D\mid C=c,E=e}$ are both $p_{D\mid G=g,E=e}$ for the same $g$. The equalities $I(E:BD)=I(E:CD)=0$ turn these into $p_{D\mid B=b}$ and $p_{D\mid C=c}$. Finally $I(B:C)=0$ ensures that for every pair of positive-probability values $b,c$, some triple $(b,c,e)$ is supported. Thus $p_{D\mid B=b}$ is the same for all such $b$. This proves $I(B:D)=0$, contradicting $I(B:D)=\lambda>0$.

## Reproduction and scope

Run `python verify.py` in this directory with Python 3.10 or later. It uses integer and rational arithmetic to verify the rank-30 zero-slack system for each listed extreme ray, the certificate identities, and every numerical premise for ray 1313. All 155 nonempty-subset coordinates match the original task package. The accompanying Lean 4.35.0 file checks the four linear contradictions, the factorization of agreeing conditional-law labels through the support components, and the constancy deduction under full pair support. The translation from entropy equalities to conditional-law statements and the intermediate probabilistic reasoning are written proofs above. [Lean file](EntropyBounds.lean)

The nonexistence proof concerns entropy vectors of finite laws. A limiting almost-entropic classification and the broader question over arbitrary faces are separate problems. The original V2 checker scores positive constructions and has no input for a nonexistence proof.
