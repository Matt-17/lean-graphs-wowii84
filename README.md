# WOWII Conjecture 84, a shorter Lean proof (an exercise)

**This is an exercise, and the proof idea is not ours.** The conjecture was already solved, and
[formal-conjectures pull request 8494](https://github.com/google-deepmind/formal-conjectures/pull/8494)
by GitHub user JimmyHungX already contains a complete Lean proof. Its argument builds on
S. Fajtlowicz (1988). The first proof of the conjecture is due to J. J. Gebendorfer.
We rewrote the Lean proof of pull request 8494 as an exercise. The result is a small improvement:
the same argument in about half the lines. See [Credit](#credit).

A complete Lean 4 / Mathlib proof of Conjecture 84 from E. DeLaViña's
*Written on the Wall II* (conjectures of Graffiti.pc). The proof contains no `sorry`:

> If G is a simple connected graph, then tree(G) ≥ 2 rad(G) / δ(G).

Here tree(G) is the number of vertices of a largest induced subtree, rad(G) the radius and
δ(G) the minimum degree.

The statement is `conjecture84` from
[google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures)
at commit `cd7eb4d`, used unchanged:

```lean
theorem conjecture84 (G : SimpleGraph α) [DecidableRel G.Adj]
    (h : G.Connected) (hδ : 0 < G.minDegree) :
    2 * (G.radius.toNat : ℝ) / (G.minDegree : ℝ) ≤ (largestInducedTreeSize G : ℝ)
```

## Credit

The mathematics is not new here.

- J. J. Gebendorfer gave the first proof in a manuscript of 28 October 2026
  ([formal-conjectures issue 7663](https://github.com/google-deepmind/formal-conjectures/issues/7663)).
  [ProblemHunter/wowii84-lean](https://github.com/ProblemHunter/wowii84-lean) formalized that
  proof.
- This repository follows a different argument, from
  [formal-conjectures pull request 8494](https://github.com/google-deepmind/formal-conjectures/pull/8494)
  by GitHub user JimmyHungX, which already contains a complete Lean proof.
  That argument builds on S. Fajtlowicz, *A characterization of radius-critical graphs*,
  J. Graph Theory 12 (1988), 529–532.

The only thing this repository adds is a shorter formal proof of the same argument, a small
improvement made as an exercise.

| Formalization | Lines | Lines of code |
| --- | --- | --- |
| ProblemHunter/wowii84-lean | about 2,500 | |
| Pull request 8494 | 1,104 | 940 |
| This repository (`Wowii84/Conj84.lean`) | 507 | 424 |

Lines of code exclude blank lines and comments. All three use the definition of
`largestInducedTreeSize` from formal-conjectures. This proof also uses two lemmas from that
library, `IsTree.induce_insert_of_unique_adj` and
`Walk.induce_support_isTree_of_length_eq_dist`, about 115 lines between them.

## The proof

* **δ(G) ≥ 2.** A shortest path between two vertices at distance diam(G) is an induced tree on
  diam(G) + 1 > rad(G) ≥ 2 rad(G) / δ(G) vertices.
* **δ(G) = 1.** Let ℓ be a leaf and r = rad(G) ≥ 2. Take a smallest connected vertex set K
  that contains ℓ and has radius at least r.
  - **Fajtlowicz's argument (`closure`).** Suppose x ∈ K has two neighbours in K and K − x is
    connected. By minimality K − x has radius below r, so a centre of K − x sees all of K
    except x within distance r − 1. From this, every
    neighbour of x has the same two properties. Because ℓ has only one neighbour, every vertex
    of K with two neighbours is a cut vertex of K.
  - **Removing the leaves (`strip_radGe`)** lowers the radius by at most one.
  - **Lemma Q (`lemmaQ`).** A set of radius at least q ≥ 1 contains a connected J, an induced
    tree T ⊆ J, and non-cut vertices Z ⊆ T of J, with |Z| ≥ 2 and |T| + |Z| ≥ 2q + 2.
  - **Private neighbours (`extend`).** Each z ∈ Z is a cut vertex of K but not of J. So z has
    a neighbour in a component of K − z that misses J. Adding these neighbours to T gives an
    induced tree on |T| + |Z| ≥ 2r vertices.

What made it shorter:

* A vertex set S is handled as the graph `R G S`: G with only the edges inside S, on all
  vertices. Mathlib's walks, distances and `Walk.transfer` then apply directly.
* Lemma Q and the main lemma share one `step` lemma (strip, recurse, extend).
* The private neighbours come from a short recursion along a walk (`walk_exit`) into a "far"
  component. The new vertices are non-cut because each has a single neighbour (`conn_sub`).

## Checking

Lean `v4.34.1`, Mathlib through formal-conjectures.

```bash
lake exe cache get
lake build          # builds the proof and prints its axioms
lake build Check    # optional: compares with the unchanged upstream statement
```

Both report `[propext, Classical.choice, Quot.sound]`. `Check.lean` imports the upstream file
`FormalConjectures/WrittenOnTheWallII/GraphConjecture84.lean`, where the conjecture is still
proved by `sorry`, and proves

```lean
theorem Wowii84.check.{u} :
    type_of% @WrittenOnTheWallII.GraphConjecture84.conjecture84.{u} :=
  @Conj84.conjecture84.{u}
```

so the theorem here has exactly the upstream type.

## How this was made

The Lean code was written by Claude (Anthropic) in a Claude Code session, following the
argument of pull request 8494, and checked by the Lean kernel. Nobody has peer reviewed it.

## License

Apache License 2.0, like formal-conjectures.
