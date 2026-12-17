# Characteristic quotients of free groups

Codex with GPT-6 developed and checked this partial result for the [frozen Lean4Human target](../../lean/targets/proposition/Target.lean) and [research issue #2](https://github.com/lean4human/L4H-20261217-082431-17A1-FreeGroupSimpleCharacteristicQuotients/issues/2). The source is pinned to commit 6d68240bf579fc237b9977cd898941dcb32c159e. The original target asks about all finite simple quotients in ranks at least three.

The Lean result excludes PSL₂(K) for rank at least three under the exact hypothesis that its outer automorphism group is abelian. Over a finite field this hypothesis follows from the published automorphism description. When the field has order pᶠ, the outer group is cyclic of order f in even characteristic and is a direct product of cyclic groups of orders 2 and f in odd characteristic. The formalization uses the abelianness hypothesis in its statement. The general finite simple group question stays open. [Guralnick–Zieve, appendix, p. 1356](https://annals.math.princeton.edu/wp-content/uploads/annals-v172-n2-p11-p.pdf#page=43) · [Abelian supplements in almost simple groups, §3](https://www.cambridge.org/core/journals/forum-of-mathematics-sigma/article/abelian-supplements-in-almost-simple-groups/DC431FD5F2999BC34548AE2AB6634AA1)

Here is the argument for the family exclusion.

1. The images of basis letters have the same nonidentity order. If they square to one, the coset order condition forces them to commute pairwise.
2. Choose two noncommuting basis images and omit a third letter. Their complementary image subgroup H contains both images. Any element centralizing H centralizes those two.
3. In PSL₂(K), two elements whose squares are nonidentity commute if they have a common nonidentity centralizing element. Lift to determinant-one matrices. A projective commutation can differ by a scalar sign. A negative sign in odd characteristic forces trace zero and hence a scalar square for the element being centralized. Ordinary commutation therefore holds for both lifts. The centralizer of the nonscalar two-by-two matrix is commutative. Thus H has trivial ambient centralizer.
4. The right translations of the omitted image give a homomorphism from H to the automorphism group of the quotient. If two translations differ by an inner automorphism, its conjugating element centralizes H. The trivial centralizer gives an injection into the abelian outer automorphism group. This contradicts the noncommuting pair in H.

Prior work establishes Nielsen connectivity for several subfamilies or ranges. The argument here uses the weaker property of a characteristic kernel, including rank three over odd extension fields. Chen, Lubotzky and Tiep’s rank-two exclusion uses the character variety. [Avni–Garion, Theorem 1.1](https://arxiv.org/pdf/0710.0437#page=2) · [Chen–Lubotzky–Tiep, Corollary 5.4](https://ems.press/content/serial-article-files/52481#page=32)

## Replay

Use Lean 4.35.0 and the Mathlib revision in [the topic lock](../../lean/environment/lake-manifest.json). Configure LEAN_PATH to include the compiled pinned dependencies, then run from the repository root. All six modules below passed with trust level zero. The displayed theorems use Classical.choice, Quot.sound and propext.

~~~sh
mkdir -p /tmp/lean4human-17a1-check
export LEAN_PATH="/tmp/lean4human-17a1-check:$LEAN_PATH"
lean --trust=0 -o /tmp/lean4human-17a1-check/Target.olean lean/targets/proposition/Target.lean
for module in CharacteristicIrredundance CharacteristicA5 CharacteristicOuter \
    CharacteristicSmallCentralizers CharacteristicPSL2 CharacteristicPSL33; do
  lean --trust=0 -o "/tmp/lean4human-17a1-check/$module.olean" "research/17a1/$module.lean" || exit
done
~~~

The PSL₃(F₃) calculation is a separate finite result. Lean checks the reduction to three constant-order cosets. The C++ program exhausts the determinant-one matrices and records the survivors of the finite check.

~~~sh
c++ -std=c++17 -O2 research/17a1/psl33-all-triples-probe.cpp -o /tmp/lean4human-17a1-psl33
/tmp/lean4human-17a1-psl33
~~~

Observed output.

~~~text
unpruned pairs 38922 triangles 271154 passes 0
~~~

A Lean certificate of this enumeration remains open. Research text and original Lean and C++ contributions on this branch are available under CC BY 4.0. The upstream target and repository files retain their original license.
