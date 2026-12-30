# Super-Polylogarithmic Leaves for Comparison Trees

A finite binary tree compares distinct coordinates of a real vector by strict inequality and returns an affine function at each leaf. All leaves count, including unreachable ones. The output must be continuous. Nonseparability excludes every expression as a sum of two functions on complementary nonempty coordinate sets, with no regularity required of the summands.

For each integer $d\ge 2$, put $s=\sqrt{\log_2 d}$. Every such nonseparable tree in dimension $d$ has at least
$$d\sqrt{s}\,2^{s/2}/8$$
leaves. The unrestricted minimum grows faster than $d(\log_2 d)^k$ for each fixed real $k>0$, yet is at most $48d^{\log_{10}320}$. Requiring convexity or requiring concavity gives the same exact minimum $2^{d-1}$. The maximum and the sum of absolute successive differences attain the convex minimum. Their negatives attain the concave minimum.

[Grigoriev, Karpinski and Yao, Remark 1](https://theory.informatik.uni-bonn.de/marek/publications/MAX.pdf) record the linear MAX count for almost all inputs. Here the lower bound follows from a theorem on interaction components, and the upper construction works on all inputs. The separate results on disjoint cones use a proof of the [Bollobás two-families inequality](https://doi.org/10.1007/BF01904851) by deletion.

## Reading and building

Use Lean and Mathlib v4.35.0. Run `lake build` from this directory and `lake build SuperPolylogarithmicLeafLowerBoundNonseparable.Verify` for the axiom queries. The implementation uses namespace `ComparisonTree`.

- `Challenge.lean` specifies the 13 statements listed in `comparator.json`. Its proof placeholders are confined to the specification.
- `Solution.lean` imports the proved library. `Main.lean` collects the results. `Sanity.lean` supplies witnesses and tests of the definitions.
- `Lower.lean` and `Growth.lean` give the unrestricted lower bound and its limit consequence. `Convex.lean`, `Attainment.lean` and `Barrier.lean` treat convexity, concavity and linear combinations.
- `Cones.lean` treats the disjoint gate model. `Polynomial.lean` gives the unrestricted construction.
- `Verify.lean` prints the axioms of each declaration explicitly listed below its header. The allowed axioms of the proved library are `propext`, `Classical.choice` and `Quot.sound`.

[Companion paper](https://mathdiscoveries.org/results/super-polylogarithmic-leaves-for-comparison-trees) · Apache 2.0

Generated and checked by AI systems. No human mathematician has yet refereed the proof.

## Prior Work and Antecedents

- **Béla Bollobás**, *"On generalized graphs"* (`https://doi.org/10.1007/BF01904851`) — The two-families inequality is proved by deletion in ComparisonTree.two_families for the two cone bounds.
- **Dima Grigoriev, Marek Karpinski, and Andrew Chi-Chih Yao**, *"An Exponential Lower Bound on the Size of Algebraic Decision Trees for MAX"* (`https://theory.informatik.uni-bonn.de/marek/publications/MAX.pdf`) — Remark 1 records the linear MAX count for almost all inputs. ComparisonTree.component_bound and ComparisonTree.extremizers recover the count in the pairwise model with affine outputs correct on every input and extend the lower bound to other convex nonseparable continuous functions in that model.
- **Moritz Grillo, Christoph Hertrich, and Georg Loho**, *"Depth-Bounds for Neural Networks via the Braid Arrangement"* (`arXiv:2502.09324`) — The braid arrangement also occurs in this study of neural network depth (DOI 10.52202/085713-4257).
- **Anders Björner and László Lovász**, *"Linear decision trees, subspace arrangements and Möbius functions"* (`doi:10.1090/s0894-0347-1994-1243770-0`) — This work studies linear decision trees and subspace arrangements.
- **Anders Björner, László Lovász, Andrew Chi-Chih Yao**, *"Linear decision trees: volume estimates and topological bounds"* (doi:10.1145/129712.129730) — The abstract describes the k-equal decision problem.
- **Moritz Grillo**, *"Expressivity and complexity of ReLU neural networks"* (doi:10.14279/depositonce-25109) — Background on braid conformity and the Lovász extension.
- **Erik Larsson**, *"Topological lower bounds in complexity theory"* (https://kth.diva-portal.org/smash/get/diva2:793555/FULLTEXT01) — The abstract describes methods for the k-equal problem.

## Reading the search records

Line 15 of `sources/litsearch.md` gives 2025 for Moritz Grillo’s TU Berlin dissertation, [*Expressivity and complexity of ReLU neural networks*](https://doi.org/10.14279/depositonce-25109). The [TU Berlin repository](https://depositonce.tu-berlin.de/items/65cc388b-7dee-4344-a735-83bb8bc99b26/full) gives the publication year as 2026. [DataCite](https://api.datacite.org/dois/10.14279/depositonce-25109) lists 2026-04-30 for both `Accepted` and `Available` and 2026 for `Issued`.

[OpenAlex record W4407576307](https://openalex.org/W4407576307) lists DOI [10.52202/085713-4257](https://doi.org/10.52202/085713-4257) for *Depth-Bounds for Neural Networks via the Braid Arrangement* by Moritz Grillo, Christoph Hertrich, and Georg Loho.

The following remarks clarify the chamber partition and the component bound.

- Each strict coordinate order fixes every test outcome. On inputs with distinct coordinates the order chambers therefore refine the leaf partition. A leaf can contain several chambers.
- For a continuous convex tree output $f$, every chamber closure contains zero, so the affine forms on the chambers all have constant term $f(0)$. The normalized output $f-f(0)$ is the support function of the base polytope of the submodular set function $S \mapsto f(\mathbf{1}_S)-f(0)$.
- In dimension $d \ge 2$, a comparison tree computing a continuous convex or concave function with $c$ connected components in its interaction graph has at least $2^{d-c}$ leaves. For every integer $1 \le c \le d$, both the convex and the concave classes attain this bound.
- In dimension three the sum of the three pairwise absolute differences is convex and has a connected interaction graph. Its six strict orders give six different gradients, the permutations of (−2,0,2), and hence require at least six leaves.

Note: `READER_CHECKSUMS.json` maps each shipped file whose bytes differ from the audited source file to the copy supplied here: `reader_sha256` is the digest of the shipped file in this repository, and `source_sha256` is the digest of the source file before reader-copy edits. A Lean file whose comments changed after an earlier audit, with its Lean code unchanged, also carries its digest at that audit. `per_file_sha256` in `receipt.json` lists only Lean files, as shipped; for the other files named in `READER_CHECKSUMS.json`, that list is the source.
