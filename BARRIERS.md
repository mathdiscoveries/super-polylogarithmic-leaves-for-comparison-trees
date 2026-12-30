# Scope and proof methods

The tree model counts every syntactic leaf. All comparisons are between coordinates. A strict test sends ties to its second child. A weak test can be represented by reversing the indices and exchanging the children. The bounds concern global continuity of the computed function. For example, the proof at a cube vertex uses continuity to evaluate there the affine form selected on a neighboring region.

The exact minimum for general nonseparable continuous outputs remains undetermined. The quadratic lower bound with coefficient 2/9 concerns the number of private coordinates in the specified disjoint cone model. It requires mutually exclusive strict gates and a partition of the private coordinates into nonempty groups. It gives no quadratic bound for unrestricted trees.

The implementation replaces the entropy argument of sources/proof.md with finite weighted subset counts, as the paper does. A partition of the coordinates tracks which comparisons have been fixed. At each merge of two classes, the proof chooses a branch with at most half the current candidate traces, giving a count of distinct paths even when some syntactic leaves are unreachable. The selector on five coordinates and the comparison of the numerical exponents use finite kernel computations.

No published result is assumed as an extra hypothesis. Generated and checked by AI systems. No human mathematician has yet refereed the proof.
