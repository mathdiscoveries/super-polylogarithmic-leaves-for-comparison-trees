# Target Mathematical Statements: Super-Polylogarithmic Lower Bound, Convexity Dichotomy, and Cone-Gating Barrier for Continuous Comparison Trees

## 1. Definitions and Notation

For an integer $d \ge 1$, write $[d] := \{1, 2, \dots, d\}$, let $e_1, \dots, e_d$ denote the standard basis of $\mathbb{R}^d$, and for $S \subseteq [d]$ let $\mathbf{1}_S \in \{0, 1\}^d$ be its indicator vector. For $t \in \mathbb{R}$, write $t^+ := \max(0, t)$. All logarithms $\log_2$ are base $2$.

1. **Comparison tree and continuity.** A *comparison tree* $T$ on $\mathbb{R}^d$ ($d \ge 2$) is a finite rooted full binary tree (every internal node has two ordered children, left and right) in which:
   - each internal node $v$ is labeled by an ordered pair $(i_v, j_v) \in [d]^2$ with $i_v \ne j_v$, and
   - each leaf $\ell$ is labeled by an affine function $A_\ell(x) = \langle w_\ell, x \rangle + b_\ell$ with $w_\ell \in \mathbb{R}^d$ and $b_\ell \in \mathbb{R}$.

   Let $L(T)$ denote the number of leaves of $T$ (all leaves counted, reachable or not; so $T$ has $L(T) - 1$ internal nodes). On input $x = (x_1, \dots, x_d) \in \mathbb{R}^d$, evaluation starts at the root and repeatedly moves from an internal node $v$ to its left child if $x_{i_v} < x_{j_v}$ and to its right child if $x_{i_v} \ge x_{j_v}$, terminating at a unique leaf $\ell(x)$ and outputting $f_T(x) := A_{\ell(x)}(x)$. A comparison tree $T$ is *continuous* if $f_T : \mathbb{R}^d \to \mathbb{R}$ is continuous on $\mathbb{R}^d$. (Allowing non-strict tests $x_{i_v} \le x_{j_v}$ at any subset of internal nodes defines the same class of continuous functions and the same minimum leaf counts.)

2. **Separability, additive block count, and $\lambda(d)$.** A function $f : \mathbb{R}^d \to \mathbb{R}$ ($d \ge 2$) is *separable* if there exist a partition $[d] = A \sqcup B$ into two nonempty subsets $A, B$ and functions $g : \mathbb{R}^A \to \mathbb{R}$ and $h : \mathbb{R}^B \to \mathbb{R}$ such that
   $$f(x) = g(x_A) + h(x_B) \qquad \text{for all } x \in \mathbb{R}^d,$$
   where $x_A := (x_i)_{i \in A}$ and $x_B := (x_j)_{j \in B}$. Otherwise $f$ is *nonseparable*. More generally, for any function $f : \mathbb{R}^d \to \mathbb{R}$, define its *additive block count* $c(f) \in \{1, \dots, d\}$ to be the maximum integer $c$ for which there exist a partition $[d] = A_1 \sqcup \dots \sqcup A_c$ into $c$ nonempty subsets and functions $f_r : \mathbb{R}^{A_r} \to \mathbb{R}$ ($1 \le r \le c$) such that
   $$f(x) = \sum_{r=1}^{c} f_r(x_{A_r}) \qquad \text{for all } x \in \mathbb{R}^d.$$
   Thus $f$ is nonseparable if and only if $c(f) = 1$.

   For each integer $d \ge 2$, define
   $$\lambda(d) := \min\big\{ L(T) : T \text{ is a continuous comparison tree on } \mathbb{R}^d \text{ with } f_T \text{ nonseparable} \big\}.$$
   Similarly, define the convex and concave minimum leaf counts
   $$\lambda_{\mathrm{conv}}(d) := \min\big\{ L(T) : T \text{ is a continuous comparison tree on } \mathbb{R}^d \text{ with } f_T \text{ convex and nonseparable} \big\},$$
   $$\lambda_{\mathrm{conc}}(d) := \min\big\{ L(T) : T \text{ is a continuous comparison tree on } \mathbb{R}^d \text{ with } f_T \text{ concave and nonseparable} \big\}.$$

3. **Kinks and interaction graph.** For a function $f : \mathbb{R}^d \to \mathbb{R}$ with $F(S) := f(\mathbf{1}_S) - f(0)$ ($S \subseteq [d]$), define for distinct $i, j \in [d]$ and $S \subseteq [d] \setminus \{i, j\}$ the discrete second difference (*kink*)
   $$K_{ij}^f(S) := F(S \cup \{i\}) + F(S \cup \{j\}) - F(S) - F(S \cup \{i, j\}).$$
   The *interaction graph* $G_f = ([d], E(G_f))$ is the simple undirected graph on $[d]$ in which $\{i, j\} \in E(G_f)$ if and only if there exists $S \subseteq [d] \setminus \{i, j\}$ with $K_{ij}^f(S) \ne 0$. Let $c(G_f)$ denote the number of connected components of $G_f$. (For any continuous function $f$ computed by a comparison tree, $c(G_f) = c(f)$.)

4. **Disjoint cone-gated function.** Let $d > t \ge 2$ be integers and partition $[d] = H \sqcup P$ into $t$ *hub* coordinates $H = \{1, \dots, t\}$ and $M := d - t \ge 1$ *private* coordinates $P = \{t + 1, \dots, d\}$. Let $N \ge 1$, let $(A_\alpha, B_\alpha)_{\alpha=1}^N$ be pairs of nonempty disjoint subsets of $H$ ($A_\alpha \cap B_\alpha = \emptyset$) whose gating cones
   $$C_\alpha := \left\{x_H \in \mathbb{R}^H : \min_{i \in A_\alpha} x_i > \max_{j \in B_\alpha} x_j\right\}$$
   are pairwise disjoint ($C_\alpha \cap C_\beta = \emptyset$ for all $\alpha \ne \beta$), and let $P = \bigsqcup_{\alpha=1}^N Y_\alpha$ be a partition of $P$ into $N$ nonempty subsets of sizes $q_\alpha := |Y_\alpha| \ge 1$ (so $\sum_{\alpha=1}^N q_\alpha = M$). The associated *disjoint cone-gated function* $f : \mathbb{R}^d \to \mathbb{R}$ is
   $$f(x_H, x_P) := \sum_{\alpha=1}^{N} \sum_{y \in Y_\alpha} \Big(\min\!\big(x_y,\, \min_{i \in A_\alpha} x_i\big) - \max_{j \in B_\alpha} x_j\Big)^+.$$

---

## 2. Statements

### Theorem 1 (Super-Polylogarithmic Lower Bound for $\lambda(d)$)
For every integer $d \ge 2$, every continuous comparison tree $T$ on $\mathbb{R}^d$ computing a nonseparable function satisfies
$$L(T) \ge \frac{1}{8}\, d \cdot (\log_2 d)^{1/4} \cdot 2^{\,\frac{1}{2}\sqrt{\log_2 d}}.$$
Consequently,
$$\lambda(d) \ge \frac{1}{8}\, d \cdot (\log_2 d)^{1/4} \cdot 2^{\,\frac{1}{2}\sqrt{\log_2 d}} \qquad \text{for all } d \ge 2,$$
and in particular $\lambda(d) = \omega\!\big(d (\log_2 d)^k\big)$ for every fixed $k > 0$.

### Theorem 2 (Exact Exponential Complexity of Convex and Concave Comparison Trees and Multi-Term Decomposition Barrier)
1. **(Exact component-rank bound)** For every integer $d \ge 2$, every continuous function $f : \mathbb{R}^d \to \mathbb{R}$ that is either convex or concave, and every comparison tree $T$ on $\mathbb{R}^d$ computing $f$,
   $$L(T) \ge 2^{\, d - c(G_f)} = 2^{\, d - c(f)}.$$
   Moreover, for every integer $c \in \{1, \dots, d\}$, equality $L(T) = 2^{d - c}$ is attained by both a convex and a concave continuous comparison tree on $\mathbb{R}^d$ with $c(f) = c$.
2. **(Exact nonseparable convex/concave threshold)** For every integer $d \ge 2$,
   $$\lambda_{\mathrm{conv}}(d) = \lambda_{\mathrm{conc}}(d) = 2^{d - 1}.$$
   Equality for $\lambda_{\mathrm{conv}}(d)$ is attained by $x \mapsto \max(x_1, \dots, x_d)$ and by $x \mapsto \sum_{i=1}^{d-1} |x_i - x_{i+1}|$ (and by their negatives for $\lambda_{\mathrm{conc}}(d)$).
3. **(Multi-term convex/concave decomposition barrier)** For every integer $d \ge 2$ and every integer $k \ge 1$, if $f = \sum_{r=1}^{k} \alpha_r g_r : \mathbb{R}^d \to \mathbb{R}$ is nonseparable, where $\alpha_1, \dots, \alpha_k \in \mathbb{R}$ and each $g_r : \mathbb{R}^d \to \mathbb{R}$ is continuous, convex or concave, and computed by a comparison tree $T_r$, then
   $$\prod_{r=1}^{k} L(T_r) \ge 2^{d - 1}, \qquad \text{and hence} \qquad \max_{1 \le r \le k} L(T_r) \ge 2^{(d - 1)/k}.$$

### Theorem 3 (Bollobás Quadratic Barrier for Disjoint Cone-Gated Functions)
Let $d > t \ge 2$ and let $f : \mathbb{R}^d \to \mathbb{R}$ be any disjoint cone-gated function on $t$ hub coordinates and $M = d - t \ge 1$ private coordinates with pairs $(A_\alpha, B_\alpha)_{\alpha=1}^N$ and private-group sizes $q_\alpha = |Y_\alpha| \ge 1$ as in Definition 4. Then every continuous comparison tree $T$ on $\mathbb{R}^d$ computing $f$ satisfies:
1. **(Per-cone lower bound)**
   $$L(T) \ge \sum_{\alpha=1}^{N} 2^{q_\alpha - 1} \cdot 2^{|A_\alpha| + |B_\alpha| - 2}.$$
2. **(Uniform quadratic barrier)**
   $$L(T) \ge \frac{2}{9}\, M^2 = \frac{2}{9}\, (d - t)^2.$$
3. **(Logarithmic sharpening for single-private cones)** If $q_\alpha = 1$ for every $\alpha \in [N]$ (so $N = M = d - t$) and $N \ge 4$, then
   $$L(T) \ge \frac{1}{16}\, N^2 \sqrt{\log_2(N / 2)}.$$

### Theorem 4 (Polynomial Upper Bound via 5-Hub Block Grouping and Exponential Convexity Gap)
For every integer $d \ge 2$, there exists a nonseparable continuous function $f_d : \mathbb{R}^d \to \mathbb{R}$ computed by a comparison tree $T_d$ on $\mathbb{R}^d$ with
$$L(T_d) \le 48\, d^{\log_{10} 320} < 48\, d^{2.5052}.$$
Hence, combining Theorems 1, 2, and 4:
1. For every integer $d \ge 2$,
   $$\frac{1}{8}\, d \cdot (\log_2 d)^{1/4} \cdot 2^{\,\frac{1}{2}\sqrt{\log_2 d}} \le \lambda(d) \le 48\, d^{\log_{10} 320}.$$
2. There is an exponential separation between convex/concave and general nonseparable continuous comparison trees: $\lambda_{\mathrm{conv}}(d) = \lambda_{\mathrm{conc}}(d) = 2^{d - 1}$ while $\lambda(d) \le 48\, d^{\log_{10} 320}$ for all $d \ge 2$.
