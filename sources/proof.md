# Complete Proof of Theorems 1–4

Throughout, $d \ge 2$ is an integer, $[d] = \{1, \dots, d\}$, $e_1, \dots, e_d$ is the standard basis of $\mathbb{R}^d$, and $\mathbf{1}_S \in \{0, 1\}^d$ denotes the indicator vector of $S \subseteq [d]$. For a permutation $\pi \in S_d$, let
$$C_\pi := \{x \in \mathbb{R}^d : x_{\pi(1)} < x_{\pi(2)} < \dots < x_{\pi(d)}\}$$
be the corresponding open Weyl chamber of the braid arrangement $\mathcal{B}_d = \{H_{ij} : 1 \le i < j \le d\}$, where $H_{ij} := \{x \in \mathbb{R}^d : x_i = x_j\}$. A point $x \in \mathbb{R}^d$ is *generic* if its coordinates are pairwise distinct, i.e., $x \in \bigcup_{\pi \in S_d} C_\pi$.

---

## 1. Structural Preliminaries: Pruning, Lovász Extensions, and Kinks

### Lemma 1.1 (Chamber Pruning and Boundary Continuity)
Let $T$ be a comparison tree on $\mathbb{R}^d$ ($d \ge 2$).
1. Each open Weyl chamber $C_\pi$ ($\pi \in S_d$) is routed to a single leaf $\ell(\pi)$ of $T$.
2. Suppose every leaf $\ell$ of $T$ is reached by at least one open Weyl chamber, and let $f : \mathbb{R}^d \to \mathbb{R}$ be a continuous function such that $f_T(x) = f(x)$ for every generic $x \in \mathbb{R}^d$. Then $f_T(x) = f(x)$ for every $x \in \mathbb{R}^d$ (in particular, $T$ is continuous).
3. If $T$ is a continuous comparison tree computing $f = f_T$, then $T$ can be pruned to a continuous comparison tree $T'$ with $L(T') \le L(T)$, using a subset of the internal nodes of $T$, such that every leaf of $T'$ is reached by at least one open Weyl chamber and $f_{T'} = f$ everywhere on $\mathbb{R}^d$. Moreover, replacing any subset of strict tests $<$ with $\le$ in $T'$ yields a tree computing the same continuous function $f$.

*Proof.*
(1) Every internal test $x_i < x_j$ has constant truth value on $C_\pi$, so all points of $C_\pi$ follow the same root-to-leaf path.

(2) Let $\ell$ be any leaf of $T$, and let $R_\ell := \{x \in \mathbb{R}^d : \ell(x) = \ell\}$. Along the root-to-$\ell$ path, each left edge imposes $x_a < x_b$ and each right edge imposes $x_a \ge x_b$. Define the open convex cone
$$U_\ell := \{z \in \mathbb{R}^d : z_a < z_b \text{ for all left edges } (a, b),\; z_a > z_b \text{ for all right edges } (a, b)\}.$$
Clearly $U_\ell \subseteq R_\ell$. Since some open chamber $C_\pi$ is routed to $\ell$, every $y \in C_\pi$ has distinct coordinates satisfying all path inequalities, so $y \in U_\ell$ and $U_\ell \ne \emptyset$. Fix any $x \in R_\ell$ and $y \in U_\ell$. For every $\varepsilon \in (0, 1)$, set $x_\varepsilon := (1 - \varepsilon) x + \varepsilon y$. For every left edge $(a, b)$, $x_a < x_b$ and $y_a < y_b$ give $(x_\varepsilon)_a < (x_\varepsilon)_b$; for every right edge $(a, b)$, $x_a \ge x_b$ and $y_a > y_b$ give $(x_\varepsilon)_a > (x_\varepsilon)_b$. Thus $x_\varepsilon \in U_\ell$ for all $\varepsilon \in (0, 1)$, and $x_\varepsilon \to x$ as $\varepsilon \to 0^+$. Because $U_\ell$ is open and $\bigcup_\pi C_\pi$ is dense in $\mathbb{R}^d$, $U_\ell \cap \bigcup_\pi C_\pi$ is dense in $U_\ell$. The continuous functions $A_\ell$ and $f$ agree on $U_\ell \cap \bigcup_\pi C_\pi$, hence on $U_\ell$. Letting $\varepsilon \to 0^+$ yields $f_T(x) = A_\ell(x) = \lim_{\varepsilon \to 0^+} A_\ell(x_\varepsilon) = \lim_{\varepsilon \to 0^+} f(x_\varepsilon) = f(x)$.

(3) Repeatedly replace any internal node one of whose child subtrees is reached by no open chamber $C_\pi$ by its other child subtree. Each step strictly decreases the leaf count, retains a subset of the original internal nodes, and leaves $\ell(\pi)$ unchanged for all $\pi \in S_d$. At termination we obtain $T'$ with $L(T') \le L(T)$ whose leaves are all reached by open chambers and satisfying $f_{T'} = f$ on $\bigcup_\pi C_\pi$. By (2), $f_{T'} = f$ everywhere on $\mathbb{R}^d$. Replacing any $<$ by $\le$ preserves the open cones $U_\ell$ and therefore preserves $f_{T'} = f$ everywhere. $\blacksquare$

### Lemma 1.2 (Lovász Extension Representation)
Let $f : \mathbb{R}^d \to \mathbb{R}$ be continuous and affine on every open Weyl chamber $C_\pi$ ($\pi \in S_d$), with $f(x) = \langle w_\pi, x \rangle + b_\pi$ on $C_\pi$. Assume $f(0) = 0$ (achieved without loss of generality by subtracting $f(0)$, which preserves continuity, convexity/concavity, separability, additive block count, and leaf count). Set $F(S) := f(\mathbf{1}_S)$ for $S \subseteq [d]$. Then:
1. $b_\pi = 0$ for every $\pi \in S_d$, so $f$ is linear on every $\overline{C_\pi}$.
2. For every $\pi \in S_d$ and every $k \in [d]$, writing $S_k(\pi) := \{\pi(k), \dots, \pi(d)\}$ and $S_{d+1}(\pi) := \emptyset$,
   $$(w_\pi)_{\pi(k)} = F\big(S_k(\pi)\big) - F\big(S_{k+1}(\pi)\big).$$
   Equivalently, for every generic $x \in \mathbb{R}^d$ and every $i \in [d]$, letting $U := \{j \in [d] : x_j > x_i\}$,
   $$\frac{\partial f}{\partial x_i}(x) = F(U \cup \{i\}) - F(U).$$
3. $f$ is uniquely determined on $\mathbb{R}^d$ by $F$; conversely, any $F : 2^{[d]} \to \mathbb{R}$ with $F(\emptyset) = 0$ extends uniquely to a continuous function $\hat{F} : \mathbb{R}^d \to \mathbb{R}$ linear on every $C_\pi$ (the Lovász extension of $F$).

*Proof.*
For $x \in C_\pi$ and $t > 0$, $tx \in C_\pi$, so $b_\pi = \lim_{t \to 0^+} f(tx) = f(0) = 0$. By continuity, $f(z) = \langle w_\pi, z \rangle$ for all $z \in \overline{C_\pi}$. Since $\mathbf{1}_{S_k(\pi)} \in \overline{C_\pi}$, $F(S_k(\pi)) = \sum_{r=k}^d (w_\pi)_{\pi(r)}$, and subtracting $F(S_{k+1}(\pi))$ yields $(w_\pi)_{\pi(k)} = F(S_k(\pi)) - F(S_{k+1}(\pi))$. Density of $\bigcup_\pi C_\pi$ shows $F$ uniquely determines $f$. Conversely, defining $\hat{F}(x) := x_{\pi(1)} F(S_1(\pi)) + \sum_{k=2}^d (x_{\pi(k)} - x_{\pi(k-1)}) F(S_k(\pi))$ on $\overline{C_\pi}$ agrees on overlaps (terms where adjacent coordinates tie vanish) and yields the unique continuous extension. $\blacksquare$

### Lemma 1.3 (Kinks, Interaction Graph, Additive Block Count, and Forced Comparisons)
Let $f : \mathbb{R}^d \to \mathbb{R}$ ($d \ge 2$) be continuous and affine on every open Weyl chamber $C_\pi$, with $f(0) = 0$ and $F(S) = f(\mathbf{1}_S)$. Recall $K_{ij}^f(S) = F(S \cup \{i\}) + F(S \cup \{j\}) - F(S) - F(S \cup \{i, j\})$ and $G_f = ([d], E(G_f))$.
1. **(Adjacent-chamber gradient jump)** Let $\pi_1, \pi_2 \in S_d$ differ by swapping adjacent coordinates $i$ and $j$, with $x_i < x_j$ on $C_{\pi_1}$, $x_j < x_i$ on $C_{\pi_2}$, and $S := \{k \in [d] \setminus \{i, j\} : x_k > x_i, x_j \text{ on } C_{\pi_1}\}$. Then
   $$w_{\pi_2} - w_{\pi_1} = K_{ij}^f(S)\,(e_i - e_j).$$
2. **(Three-variable kink identity)** For any three distinct coordinates $i, j, k \in [d]$ and any $S \subseteq [d] \setminus \{i, j, k\}$,
   $$K_{ij}^f(S) - K_{ij}^f(S \cup \{k\}) = K_{ik}^f(S) - K_{ik}^f(S \cup \{j\}) = K_{jk}^f(S) - K_{jk}^f(S \cup \{i\}).$$
3. **(Additive block count equals component count)** $c(f) = c(G_f)$. In particular, $f$ is nonseparable if and only if $G_f$ is connected.
4. **(Forced comparisons)** If $T$ is a continuous comparison tree computing $f$ and $\{i, j\} \in E(G_f)$, then $T$ has at least one internal node testing $\{i, j\}$ (labeled $(i, j)$ or $(j, i)$). In particular, $L(T) \ge |E(G_f)| + 1$, so $\lambda(d) \ge d$ for every $d \ge 2$.
5. **(Slope locality)** For each $y \in [d]$, let $N_f(y) := \{j \in [d] \setminus \{y\} : \{y, j\} \in E(G_f)\}$. The marginal slope $g_y(U) := F(U \cup \{y\}) - F(U)$ ($U \subseteq [d] \setminus \{y\}$) satisfies
   $$g_y(U) = g_y\big(U \cap N_f(y)\big) \qquad \text{for all } U \subseteq [d] \setminus \{y\}.$$

*Proof.*
(1) By Lemma 1.2(2), for $k \notin \{i, j\}$ the upper set above $k$ is identical in $\pi_1$ and $\pi_2$, so $(w_{\pi_2})_k = (w_{\pi_1})_k$. Meanwhile $(w_{\pi_2})_i - (w_{\pi_1})_i = [F(S \cup \{i\}) - F(S)] - [F(S \cup \{i, j\}) - F(S \cup \{j\})] = K_{ij}^f(S)$ and $(w_{\pi_2})_j - (w_{\pi_1})_j = [F(S \cup \{i, j\}) - F(S \cup \{i\})] - [F(S \cup \{j\}) - F(S)] = -K_{ij}^f(S)$.

(2) Expanding $K_{ij}^f(S) - K_{ij}^f(S \cup \{k\})$ directly gives the symmetric alternating sum
$$F(S \cup \{i\}) + F(S \cup \{j\}) + F(S \cup \{k\}) - F(S) - F(S \cup \{i, j\}) - F(S \cup \{i, k\}) - F(S \cup \{j, k\}) + F(S \cup \{i, j, k\}),$$
which is invariant under all permutations of $\{i, j, k\}$.

(3) Suppose $f(x) = \sum_{r=1}^c f_r(x_{A_r})$ for a partition $[d] = A_1 \sqcup \dots \sqcup A_c$ into nonempty blocks. Shifting each $f_r$ by $-f_r(0)$ preserves $f(0) = 0$ and gives $F(S) = \sum_{r=1}^c F(S \cap A_r)$ for all $S \subseteq [d]$. Hence for any $i \in A_r, j \in A_s$ with $r \ne s$ and any $S \subseteq [d] \setminus \{i, j\}$, the four terms in $K_{ij}^f(S)$ cancel pairwise, so $\{i, j\} \notin E(G_f)$. Thus every connected component of $G_f$ lies inside a single block $A_r$, giving $c \le c(G_f)$ and hence $c(f) \le c(G_f)$.

Conversely, let $A_1, \dots, A_c$ ($c = c(G_f)$) be the vertex sets of the connected components of $G_f$. For any $S \subseteq [d]$, any $r \in [c]$, and any $i \in A_r \setminus S$, adding elements of $[d] \setminus A_r$ one at a time to $S \cap A_r$ never changes $F(\cdot \cup \{i\}) - F(\cdot)$ because $K_{ij}^f(\cdot) = 0$ for every $j \notin A_r$. Summing over the elements of $S \cap A_1, \dots, S \cap A_c$ sequentially gives $F(S) = \sum_{r=1}^c F(S \cap A_r)$ for all $S \subseteq [d]$. Let $f_r : \mathbb{R}^{A_r} \to \mathbb{R}$ be the Lovász extension of $F|_{2^{A_r}}$. Then $\tilde{f}(x) := \sum_{r=1}^c f_r(x_{A_r})$ is continuous, linear on every $C_\pi$, and satisfies $\tilde{f}(\mathbf{1}_S) = \sum_{r=1}^c F(S \cap A_r) = F(S) = f(\mathbf{1}_S)$ for all $S \subseteq [d]$. By Lemma 1.2(3), $f = \tilde{f}$ everywhere on $\mathbb{R}^d$, so $c(f) \ge c(G_f)$. Therefore $c(f) = c(G_f)$.

(4) If $K_{ij}^f(S) \ne 0$, pick adjacent chambers $C_{\pi_1}, C_{\pi_2}$ as in (1). Since $w_{\pi_1} \ne w_{\pi_2}$, $T$ routes $C_{\pi_1}$ and $C_{\pi_2}$ to distinct leaves. At their lowest common ancestor $v$ in $T$, the comparison at $v$ must evaluate differently on $C_{\pi_1}$ and $C_{\pi_2}$; the only pair whose relative order differs between $\pi_1$ and $\pi_2$ is $\{i, j\}$, so $v$ tests $\{i, j\}$. Distinct edges of $G_f$ require distinct internal nodes, so $L(T) - 1 \ge |E(G_f)|$. When $f$ is nonseparable, $G_f$ is connected on $d$ vertices, so $|E(G_f)| \ge d - 1$ and $L(T) \ge d$.

(5) For any $k \notin N_f(y) \cup \{y\}$ and $W \subseteq [d] \setminus \{y, k\}$, $g_y(W) - g_y(W \cup \{k\}) = K_{yk}^f(W) = 0$. Removing elements of $U \setminus N_f(y)$ one by one yields $g_y(U) = g_y(U \cap N_f(y))$. $\blacksquare$

---

## 2. Proof of Theorem 1 (Super-Polylogarithmic Lower Bound)

We combine two mechanisms: (i) the independent-set Shannon entropy bound (which alone yields $\lambda(d) \ge \frac{1}{8} d \log_2 d$ for $d \ge 256$), and (ii) a new **minimal-set disjoint leaf-separation bound** (Lemma 2.4) that extracts exponentially many pairwise disjoint leaves from any coordinate whose marginal slope is constant on proper subsets of a minimal non-baseline set $S_y$.

### Lemma 2.1 (Elementary Inequalities)
1. For all $v \in [0, 1]$, the binary entropy $h_2(v) := -v \log_2 v - (1 - v)\log_2(1 - v)$ (with $0 \log_2 0 := 0$) satisfies $h_2(v) \ge 4v(1 - v)$.
2. For every integer $m \ge 1$, $\binom{m}{\lfloor m/2 \rfloor} \le \frac{2^m}{\sqrt{m + 1}}$ and $\binom{m}{\lfloor m/2 \rfloor} \le 2^{m - 1}$ (with $\frac{2^m}{\sqrt{m + 1}} \le 2^{m - 1}$ for all $m \ge 3$).
3. For every real $\Delta \ge 1$ and every integer $k \in \{1, \dots, \lfloor \Delta \rfloor\}$, $\binom{\lfloor \Delta \rfloor}{k} \le \left(\frac{e \Delta}{k}\right)^k$, and the real function $x \mapsto \left(\frac{e \Delta}{x}\right)^x$ is strictly increasing on $(0, \Delta]$.

*Proof.*
(1) Let $\psi(v) := h_2(v) - 4v(1 - v)$. By symmetry $\psi(v) = \psi(1 - v)$ and $\psi(0) = \psi(1/2) = 0$, it suffices to treat $v \in (0, 1/2)$. We have $\psi'(v) = \log_2\frac{1 - v}{v} - 4(1 - 2v)$ and $\psi''(v) = 8 - \frac{1}{(\ln 2)\, v(1 - v)}$. On $(0, 1/2)$, $v(1 - v)$ increases strictly from $0$ to $1/4$ while $\frac{1}{8 \ln 2} \in (0, 1/4)$, so $\psi''$ changes sign once from negative on $(0, v_0)$ to positive on $(v_0, 1/2)$. Hence $\psi'$ decreases strictly on $(0, v_0)$ from $+\infty$ and increases strictly on $(v_0, 1/2)$ to $\psi'(1/2) = 0$, so $\psi'$ has a unique zero $v_1 \in (0, v_0)$ where $\psi$ attains a positive maximum. Thus $\psi \ge 0$ on $[0, 1]$.

(2) First we prove $\binom{2k}{k} \le \frac{4^k}{\sqrt{2k + 1}}$ for all integers $k \ge 1$ by induction on $k$. At $k = 1$, $\binom{2}{1} = 2 \le 4 / \sqrt{3}$. For $k \ge 1$,
$$\frac{\binom{2k + 2}{k + 1}}{\binom{2k}{k}} = \frac{4(2k + 1)}{2k + 2} \le 4\sqrt{\frac{2k + 1}{2k + 3}},$$
since $(2k + 1)(2k + 3) = 4k^2 + 8k + 3 < 4k^2 + 8k + 4 = (2k + 2)^2$. This completes the induction for even $m = 2k$. For odd $m = 2k - 1$ ($k \ge 1$), $\binom{2k - 1}{k - 1} = \frac{1}{2}\binom{2k}{k} \le \frac{2^{2k - 1}}{\sqrt{2k + 1}} < \frac{2^m}{\sqrt{m + 1}}$. For the second bound $\binom{m}{\lfloor m/2 \rfloor} \le 2^{m - 1}$, when $m \ge 3$ we have $\sqrt{m + 1} \ge 2$ and hence $\binom{m}{\lfloor m/2 \rfloor} \le \frac{2^m}{\sqrt{m + 1}} \le 2^{m - 1}$, while for $m = 1, 2$ direct evaluation gives $\binom{1}{0} = 1 = 2^0$ and $\binom{2}{1} = 2 = 2^1$.

(3) Write $n := \lfloor \Delta \rfloor \ge k$. Since $e^k = \sum_{j=0}^\infty \frac{k^j}{j!} > \frac{k^k}{k!}$, we have $\frac{1}{k!} < \left(\frac{e}{k}\right)^k$, so $\binom{n}{k} \le \frac{n^k}{k!} < \left(\frac{e n}{k}\right)^k \le \left(\frac{e \Delta}{k}\right)^k$. For $x \in (0, \Delta]$, $\frac{d}{dx}\big[x \ln(e \Delta / x)\big] = \ln(\Delta / x) \ge 0$ with strict inequality on $(0, \Delta)$, so $x \mapsto (e \Delta / x)^x$ is strictly increasing on $(0, \Delta]$. $\blacksquare$

### Lemma 2.2 (Entropy Lower Bound on Independent Sets of the Comparison Graph)
Let $T$ be a pruned continuous comparison tree on $\mathbb{R}^d$ ($d \ge 2$) with $L = L(T)$ leaves computing a nonseparable function $f$ normalized to $f(0) = 0$. Let $H_T = ([d], E(H_T))$ be the simple graph whose edges are the pairs $\{i, j\}$ tested at some internal node of $T$, and for each $y \in [d]$ let $t_y := |N_f(y)| \ge 1$. For any independent set $Y$ of $H_T$, write $g_y(U) := F(U \cup \{y\}) - F(U)$ for $U \subseteq N_f(y)$, and let $p_y$ denote the probability that $g_y$ is nonconstant along the maximal chain $\emptyset = A_{t_y} \subset A_{t_y - 1} \subset \dots \subset A_0 = N_f(y)$ formed by the upper segments of a uniformly random ordering of $N_f(y)$. Then
$$\log_2 L \ge \sum_{y \in Y} \frac{4 t_y}{(t_y + 1)(t_y + 2)}\, p_y \ge \sum_{y \in Y} \frac{p_y}{t_y + 1}.$$
Moreover:
1. If $g_y(\emptyset) \ne g_y(N_f(y))$, then $p_y = 1$.
2. If $g_y(S) \ne g_y(\emptyset)$ for some subset $S \subseteq N_f(y)$, then $p_y \ge \frac{1}{\binom{t_y}{|S|}} \ge \frac{1}{\binom{t_y}{\lfloor t_y / 2 \rfloor}}$.

*Proof.*
If $Y = \emptyset$, the right-hand sums are empty ($0$) and the desired inequality reduces to $\log_2 L \ge 0$, which holds trivially since $L \ge 1$. Assume henceforth that $Y \ne \emptyset$. Let $X := [d] \setminus Y$. By Lemma 1.3(4), $E(G_f) \subseteq E(H_T)$, so $N_f(y) \subseteq X$ for all $y \in Y$. Because $G_f$ is connected and $d \ge 2$, $t_y \ge 1$ for all $y \in Y$.

Draw $x = (x_1, \dots, x_d)$ uniformly at random from $[0, 1]^d$, and let $\ell(x)$ be the leaf of $T$ reached by $x$. Condition on $x_X = (x_j)_{j \in X}$; almost surely all coordinates of $x_X$ lie in $(0, 1)$ and are pairwise distinct. Fix such a realization of $x_X$.

For each $y \in Y$, sort $\{x_j : j \in N_f(y)\}$ as $0 =: x_{j_0} < x_{j_1} < \dots < x_{j_{t_y}} < x_{j_{t_y + 1}} := 1$, and set $A_r := \{j_{r+1}, \dots, j_{t_y}\}$ for $0 \le r \le t_y$. By Lemmas 1.2(2) and 1.3(5), for every generic $x$ with $x_{j_r} < x_y < x_{j_{r+1}}$, we have $\frac{\partial f}{\partial x_y}(x) = g_y(A_r)$, independently of $x_{Y \setminus \{y\}}$. Let $E_y(x_X)$ be the event that $g_y$ is not constant on $\{A_0, \dots, A_{t_y}\}$ (so $\Pr(E_y(x_X)) = p_y$). On $E_y(x_X)$, define
$$k_y(x_X) := \min\{r \in [t_y] : g_y(A_{r - 1}) \ne g_y(A_r)\}, \qquad v_y(x_X) := x_{j_{k_y(x_X)}} \in (0, 1), \qquad Z_y := \mathbf{1}[x_y > v_y(x_X)],$$
and off $E_y(x_X)$ set $v_y(x_X) := 0$ and $Z_y := 0$ (so $h_2(v_y(x_X)) = 0$ off $E_y(x_X)$). Put $Z := (Z_y)_{y \in Y}$.

We claim that conditioned on $x_X$, $Z$ is almost surely determined by $\ell(x)$. Because $Y$ is an independent set of $H_T$, no internal node compares two coordinates in $Y$: every internal test compares either two coordinates of $X$ (fixed by $x_X$) or one coordinate $y \in Y$ against one coordinate of $X$. Therefore each nonempty slice $R_\ell(x_X) := \{x_Y \in [0, 1]^Y : (x_X, x_Y) \in R_\ell\}$ is a Cartesian product of intervals $\prod_{y \in Y} I_{\ell, y}(x_X)$ (if some $X$-only test along the root-to-$\ell$ path fails at $x_X$, then $R_\ell(x_X) = \emptyset$). The finitely many slices of $|Y|$-dimensional Lebesgue measure $0$ and the null set $\{x_y = v_y(x_X) \text{ for some } y \in Y \text{ with } E_y(x_X) \text{ holding}\}$ have conditional probability $0$. If $\mathrm{Leb}_Y(R_\ell(x_X)) > 0$, then $R_\ell(x_X)$ is nonempty and every $I_{\ell, y}(x_X)$ has nonempty interior; if $E_y(x_X)$ holds and $v_y(x_X) \in \mathrm{int}(I_{\ell, y}(x_X))$, choosing generic $u_{y'} \in \mathrm{int}(I_{\ell, y'}(x_X))$ for $y' \in Y \setminus \{y\}$ and varying $u \in (v_y - \varepsilon, v_y + \varepsilon) \subseteq \mathrm{int}(I_{\ell, y}(x_X))$ (with $\varepsilon > 0$ smaller than the distance from $v_y$ to all other coordinates) stays inside $R_\ell$, where $f = A_\ell$ has constant partial derivative in $x_y$, contradicting $g_y(A_{k_y - 1}) \ne g_y(A_{k_y})$. Hence, for every $y \in Y$ on which $E_y(x_X)$ holds, $I_{\ell, y}(x_X)$ lies wholly in $[0, v_y(x_X)]$ or wholly in $[v_y(x_X), 1]$, determining $Z_y$ almost surely from $\ell(x)$ and $x_X$; while if $E_y(x_X)$ fails, $Z_y = 0$ deterministically.

By concavity of $t \mapsto -t \log_2 t$ and conditional independence of $(x_y)_{y \in Y}$ given $x_X$ (with $H(Z_y \mid x_X) = h_2(v_y(x_X))$ on $E_y(x_X)$ and $H(Z_y \mid x_X) = 0 = h_2(v_y(x_X))$ off $E_y(x_X)$),
$$\log_2 L \ge H(\ell(x)) \ge \mathbb{E}_{x_X}[H(\ell(x) \mid x_X)] \ge \mathbb{E}_{x_X}[H(Z \mid x_X)] = \sum_{y \in Y} \mathbb{E}_{x_X}\Big[\mathbf{1}_{E_y(x_X)}\, h_2\big(v_y(x_X)\big)\Big].$$
Fix $y \in Y$ and write $t := t_y \ge 1$. For the $t$ i.i.d.\ $\mathrm{Unif}(0, 1)$ variables $\{x_j : j \in N_f(y)\}$, their relative ordering $\sigma_y$ is independent of their order statistics $U_{(1)} < \dots < U_{(t)}$, and $E_y(x_X)$ and $k_y(x_X)$ depend only on $\sigma_y$. Conditioned on $\sigma_y \in E_y$ with $k_y = k \in [t]$, we have $v_y = U_{(k)} \sim \mathrm{Beta}(k, t + 1 - k)$. By Lemma 2.1(1) and $\mathbb{E}[V(1 - V)] = \frac{ab}{(a+b)(a+b+1)}$ for $V \sim \mathrm{Beta}(a, b)$,
$$\mathbb{E}[h_2(U_{(k)})] \ge \mathbb{E}[4 U_{(k)}(1 - U_{(k)})] = \frac{4k(t + 1 - k)}{(t + 1)(t + 2)} \ge \frac{4t}{(t + 1)(t + 2)} \ge \frac{1}{t + 1},$$
using $k(t + 1 - k) \ge t$ for $k \in [t]$ and $\frac{4t}{t + 2} \ge 1$ for $t \ge 1$. Taking expectation over $\sigma_y$ and summing over $y \in Y$ gives the displayed inequality. Finally, (1) holds because every maximal chain connects $\emptyset$ to $N_f(y)$, and (2) holds because $A_{t - |S|} = S$ occurs with probability $1/\binom{t}{|S|}$ under a uniform ordering of $N_f(y)$. $\blacksquare$

### Lemma 2.3 (Logarithmic Entropy Lower Bound for Intermediate $d$)
For every integer $d \ge 256$, $\lambda(d) \ge \frac{1}{8}\, d \log_2 d$.

*Proof.*
Let $T$ be a pruned continuous comparison tree on $\mathbb{R}^d$ computing a nonseparable function with $L = L(T)$ leaves. For each $y \in [d]$, let $d_y$ be the number of internal nodes of $T$ whose test involves $y$. Then $\sum_{y=1}^d d_y = 2(L - 1)$ (so $\bar{d} := \frac{1}{d}\sum_{y=1}^d d_y = \frac{2(L - 1)}{d}$) and $1 \le t_y \le \deg_{H_T}(y) \le d_y$.

Write $\Phi(t) := \frac{4t}{(t + 1)(t + 2)\binom{t}{\lfloor t / 2 \rfloor}}$ for integers $t \ge 1$. We verify $\Phi(t)$ is decreasing: for $t = 2m$, $\frac{\Phi(2m+1)}{\Phi(2m)} = \frac{(2m+1)(m+1)}{2m(2m+3)} < 1$; for $t = 2m - 1$, $\frac{\Phi(2m)}{\Phi(2m-1)} = \frac{m^2}{(2m-1)(m+1)} < 1$. Hence $\Phi(t_y) \ge \Phi(d_y)$. Select a random independent set $Y$ of $H_T$ by taking a uniformly random permutation of $[d]$ and placing $y \in Y$ iff $y$ precedes all its $H_T$-neighbors (Caro–Wei). Then $\Pr(y \in Y) = \frac{1}{\deg_{H_T}(y) + 1} \ge \frac{1}{d_y + 1}$. Taking the expectation of Lemma 2.2 over $Y$ (with $p_y \ge 1/\binom{t_y}{\lfloor t_y/2 \rfloor}$) gives
$$\log_2 L \ge \sum_{y=1}^{d} \frac{\Phi(d_y)}{d_y + 1}.$$
Define $q(x) := \frac{8}{3(x + 1)^2 2^x}$ on $[1, \infty)$. For every integer $t \ge 1$, $\frac{t}{t + 2} \ge \frac{1}{3}$ and $\binom{t}{\lfloor t / 2 \rfloor} \le 2^{t - 1}$ (Lemma 2.1(2)), so $\frac{\Phi(t)}{t + 1} \ge q(t)$. Moreover, $(\ln q)''(x) = \frac{2}{(x + 1)^2} > 0$, so $q$ is strictly convex on $[1, \infty)$. By Jensen's inequality,
$$\log_2 L \ge \sum_{y=1}^{d} q(d_y) \ge d \cdot q(\bar{d}) = \frac{8 d}{3(\bar{d} + 1)^2 2^{\bar{d}}}. \tag{$\star$}$$
If $d = 256$, $\lambda(256) \ge 256 = \frac{1}{8} \cdot 256 \log_2 256$ by Lemma 1.3(4). Now let $d > 256$, set $n := \log_2 d > 8$, and suppose for contradiction that $L < \frac{1}{8} d n$. Then $\bar{d} = \frac{2(L - 1)}{d} < \frac{n}{4}$ and $L < d^2$, so $\log_2 L < 2n$. Substituting into ($\star$) gives
$$2n > \frac{8 \cdot 2^n}{3(\frac{n}{4} + 1)^2 2^{n/4}}, \qquad \text{i.e.,} \qquad \frac{3}{4}\, n\!\left(\frac{n}{4} + 1\right)^2 > 2^{3n/4}.$$
Let $\eta(n) := \frac{3n}{4}\ln 2 - \ln\!\big(\frac{3}{4} n (\frac{n}{4} + 1)^2\big)$. At $n = 8$, $2^{3n/4} = 64 > 54 = \frac{3}{4}\cdot 8 \cdot 3^2$, so $\eta(8) > 0$. For all $n \ge 8$,
$$\eta'(n) = \frac{3}{4}\ln 2 - \frac{1}{n} - \frac{2}{n + 4} \ge \frac{3}{4}\ln 2 - \frac{1}{8} - \frac{1}{6} > 0.519 - 0.292 > 0,$$
so $\eta(n) > 0$ for all $n > 8$, a contradiction. $\blacksquare$

### Lemma 2.4 (Minimal-Set Disjoint Leaf Separation)
Let $T$ be a pruned continuous comparison tree on $\mathbb{R}^d$ ($d \ge 2$) computing a nonseparable function $f$ normalized to $f(0) = 0$. Let $Y$ be an independent set of $H_T$, write $X := [d] \setminus Y$, and define
$$Y_2 := \{y \in Y : g_y(\emptyset) = g_y(N_f(y))\}.$$
For each $y \in Y_2$, let $c_y := g_y(\emptyset) = g_y(N_f(y))$, let $S_y \subseteq N_f(y)$ be an inclusion-minimal subset satisfying $g_y(S_y) \ne c_y$, and set $a_y := |S_y| \in \{1, \dots, |N_f(y)| - 1\}$. Then there exist pairwise disjoint subsets of leaves $\{\mathcal{L}_y^-, \mathcal{L}_y^+ : y \in Y_2\}$ of $T$ such that for every $y \in Y_2$,
$$|\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+| \ge 2^{a_y - 1}, \qquad \text{and hence} \qquad |\mathcal{L}_y^-| + |\mathcal{L}_y^+| \ge 2^{(a_y + 1)/2}.$$
In particular,
$$L(T) \ge \sum_{y \in Y_2} 2^{(a_y + 1)/2}.$$

*Proof.*
For every $y \in Y_2$, since $N_f(y) \ne \emptyset$, $g_y$ is not constant on $2^{N_f(y)}$, so an inclusion-minimal subset $S_y \subseteq N_f(y)$ with $g_y(S_y) \ne c_y$ exists; since $g_y(\emptyset) = g_y(N_f(y)) = c_y$, we have $1 \le a_y = |S_y| \le |N_f(y)| - 1$. Put $\kappa_y := c_y - g_y(S_y) \ne 0$. By minimality of $S_y$,
$$g_y(W) = c_y \quad \text{for every proper subset } W \subsetneq S_y, \qquad g_y(S_y) = c_y - \kappa_y. \tag{1}$$

Fix distinct real constants $\alpha_j \in (-2, -1)$ for all $j \in X$ and distinct real constants $\beta_{y'} \in (-1001, -1000)$ for all $y' \in Y$. For each $y \in Y_2$, define two sets of generic points in $\mathbb{R}^d$:
- $W_y^-$ consists of all generic points $x \in \mathbb{R}^d$ with $x_i \in (1, 2)$ for $i \in S_y$, $x_j = \alpha_j$ for $j \in X \setminus S_y$, $x_{y'} = \beta_{y'}$ for $y' \in Y \setminus \{y\}$, and $x_y = 0.5$;
- $W_y^+$ consists of all generic points $x \in \mathbb{R}^d$ with the same coordinates except $x_y = 2.5$.

Let $\mathcal{L}_y^- := \{\ell(x) : x \in W_y^-\}$ and $\mathcal{L}_y^+ := \{\ell(x) : x \in W_y^+\}$ be the corresponding sets of leaves of $T$.

**Step 1: Product lower bound $|\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+| \ge 2^{a_y - 1}$.**
Fix $y \in Y_2$. If $a_y = 1$, let $S_y = \{i\}$; choosing any $x_i \in (1, 2)$ yields generic points in both $W_y^-$ and $W_y^+$ (since all constants $\alpha_j \in (-2, -1)$, $\beta_{y'} \in (-1001, -1000)$, $x_y \in \{0.5, 2.5\}$, and $x_i \in (1, 2)$ are pairwise distinct), so $|\mathcal{L}_y^-| \ge 1$ and $|\mathcal{L}_y^+| \ge 1$, giving $|\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+| \ge 1 = 2^{a_y - 1}$ directly. Assume henceforth that $a_y \ge 2$. For any generic $x_{S_y} \in (1, 2)^{S_y}$ and any $t \in (0, 3) \setminus \{x_i : i \in S_y\}$, let $p(x_{S_y}, t) \in \mathbb{R}^d$ be the point with $S_y$-coordinates $x_{S_y}$, coordinate $y$ equal to $t$, and remaining coordinates $\alpha_j$ ($j \in X \setminus S_y$) and $\beta_{y'}$ ($y' \in Y \setminus \{y\}$). Since every $\alpha_j < -1 < 0 < t$ and every $\beta_{y'} < -1000 < 0 < t$, the set of coordinates strictly exceeding $t$ in $p(x_{S_y}, t)$ is $\{i \in S_y : x_i > t\} \subseteq S_y \subseteq N_f(y)$. By Lemmas 1.2(2), 1.3(5), and (1),
$$\frac{\partial f}{\partial x_y}\big(p(x_{S_y}, t)\big) = \begin{cases} c_y - \kappa_y & \text{if } t < \min_{i \in S_y} x_i, \\ c_y & \text{if } t > \min_{i \in S_y} x_i. \end{cases}$$
Because $t \mapsto f(p(x_{S_y}, t))$ is continuous and piecewise affine on $[0.5, 2.5]$ with $0.5 < 1 < \min_{i \in S_y} x_i \le \max_{i \in S_y} x_i < 2 < 2.5$, integrating from $t = 0.5$ to $t = 2.5$ gives
$$f(p(x_{S_y}, 2.5)) - f(p(x_{S_y}, 0.5)) = (c_y - \kappa_y)\!\left(\min_{i \in S_y} x_i - 0.5\right) + c_y\!\left(2.5 - \min_{i \in S_y} x_i\right) = 2 c_y + 0.5 \kappa_y - \kappa_y \min_{i \in S_y} x_i.$$
Thus, setting $h_-(x_{S_y}) := f(p(x_{S_y}, 0.5))$ and $h_+(x_{S_y}) := f(p(x_{S_y}, 2.5))$, we have
$$h_-(x_{S_y}) - h_+(x_{S_y}) = \kappa_y \min_{i \in S_y} x_i - (2 c_y + 0.5 \kappa_y) \qquad \text{for all generic } x_{S_y} \in (1, 2)^{S_y}. \tag{2}$$

Now, on $W_y^-$, every comparison of $T$ that is not between two coordinates in $S_y$ has a constant truth value independent of $x_{S_y} \in (1, 2)^{S_y}$ (since $\beta_{y'} < -1000 < \alpha_j < -1 < 0.5 < 1 < x_i$ for all $y' \in Y \setminus \{y\}$, $j \in X \setminus S_y$, $i \in S_y$). Replacing every such internal node by its fixed child and restricting each remaining leaf's affine function to $x_{S_y}$ (substituting the fixed constants for all coordinates outside $S_y$), then pruning unreachable leaves, yields a comparison tree $T_y^-$ on $\mathbb{R}^{S_y}$ with $L(T_y^-) \le |\mathcal{L}_y^-|$ leaves that computes $h_-$ on every generic $x_{S_y} \in (1, 2)^{S_y}$. By the same construction on $W_y^+$ (using $\beta_{y'} < \alpha_j < 1 < x_i < 2 < 2.5$), we obtain a comparison tree $T_y^+$ on $\mathbb{R}^{S_y}$ with $L(T_y^+) \le |\mathcal{L}_y^+|$ leaves computing $h_+$ on every generic $x_{S_y} \in (1, 2)^{S_y}$.

Form the product comparison tree $T_y^*$ on $\mathbb{R}^{S_y}$ by replacing each leaf $\ell_-$ of $T_y^-$ (carrying affine function $A_{\ell_-}$) with a copy of $T_y^+$ whose leaf $\ell_+$ carries $A_{\ell_-} - A_{\ell_+}$. Then $L(T_y^*) = L(T_y^-) \cdot L(T_y^+) \le |\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+|$. Prune $T_y^*$ to $\tilde{T}_y^*$ by removing every leaf not reached by any generic point of $(1, 2)^{S_y}$; note that $(1, 2)^{S_y}$ intersects every open Weyl chamber of $\mathbb{R}^{S_y}$, so every leaf of $\tilde{T}_y^*$ is reached by an open Weyl chamber of $\mathbb{R}^{S_y}$. By (2), on every generic $x_{S_y} \in (1, 2)^{S_y}$, $\tilde{T}_y^*$ computes $\kappa_y \min_{i \in S_y} x_i - (2 c_y + 0.5 \kappa_y)$.

For any leaf $\ell$ of $\tilde{T}_y^*$, let $G(\ell)$ be the undirected graph on $S_y$ whose edges are the pairs compared on the root-to-$\ell$ path in $\tilde{T}_y^*$. We claim $G(\ell)$ is connected. Otherwise, let $C_1$ be a connected component of $G(\ell)$ containing $i^* := \arg\min_{i \in S_y} x_i$ for some generic $x \in (1, 2)^{S_y}$ reaching $\ell$, and let $C_2 := S_y \setminus C_1 \ne \emptyset$. Rescaling $x$ linearly into a small ball around $1.5$ and then shifting all coordinates in $C_2$ downward below $x_{i^*}$ (keeping all coordinates in $(1, 2)$ and preserving all comparisons within $C_1$ and within $C_2$) produces a generic $x' \in (1, 2)^{S_y}$ that still satisfies every comparison along the path to $\ell$, hence reaches $\ell$, yet has $\arg\min_{i \in S_y} x'_i \in C_2 \ne \{i^*\}$. Since $\kappa_y \ne 0$, the gradient of $\kappa_y \min_{i \in S_y} x_i$ is $\kappa_y e_{i^*}$ at $x$ and $\kappa_y e_{j^*} \ne \kappa_y e_{i^*}$ at $x'$, contradicting that $\tilde{T}_y^*$ is affine on leaf $\ell$. Thus $G(\ell)$ is connected on $a_y$ vertices, so every leaf $\ell$ of $\tilde{T}_y^*$ has depth $h_\ell \ge a_y - 1$. By Kraft's equality $\sum_{\ell} 2^{-h_\ell} = 1$,
$$1 = \sum_{\ell \in \mathrm{leaves}(\tilde{T}_y^*)} 2^{-h_\ell} \le L(\tilde{T}_y^*) \cdot 2^{-(a_y - 1)} \implies |\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+| \ge L(\tilde{T}_y^*) \ge 2^{a_y - 1}.$$
Combining both cases ($a_y = 1$ and $a_y \ge 2$), $|\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+| \ge 2^{a_y - 1}$ holds for every $y \in Y_2$. By AM–GM, $|\mathcal{L}_y^-| + |\mathcal{L}_y^+| \ge 2\sqrt{|\mathcal{L}_y^-| \cdot |\mathcal{L}_y^+|} \ge 2 \cdot 2^{(a_y - 1)/2} = 2^{(a_y + 1)/2}$.

**Step 2: Pairwise disjointness of $\{\mathcal{L}_y^-, \mathcal{L}_y^+ : y \in Y_2\}$.**
- *$\mathcal{L}_y^- \cap \mathcal{L}_y^+ = \emptyset$ for every $y \in Y_2$:* On every leaf $\ell \in \mathcal{L}_y^-$, $(w_\ell)_y = g_y(S_y) = c_y - \kappa_y$; on every leaf $\ell \in \mathcal{L}_y^+$, $(w_\ell)_y = g_y(\emptyset) = c_y \ne c_y - \kappa_y$.
- *$\mathcal{L}_{y_1}^- \cap (\mathcal{L}_{y_2}^- \cup \mathcal{L}_{y_2}^+) = \emptyset$ for distinct $y_1, y_2 \in Y_2$:* On every leaf $\ell \in \mathcal{L}_{y_1}^-$, $(w_\ell)_{y_1} = c_{y_1} - \kappa_{y_1}$. On every point $q \in W_{y_2}^- \cup W_{y_2}^+$, we have $q_{y_1} = \beta_{y_1} \in (-1001, -1000)$, whereas every $j \in N_f(y_1) \subseteq X$ satisfies $q_j \in (-2, 2)$, so $q_j > q_{y_1}$ for all $j \in N_f(y_1)$. Hence the upper set of $y_1$ in $N_f(y_1)$ at $q$ is all of $N_f(y_1)$, giving $(w_{\ell(q)})_{y_1} = g_{y_1}(N_f(y_1)) = c_{y_1} \ne c_{y_1} - \kappa_{y_1}$.
- *$\mathcal{L}_{y_1}^+ \cap \mathcal{L}_{y_2}^+ = \emptyset$ for distinct $y_1, y_2 \in Y_2$:* Take any leaf $\ell \in \mathcal{L}_{y_1}^+$, reached by some point $p \in W_{y_1}^+$ (so $p_{y_1} = 2.5$). Let $p' \in W_{y_1}^-$ be obtained from $p$ by changing only coordinate $y_1$ from $2.5$ to $0.5$. Since $\ell(p') \in \mathcal{L}_{y_1}^-$ and $\mathcal{L}_{y_1}^- \cap \mathcal{L}_{y_1}^+ = \emptyset$, $p$ and $p'$ reach different leaves, so some internal node $v$ on the root-to-$\ell$ path evaluates differently at $p$ and $p'$. Because $p$ and $p'$ differ only in coordinate $y_1$, node $v$ must compare $y_1$ against a coordinate $k \in [d] \setminus \{y_1\}$ whose value lies strictly between $0.5$ and $2.5$ at $p$. In $p \in W_{y_1}^+$, every coordinate outside $S_{y_1} \cup \{y_1\}$ is $< -1$, so necessarily $k \in S_{y_1} \subseteq X$, and the root-to-$\ell$ path requires $x_{y_1} > x_k$ (or $x_{y_1} \ge x_k$) at $v$. Now take any point $q \in W_{y_2}^+$. Since $k \in X$, $q_k \in (-2, 2)$, whereas $q_{y_1} = \beta_{y_1} < -1000 < q_k$. Thus $q$ violates this path constraint at $v$ (and would take the opposite branch from $\ell$ if it reached $v$), so $q$ cannot reach $\ell$, i.e., $\ell(q) \ne \ell$.

Summing $|\mathcal{L}_y^-| + |\mathcal{L}_y^+|$ over all $y \in Y_2$ yields $L(T) \ge \sum_{y \in Y_2} 2^{(a_y + 1)/2}$. $\blacksquare$

### Completion of the Proof of Theorem 1
Let $d \ge 2$ be an integer, write $n := \log_2 d \ge 1$ and $s := \sqrt{n} \ge 1$, and define
$$F^*(s) := \frac{1}{8}\, s^{1/2}\, 2^{s/2} = \frac{1}{8}\, (\log_2 d)^{1/4}\, 2^{\,\frac{1}{2}\sqrt{\log_2 d}}.$$
We prove $\lambda(d) \ge d \cdot F^*(s)$ in three ranges of $s$.

**Range 1: $1 \le s \le 3$ ($2 \le d \le 512$).**
Since $F^*(s)$ is strictly increasing on $[1, \infty)$ and $F^*(3) = \frac{\sqrt{3} \cdot 2\sqrt{2}}{8} = \frac{\sqrt{6}}{4} < 1$, Lemma 1.3(4) gives $\lambda(d) \ge d > d \cdot F^*(s)$.

**Range 2: $3 \le s \le 9$ ($512 \le d \le 2^{81}$).**
Here $d \ge 512 > 256$, so Lemma 2.3 yields $\lambda(d) \ge \frac{1}{8}\, d n = \frac{1}{8}\, d s^2$. Thus it suffices to verify $s^2 \ge s^{1/2} 2^{s/2}$, equivalently $s^3 \ge 2^s$, for all $s \in [3, 9]$. Set $\varphi(s) := 3 \ln s - s \ln 2$. Then $\varphi''(s) = -3/s^2 < 0$, so $\varphi$ is strictly concave on $[3, 9]$. At the endpoints, $3^3 = 27 > 8 = 2^3$ and $9^3 = 729 > 512 = 2^9$, so $\varphi(3) > 0$ and $\varphi(9) > 0$. By concavity, $\varphi(s) > 0$ for all $s \in [3, 9]$, giving $\lambda(d) \ge \frac{1}{8} d s^2 > d \cdot F^*(s)$.

**Range 3: $s > 9$ ($d > 2^{81}$).**
Let $T$ be a pruned continuous comparison tree on $\mathbb{R}^d$ computing a nonseparable function $f$ (normalized to $f(0) = 0$) with $L = L(T)$ leaves, and suppose for contradiction that
$$L < d \cdot F^*(s) = \frac{1}{8}\, d\, s^{1/2}\, 2^{s/2}.$$
Set $\Delta := \lfloor 4 F^*(s) \rfloor = \lfloor \frac{1}{2} s^{1/2} 2^{s/2} \rfloor$. Since $s > 9$, we have $4 F^*(s) > \frac{1}{2}\cdot 3 \cdot 2^{4.5} = 24\sqrt{2} > 33.94$, so $\Delta \ge 33$, $\Delta + 1 > 4 F^*(s)$, and
$$\Delta + 1 \le \frac{34}{33}\Delta \le \frac{34}{33}\cdot \frac{1}{2} s^{1/2} 2^{s/2} = \frac{17}{33}\, s^{1/2} 2^{s/2}. \tag{3}$$

Let $d_y$ be the number of internal nodes of $T$ mentioning $y \in [d]$. Since $\sum_{y=1}^d d_y = 2(L - 1) < 2 d F^*(s)$, the number of coordinates $y$ with $d_y \ge \Delta + 1$ is strictly less than $\frac{2 d F^*(s)}{\Delta + 1} < \frac{d}{2}$. Hence the set $D := \{y \in [d] : d_y \le \Delta\}$ has size $|D| \ge d/2$. Since every vertex in $D$ has degree at most $\Delta$ in $H_T$, greedy selection produces an independent set $Y \subseteq D$ of $H_T$ with
$$|Y| \ge \frac{|D|}{\Delta + 1} \ge \frac{d}{2(\Delta + 1)}, \qquad \text{and } 1 \le t_y \le d_y \le \Delta \text{ for all } y \in Y.$$
Note also that since $L < \frac{1}{8} d s^{1/2} 2^{s/2}$ and $s > 9$ (so $\frac{s}{2} + \frac{1}{2}\log_2 s - 3 < s^2$),
$$\log_2 L < s^2 + \frac{s}{2} + \frac{1}{2}\log_2 s - 3 < 2 s^2. \tag{4}$$

Partition $Y = Y_1 \sqcup Y_2$, where $Y_1 := \{y \in Y : g_y(\emptyset) \ne g_y(N_f(y))\}$ and $Y_2 := \{y \in Y : g_y(\emptyset) = g_y(N_f(y))\}$.

- **Case 1: $|Y_1| \ge |Y|/2 \ge \frac{d}{4(\Delta + 1)}$.**
  By Lemma 2.2(1), $p_y = 1$ for every $y \in Y_1$, so Lemma 2.2 and (3) give
  $$\log_2 L \ge \sum_{y \in Y_1} \frac{1}{t_y + 1} \ge \frac{|Y_1|}{\Delta + 1} \ge \frac{d}{4(\Delta + 1)^2} \ge \frac{2^{s^2}}{4 (17/33)^2 s\, 2^s} > \frac{2^{s^2 - s}}{2 s},$$
  using $4(17/33)^2 = 1156/1089 < 2$. Since $s > 9$, $s^2 - s > 8s$, so $2^{s^2 - s} > 2^{8s} = 2^{5s}(2^s)^3 > 4 s^3$ (as $2^s > s$ for all $s \in \mathbb{R}$ and $2^{5s} > 4$ for all $s > 2/5$, in particular for $s > 9$). Hence $\log_2 L > 2 s^2$, contradicting (4).

- **Case 2: $|Y_2| \ge |Y|/2 \ge \frac{d}{4(\Delta + 1)}$.**
  For each $y \in Y_2$, let $S_y \subseteq N_f(y)$ be an inclusion-minimal subset with $g_y(S_y) \ne g_y(\emptyset)$ and put $a_y := |S_y| \in \{1, \dots, t_y - 1\}$. Define the real threshold
  $$a_0 := 2s + 2\log_2 s - 2.$$
  We verify $2s < a_0 \le \Delta$ for all $s > 9$: since $\log_2 s > \log_2 9 > 3 > 1$, we have $a_0 > 2s$. Moreover, setting $\xi(s) := \frac{1}{2} s^{1/2} 2^{s/2} - 1 - a_0$, at $s = 9$ we have $\xi(9) = 24\sqrt{2} - 17 - 2\log_2 9 > 33.94 - 17 - 6.34 = 10.6 > 0$, and for all $s \ge 9$,
  $$\xi'(s) = \frac{1}{4} s^{-1/2} 2^{s/2} + \frac{\ln 2}{4} s^{1/2} 2^{s/2} - 2 - \frac{2}{s \ln 2} > \frac{0.693}{4} \cdot 3 \cdot 2^{4.5} - 2 - \frac{2}{9 \cdot 0.693} > 11.7 - 2.33 > 0.$$
  Hence $\Delta > \frac{1}{2} s^{1/2} 2^{s/2} - 1 > a_0$ for all $s > 9$.

  Split $Y_2 = Y_2^{\ge} \sqcup Y_2^{<}$, where $Y_2^{\ge} := \{y \in Y_2 : a_y \ge a_0\}$ and $Y_2^{<} := \{y \in Y_2 : a_y < a_0\}$.

  - *Subcase 2A: $|Y_2^{\ge}| \ge |Y_2|/2 \ge \frac{d}{8(\Delta + 1)}$.*
    By Lemma 2.4, $2^{(a_0 + 1)/2} = 2^{s + \log_2 s - 1/2} = s\, 2^{s - 1/2}$, and (3),
    $$L \ge \sum_{y \in Y_2^{\ge}} 2^{(a_y + 1)/2} \ge |Y_2^{\ge}| \cdot 2^{(a_0 + 1)/2} \ge \frac{d \cdot s\, 2^{s - 1/2}}{8(\Delta + 1)} \ge \frac{d \cdot s\, 2^{s - 1/2}}{8 \cdot \frac{17}{33} s^{1/2} 2^{s/2}} = \frac{33}{17\sqrt{2}} \cdot \frac{1}{8}\, d\, s^{1/2} 2^{s/2} > d \cdot F^*(s),$$
    since $33 > 24.05 > 17\sqrt{2}$, contradicting $L < d \cdot F^*(s)$.

  - *Subcase 2B: $|Y_2^{<}| \ge |Y_2|/2 \ge \frac{d}{8(\Delta + 1)}$.*
    For every $y \in Y_2^{<}$, $1 \le a_y < a_0 \le \Delta$. By Lemma 2.1(3) and $a_0 > 2s$,
    $$\binom{t_y}{a_y} \le \binom{\Delta}{a_y} \le \left(\frac{e \Delta}{a_y}\right)^{a_y} \le \left(\frac{e \Delta}{a_0}\right)^{a_0} < \left(\frac{\frac{e}{2} s^{1/2} 2^{s/2}}{2 s}\right)^{a_0} = \left(\frac{e}{4}\, s^{-1/2}\, 2^{s/2}\right)^{a_0}.$$
    Let $\gamma := 2\log_2(4/e)$. Since $2.718 < e < 2.719$, we have $1.471 < 4/e < 1.472$; as $2^{0.555} < 1.470 < 1.471$ and $1.472 < 1.474 < 2^{0.56}$, this gives $1.11 < \gamma < 1.12$ directly. Taking $\log_2$ gives
    $$\log_2\!\left(\left(\frac{e}{4}\, s^{-1/2}\, 2^{s/2}\right)^{a_0}\right) = (2s + 2\log_2 s - 2)\!\left(\frac{s}{2} - \frac{1}{2}\log_2 s - \frac{\gamma}{2}\right)$$
    $$= s^2 - (1 + \gamma) s - (\log_2 s)^2 - (\gamma - 1)\log_2 s + \gamma.$$
    By (3), $8(\Delta + 1)^2 \le 8\left(\frac{17}{33}\right)^2 s\, 2^s = \frac{2312}{1089} s\, 2^s < \frac{9}{4} s\, 2^s$, so $\log_2(8(\Delta + 1)^2) < s + \log_2 s + \log_2(9/4)$. Applying Lemma 2.2(2) to $Y_2^{<}$,
    $$\log_2 L \ge \sum_{y \in Y_2^{<}} \frac{1}{(t_y + 1)\binom{t_y}{a_y}} \ge \frac{|Y_2^{<}|}{(\Delta + 1)\left(\frac{e}{4} s^{-1/2} 2^{s/2}\right)^{a_0}} > \frac{2^{s^2}}{8(\Delta + 1)^2 \left(\frac{e}{4} s^{-1/2} 2^{s/2}\right)^{a_0}}.$$
    Taking $\log_2$ of both sides yields
    $$\log_2(\log_2 L) > \gamma s + (\log_2 s)^2 - (2 - \gamma)\log_2 s - \gamma - \log_2(9/4).$$
    On the other hand, (4) gives $\log_2(\log_2 L) < 1 + 2\log_2 s$. Subtracting, we obtain
    $$0 > \gamma s + (\log_2 s)^2 - (4 - \gamma)\log_2 s - \gamma - \log_2(9/4) - 1.$$
    However, for all $s > 9$, we have $\log_2 s > \log_2 9 > 3.16 > 2.89 > 4 - \gamma$, so $(\log_2 s)^2 - (4 - \gamma)\log_2 s > 0$, while $\gamma + \log_2(9/4) + 1 < 1.12 + 1.17 + 1 = 3.29 < 9.99 < \gamma s$. Thus the right-hand side is strictly positive, a contradiction.

Therefore $\lambda(d) \ge d \cdot F^*(s)$ for every integer $d \ge 2$. Since $(\log_2 d)^{1/4} 2^{\frac{1}{2}\sqrt{\log_2 d}}$ grows faster than $(\log_2 d)^k$ for every fixed $k > 0$, we have $\lambda(d) = \omega(d (\log_2 d)^k)$. $\blacksquare$


---

## 3. Proof of Theorem 2 (Convex/Concave Complexity and Multi-Term Barrier)

### Lemma 3.1 (Nonnegative Kinks of Convex Functions)
Let $f : \mathbb{R}^d \to \mathbb{R}$ ($d \ge 2$) be continuous, convex, and affine on every open Weyl chamber $C_\pi$. Then $K_{ij}^f(S) \ge 0$ for all distinct $i, j \in [d]$ and all $S \subseteq [d] \setminus \{i, j\}$.

*Proof.*
Normalize $f(0) = 0$. Fix distinct $i, j \in [d]$ and $S \subseteq [d] \setminus \{i, j\}$. Pick a point $z \in H_{ij}$ with $z_k > z_i = z_j$ for all $k \in S$, $z_k < z_i = z_j$ for all $k \notin S \cup \{i, j\}$, and all coordinates outside $\{i, j\}$ pairwise distinct. Let $\pi_1, \pi_2 \in S_d$ be the adjacent permutations determined by the strict coordinate ordering of $z$ with $i$ placed immediately before $j$ in $\pi_1$ and $j$ immediately before $i$ in $\pi_2$, so both have upper set $S$ above $\{i, j\}$ ($x_i < x_j$ on $C_{\pi_1}$ and $x_j < x_i$ on $C_{\pi_2}$). For sufficiently small $\varepsilon > 0$, $z - \varepsilon(e_i - e_j) \in C_{\pi_1}$ and $z + \varepsilon(e_i - e_j) \in C_{\pi_2}$. By convexity of $t \mapsto f(z + t(e_i - e_j))$ at $t = 0$, its right derivative at $0$ is at least its left derivative at $0$, so by Lemma 1.3(1),
$$0 \le \langle w_{\pi_2} - w_{\pi_1},\, e_i - e_j \rangle = K_{ij}^f(S)\, \|e_i - e_j\|_2^2 = 2 K_{ij}^f(S). \qquad \blacksquare$$

### Proof of Theorem 2(1)
By Lemma 1.3(3), $c(f) = c(G_f)$. Since negating $f$ preserves $L(T)$ and $G_f$ while exchanging convexity and concavity, it suffices to prove $L(T) \ge 2^{d - c(G_f)}$ for convex $f$. We proceed by induction on $d \ge 2$.

*Base case ($d = 2$).* If $c(G_f) = 2$, then $2^{2 - 2} = 1 \le L(T)$ trivially. If $c(G_f) = 1$, then $f$ is nonseparable, so $L(T) \ge 2 = 2^{2 - 1}$ by Lemma 1.3(4).

*Inductive step ($d \ge 3$).* Assume the bound holds on $\mathbb{R}^{d - 1}$. Let $f : \mathbb{R}^d \to \mathbb{R}$ be continuous and convex, normalized to $f(0) = 0$, and computed by a comparison tree $T$. If $c(G_f) = d$, then $2^{d - d} = 1 \le L(T)$ trivially. Assume now $c(G_f) \le d - 1$, so $E(G_f) \ne \emptyset$. By Lemma 1.3(4), $T$ has at least one internal node; let its root test $x_a < x_b$ ($a \ne b$), with left subtree $T_L$ and right subtree $T_R$. Without loss of generality relabel coordinates so that $(a, b) = (1, 2)$.

Define $g : \mathbb{R}^{d - 1} \to \mathbb{R}$ on the coordinate set $V' := \{z, 3, \dots, d\}$ by diagonal contraction:
$$g(z, x_3, \dots, x_d) := f(z, z, x_3, \dots, x_d).$$
Clearly $g$ is continuous, $g(0) = 0$, and $g$ is convex (being the composition of the convex function $f$ with the linear embedding $(z, x_3, \dots, x_d) \mapsto (z, z, x_3, \dots, x_d)$).

**Step 1: Contracting $T_L$ and $T_R$ to comparison trees for $g$.**
From $T_L$, construct a comparison tree $T_L^*$ on $\mathbb{R}^{V'}$ as follows:
- replace every internal node testing $(1, 2)$ by its left child, and every internal node testing $(2, 1)$ by its right child;
- replace every occurrence of coordinate $1$ or $2$ in the remaining internal tests by $z$;
- replace each leaf's affine function $w_1 x_1 + w_2 x_2 + \sum_{k=3}^d w_k x_k + b$ by $(w_1 + w_2) z + \sum_{k=3}^d w_k x_k + b$.

Clearly $L(T_L^*) \le L(T_L)$. Let $\tilde{T}_L$ be obtained by pruning all leaves of $T_L^*$ reached by no open Weyl chamber of $\mathbb{R}^{V'}$ (so $L(\tilde{T}_L) \le L(T_L^*) \le L(T_L)$). Take any generic $y = (z, x_3, \dots, x_d) \in \mathbb{R}^{V'}$ and set $\delta := \frac{1}{2}\min_{k \ge 3} |z - x_k| > 0$. For every $\varepsilon \in (0, \delta)$, consider $y_\varepsilon^- := (z - \varepsilon, z, x_3, \dots, x_d) \in \mathbb{R}^d$. At the root of $T$, $z - \varepsilon < z$ sends $y_\varepsilon^-$ into $T_L$; inside $T_L$, every test $(1, 2)$ goes left, every test $(2, 1)$ goes right, and every test between $\{1, 2\}$ and $k \ge 3$ has the exact same outcome as $z$ vs.\ $x_k$ (since $\varepsilon < \delta$). Hence $y_\varepsilon^-$ reaches the same leaf of $T_L$ as $y$ reaches in $\tilde{T}_L$, so by continuity of $f$,
$$g(y) = \lim_{\varepsilon \to 0^+} f(y_\varepsilon^-) = \lim_{\varepsilon \to 0^+} f_T(y_\varepsilon^-) = f_{\tilde{T}_L}(y).$$
By Lemma 1.1(2), $\tilde{T}_L$ computes $g$ everywhere on $\mathbb{R}^{V'}$ with $L(\tilde{T}_L) \le L(T_L)$.

Symmetrically, from $T_R$ (replacing $(1, 2)$ by its right child, $(2, 1)$ by its left child, renaming $1, 2 \mapsto z$, and pruning) and testing on $y_\varepsilon^+ := (z + \varepsilon, z, x_3, \dots, x_d)$ (which enters $T_R$ at the root), we obtain a continuous comparison tree $\tilde{T}_R$ on $\mathbb{R}^{V'}$ computing $g$ with $L(\tilde{T}_R) \le L(T_R)$.

**Step 2: Component bound $c(G_g) \le c(G_f)$.**
Let $\pi : [d] \to V'$ be the contraction map $\pi(1) = \pi(2) = z$ and $\pi(k) = k$ for $k \ge 3$. Write $F_g(U) := g(\mathbf{1}_U)$ for $U \subseteq V'$. For any $S \subseteq \{3, \dots, d\}$, $F_g(S) = F(S)$ and $F_g(S \cup \{z\}) = F(S \cup \{1, 2\})$. By Lemma 3.1, $K_{uv}^f(W) \ge 0$ for all distinct $u, v \in [d]$ and $W \subseteq [d] \setminus \{u, v\}$.

We claim that for every edge $\{u, v\} \in E(G_f)$ with $\pi(u) \ne \pi(v)$, the vertices $\pi(u)$ and $\pi(v)$ lie in the same connected component of $G_g$.

- *Subcase (i): $\{u, v\} = \{1, j\}$ or $\{2, j\}$ with $j \ge 3$.* By symmetry of $1$ and $2$ in $g$, assume $u = 1, v = j$. Pick $W \subseteq [d] \setminus \{1, j\}$ with $K_{1j}^f(W) > 0$, and let $S := W \setminus \{2\} \subseteq \{3, \dots, d\} \setminus \{j\}$. Expanding the telescoping sum in two equivalent ways gives
  $$K_{zj}^g(S) = F(S \cup \{1, 2\}) + F(S \cup \{j\}) - F(S) - F(S \cup \{1, 2, j\})$$
  $$= K_{1j}^f(S) + K_{2j}^f(S \cup \{1\}) = K_{2j}^f(S) + K_{1j}^f(S \cup \{2\}).$$
  Since every kink of $f$ is nonnegative, if $2 \notin W$ (so $W = S$) then $K_{zj}^g(S) \ge K_{1j}^f(S) > 0$, while if $2 \in W$ (so $W = S \cup \{2\}$) then $K_{zj}^g(S) \ge K_{1j}^f(S \cup \{2\}) > 0$. In either case $\{z, j\} \in E(G_g)$.

- *Subcase (ii): $u = i, v = j$ with $i, j \in \{3, \dots, d\}$.* Pick $W \subseteq [d] \setminus \{i, j\}$ with $K_{ij}^f(W) > 0$, and set $S := W \setminus \{1, 2\} \subseteq \{3, \dots, d\} \setminus \{i, j\}$.
  - If $W \cap \{1, 2\} = \emptyset$, then $K_{ij}^g(S) = K_{ij}^f(S) > 0$, so $\{i, j\} \in E(G_g)$.
  - If $W \cap \{1, 2\} = \{1, 2\}$, then $K_{ij}^g(S \cup \{z\}) = K_{ij}^f(S \cup \{1, 2\}) > 0$, so $\{i, j\} \in E(G_g)$.
  - If $W \cap \{1, 2\} = \{1\}$ (the case $\{2\}$ is identical by symmetry), then $K_{ij}^f(S \cup \{1\}) > 0$. If $K_{ij}^f(S) > 0$ then $\{i, j\} \in E(G_g)$ as above. Otherwise $K_{ij}^f(S) = 0$. By Lemma 1.3(2) applied to $(i, j, 1)$ at $S$,
    $$K_{1j}^f(S \cup \{i\}) = K_{1j}^f(S) + K_{ij}^f(S \cup \{1\}) - K_{ij}^f(S) = K_{1j}^f(S) + K_{ij}^f(S \cup \{1\}) \ge K_{ij}^f(S \cup \{1\}) > 0,$$
    and symmetrically $K_{1i}^f(S \cup \{j\}) \ge K_{ij}^f(S \cup \{1\}) > 0$. Applying Subcase (i) to $\{1, j\}$ and $\{1, i\}$ yields $\{z, j\} \in E(G_g)$ and $\{z, i\} \in E(G_g)$, so $i - z - j$ is a path in $G_g$.

Consequently, for every connected component $C$ of $G_f$, its image $\pi(C)$ lies in a single connected component of $G_g$. Since $\pi$ is surjective onto $V'$, $c(G_g) \le c(G_f)$, whence $(d - 1) - c(G_g) \ge d - c(G_f) - 1$.

**Step 3: Inductive conclusion and attainment.**
Applying the induction hypothesis to $\tilde{T}_L$ and $\tilde{T}_R$ on $\mathbb{R}^{d - 1}$ yields
$$L(T) = L(T_L) + L(T_R) \ge L(\tilde{T}_L) + L(\tilde{T}_R) \ge 2^{(d - 1) - c(G_g)} + 2^{(d - 1) - c(G_g)} \ge 2 \cdot 2^{d - c(G_f) - 1} = 2^{d - c(G_f)}.$$

For attainment of $2^{d - c}$ for any $c \in \{1, \dots, d\}$, set $m := d - c + 1 \in \{1, \dots, d\}$ and define the convex function $f(x) := \max(x_1, \dots, x_m)$. Since $F(S) = \mathbf{1}[S \cap [m] \ne \emptyset]$, we have $K_{ij}^f(\emptyset) = 1$ for all $1 \le i < j \le m$ and $K_{ij}^f(S) = 0$ whenever $\{i, j\} \not\subseteq [m]$. Thus $G_f$ consists of a clique on $[m]$ and $d - m = c - 1$ isolated vertices, giving $c(G_f) = c$. The sequential tournament comparison tree for $\max(x_1, \dots, x_m)$ (comparing the current maximum with $x_2, x_3, \dots, x_m$ in turn) is continuous and has $2^{m - 1} = 2^{d - c}$ leaves. Negating $f$ gives a concave continuous comparison tree with $c(-f) = c$ and $2^{d - c}$ leaves. $\blacksquare$

### Proof of Theorem 2(2) and 2(3)
(2) Setting $c(f) = 1$ in Part (1) gives $\lambda_{\mathrm{conv}}(d) \ge 2^{d - 1}$ and $\lambda_{\mathrm{conc}}(d) \ge 2^{d - 1}$. Equality for $\lambda_{\mathrm{conv}}(d)$ is attained by $x \mapsto \max(x_1, \dots, x_d)$ (Part (1) with $c = 1$) and also by the convex function $p(x) := \sum_{i=1}^{d-1} |x_i - x_{i+1}|$, which is computed by a complete binary tree of depth $d - 1$ ($2^{d - 1}$ leaves) testing $x_1 < x_2, x_2 < x_3, \dots, x_{d-1} < x_d$ and has $K_{i, i+1}^p(S) = 2$ for all $i \in [d - 1]$ (so $G_p$ is the path on $[d]$, connected). Negating attains $\lambda_{\mathrm{conc}}(d) = 2^{d - 1}$.

(3) Suppose $f = \sum_{r=1}^k \alpha_r g_r$ is nonseparable, where each $g_r$ is continuous, convex or concave, and computed by $T_r$. Subtracting constants so $f(0) = g_r(0) = 0$ leaves all kinks and leaf counts unchanged. By linearity of the kink operator, $K_{ij}^f(S) = \sum_{r=1}^k \alpha_r K_{ij}^{g_r}(S)$, so $E(G_f) \subseteq \bigcup_{r=1}^k E(G_{g_r})$. For each $r \in [k]$, choose a spanning forest $F_r$ of $G_{g_r}$, which has $|E(F_r)| = d - c(G_{g_r})$ edges. Every edge of $G_{g_r}$ connects two vertices in the same component of $F_r$, so every edge of $G_f$ connects two vertices in the same component of the union graph $U := ([d], \bigcup_{r=1}^k E(F_r))$. Because $G_f$ is connected, $U$ is connected on $d$ vertices and therefore has at least $d - 1$ edges:
$$d - 1 \le |E(U)| \le \sum_{r=1}^{k} |E(F_r)| = \sum_{r=1}^{k} \big(d - c(G_{g_r})\big).$$
Applying Part (1) to each $g_r$ gives $L(T_r) \ge 2^{d - c(G_{g_r})}$, so
$$\prod_{r=1}^{k} L(T_r) \ge 2^{\sum_{r=1}^k (d - c(G_{g_r}))} \ge 2^{d - 1},$$
whence $\max_{1 \le r \le k} L(T_r) \ge 2^{(d - 1)/k}$. $\blacksquare$


---

## 4. Proof of Theorem 3 (Bollobás Quadratic Barrier for Disjoint Cone-Gated Functions)

### Lemma 4.1 (Bollobás's Two-Families Theorem)
Let $N \ge 1$ and let $(A_\alpha, B_\alpha)_{\alpha=1}^N$ be pairs of finite sets such that $A_\alpha \cap B_\alpha = \emptyset$ for every $\alpha \in [N]$ and $A_\alpha \cap B_\beta \ne \emptyset$ for all distinct $\alpha, \beta \in [N]$. Then
$$\sum_{\alpha=1}^{N} \frac{1}{\binom{|A_\alpha| + |B_\alpha|}{|A_\alpha|}} \le 1.$$

*Proof.*
Let $H := \bigcup_{\alpha=1}^N (A_\alpha \cup B_\alpha)$ and draw a uniformly random linear ordering $\pi$ of $H$. For each $\alpha \in [N]$, let $E_\alpha$ be the event that every element of $A_\alpha$ precedes every element of $B_\alpha$ in $\pi$. Since $A_\alpha \cap B_\alpha = \emptyset$, the relative order of $A_\alpha \cup B_\alpha$ is uniform, so $\Pr(E_\alpha) = \frac{|A_\alpha|!\, |B_\alpha|!}{(|A_\alpha| + |B_\alpha|)!} = \frac{1}{\binom{|A_\alpha| + |B_\alpha|}{|A_\alpha|}}$. Suppose $\pi \in E_\alpha \cap E_\beta$ for some $\alpha \ne \beta$. By hypothesis there exist $w \in A_\alpha \cap B_\beta$ and $v \in A_\beta \cap B_\alpha$. Because $A_\alpha \cap B_\alpha = \emptyset$, $w \ne v$. Since $\pi \in E_\alpha$, $w \in A_\alpha$ precedes $v \in B_\alpha$ in $\pi$; since $\pi \in E_\beta$, $v \in A_\beta$ precedes $w \in B_\beta$ in $\pi$, a contradiction. Thus the events $E_1, \dots, E_N$ are pairwise disjoint, so $\sum_{\alpha=1}^N \Pr(E_\alpha) \le 1$. $\blacksquare$

### Proof of Theorem 3
Let $f(x_H, x_P) = \sum_{\alpha=1}^N \sum_{y \in Y_\alpha} (\min(x_y, \min_{i \in A_\alpha} x_i) - \max_{j \in B_\alpha} x_j)^+$ be a disjoint cone-gated function as in Definition 4, and let $T$ be any continuous comparison tree on $\mathbb{R}^d$ computing $f$. By Lemma 1.1(3) we may assume $T$ is pruned (which does not increase $L(T)$). Write $a_\alpha := |A_\alpha| \ge 1$ and $b_\alpha := |B_\alpha| \ge 1$.

**Verification of the Bollobás cross-intersection condition.**
For any distinct $\alpha, \beta \in [N]$, we claim $A_\alpha \cap B_\beta \ne \emptyset$ and $B_\alpha \cap A_\beta \ne \emptyset$. Suppose for contradiction that $A_\alpha \cap B_\beta = \emptyset$. Assign hub values $x_i = 2$ for $i \in A_\alpha$, $x_j = 0$ for $j \in B_\beta$, and $x_k = 1$ for all $k \in H \setminus (A_\alpha \cup B_\beta)$ (well-defined because $A_\alpha \cap B_\beta = \emptyset$). Since $A_\alpha \cap B_\alpha = \emptyset$, every $j \in B_\alpha$ has $x_j \le 1 < 2 = \min_{i \in A_\alpha} x_i$, so $x_H \in C_\alpha$. Since $A_\beta \cap B_\beta = \emptyset$, every $i \in A_\beta$ has $x_i \ge 1 > 0 = \max_{j \in B_\beta} x_j$, so $x_H \in C_\beta$. Thus $x_H \in C_\alpha \cap C_\beta$, contradicting disjointness of the gating cones. By symmetry, $B_\alpha \cap A_\beta \ne \emptyset$ as well. Hence Lemma 4.1 gives
$$\sum_{\alpha=1}^{N} \frac{1}{\binom{a_\alpha + b_\alpha}{a_\alpha}} \le 1. \tag{5}$$

**Proof of Part 1 (Per-cone lower bound).**
For each $\alpha \in [N]$, list the elements of $Y_\alpha$ as $y_{\alpha, 1}, \dots, y_{\alpha, q_\alpha}$. Fix distinct real constants:
- $\gamma_h \in (-10, -9)$ for all $h \in H$;
- $\eta_y \in (-0.5, 0)$ for all $y \in P$;
- $\zeta_y \in (-1001, -1000)$ for all $y \in P$.

For each $\alpha \in [N]$ and each subset $I \subseteq \{2, \dots, q_\alpha\}$ (there are $2^{q_\alpha - 1}$ such subsets), define the slice $W_{\alpha, I} \subset \mathbb{R}^d$ of all generic points $x = (x_H, x_P)$ satisfying:
- $x_i \in (1, 2)$ for $i \in A_\alpha$, and $x_j \in (-2, -1)$ for $j \in B_\alpha$;
- $x_h = \gamma_h \in (-10, -9)$ for $h \in H \setminus (A_\alpha \cup B_\alpha)$;
- $x_{y_{\alpha, 1}} = 1000$;
- $x_{y_{\alpha, r}} = \eta_{y_{\alpha, r}} \in (-0.5, 0)$ for $r \in I$;
- $x_{y_{\alpha, r}} = \zeta_{y_{\alpha, r}} \in (-1001, -1000)$ for $r \in \{2, \dots, q_\alpha\} \setminus I$;
- $x_{y'} = \zeta_{y'} \in (-1001, -1000)$ for all $y' \in P \setminus Y_\alpha$.

Let $\mathcal{L}(\alpha, I) := \{\ell(x) : x \in W_{\alpha, I}\}$ be the set of leaves of $T$ reached by $W_{\alpha, I}$.

*Formula for $f$ on $W_{\alpha, I}$.* On $W_{\alpha, I}$, $\min_{i \in A_\alpha} x_i > 1 > -1 > \max_{j \in B_\alpha} x_j$, so $x_H \in C_\alpha$. Since $C_\alpha \cap C_\beta = \emptyset$ and $x_H$ is generic, every $\beta \ne \alpha$ satisfies $\min_{i \in A_\beta} x_i < \max_{j \in B_\beta} x_j$ on an open neighborhood of $x$, so all $\beta \ne \alpha$ summands vanish identically near $x$. For $\alpha$: $x_{y_{\alpha, 1}} = 1000 > \max_{A_\alpha} x$ contributes $\min_{i \in A_\alpha} x_i - \max_{j \in B_\alpha} x_j$; each $r \in I$ satisfies $\max_{B_\alpha} x < -1 < \eta_{y_{\alpha, r}} < 0 < 1 < \min_{A_\alpha} x$ and contributes $x_{y_{\alpha, r}} - \max_{j \in B_\alpha} x_j$; and each $r \in \{2, \dots, q_\alpha\} \setminus I$ has $x_{y_{\alpha, r}} = \zeta_{y_{\alpha, r}} < -1000 < \max_{B_\alpha} x$ and contributes $0$. Therefore, on an open neighborhood of every point of $W_{\alpha, I}$,
$$f(x) = \min_{i \in A_\alpha} x_i + \sum_{r \in I} x_{y_{\alpha, r}} - (1 + |I|) \max_{j \in B_\alpha} x_j. \tag{6}$$

*Leaf count $|\mathcal{L}(\alpha, I)| \ge 2^{a_\alpha + b_\alpha - 2}$.* On $W_{\alpha, I}$, every comparison of $T$ except comparisons within $A_\alpha$ and comparisons within $B_\alpha$ has a constant truth value independent of $(x_{A_\alpha}, x_{B_\alpha}) \in (1, 2)^{A_\alpha} \times (-2, -1)^{B_\alpha}$ (in particular, every $i \in A_\alpha$ strictly exceeds every $j \in B_\alpha$). Contracting all constant-outcome internal nodes and pruning leaves not reached by generic points of $(1, 2)^{A_\alpha} \times (-2, -1)^{B_\alpha}$ yields a comparison tree $T_{\alpha, I}$ on $A_\alpha \sqcup B_\alpha$ with $L(T_{\alpha, I}) \le |\mathcal{L}(\alpha, I)|$ leaves whose internal nodes only compare pairs within $A_\alpha$ or pairs within $B_\alpha$, and which computes $\min_{i \in A_\alpha} x_i - (1 + |I|) \max_{j \in B_\alpha} x_j + \mathrm{const}$ on all generic points of $(1, 2)^{A_\alpha} \times (-2, -1)^{B_\alpha}$.

Since $1 + |I| \ge 1 \ne 0$, for every leaf $\ell$ of $T_{\alpha, I}$, the graph $G_A(\ell)$ of comparisons within $A_\alpha$ along the root-to-$\ell$ path must be connected on $A_\alpha$ (otherwise we could shift a component not containing $\arg\min A_\alpha$ below it within $(1, 2)^{A_\alpha}$, changing the gradient $e_{i^*}$ on leaf $\ell$), and symmetrically the graph $G_B(\ell)$ of comparisons within $B_\alpha$ must be connected on $B_\alpha$. Hence every leaf $\ell$ of $T_{\alpha, I}$ has depth $h_\ell \ge (a_\alpha - 1) + (b_\alpha - 1) = a_\alpha + b_\alpha - 2$. By Kraft's equality $\sum_\ell 2^{-h_\ell} = 1$,
$$|\mathcal{L}(\alpha, I)| \ge L(T_{\alpha, I}) \ge 2^{a_\alpha + b_\alpha - 2}.$$

*Pairwise disjointness of $\mathcal{L}(\alpha, I)$.*
- If $\alpha = \beta$ and $I \ne I'$, then by (6) the coefficient of $x_{y_{\alpha, r}}$ ($r \ge 2$) on any leaf in $\mathcal{L}(\alpha, I)$ is $\mathbf{1}[r \in I]$, so $\mathcal{L}(\alpha, I) \cap \mathcal{L}(\alpha, I') = \emptyset$.
- If $\alpha \ne \beta$, take any leaf $\ell \in \mathcal{L}(\alpha, I)$, reached by some $p \in W_{\alpha, I}$ (with $p_{y_{\alpha, 1}} = 1000$). Let $p'$ be obtained from $p$ by changing only coordinate $y_{\alpha, 1}$ from $1000$ to $0.5$. At $p$, $\partial_{y_{\alpha, 1}} f(p) = 0$ by (6); at $p'$, since $\max_{B_\alpha} p' < -1 < 0.5 < 1 < \min_{A_\alpha} p'$, we have $\partial_{y_{\alpha, 1}} f(p') = 1 \ne 0$. Hence $p$ and $p'$ reach different leaves, so some internal node $v$ on the root-to-$\ell$ path compares $y_{\alpha, 1}$ against a coordinate $k \in [d] \setminus \{y_{\alpha, 1}\}$ satisfying $0.5 < p_k < 1000$. By construction of $W_{\alpha, I}$, every coordinate of $p$ outside $A_\alpha \cup \{y_{\alpha, 1}\}$ is $< 0$, so necessarily $k \in A_\alpha \subseteq H$, and the root-to-$\ell$ path requires $x_{y_{\alpha, 1}} > x_k$ (or $x_{y_{\alpha, 1}} \ge x_k$) at $v$. Now take any $q \in W_{\beta, I'}$. Because $k \in H$, we have $q_k > -10$, whereas $q_{y_{\alpha, 1}} = \zeta_{y_{\alpha, 1}} < -1000 < q_k$. Thus $q$ violates the path constraint for $\ell$ at $v$ (and would take the opposite branch if it reached $v$), so $\ell(q) \ne \ell$ regardless of whether $q$ visits $v$. Hence $\mathcal{L}(\alpha, I) \cap \mathcal{L}(\beta, I') = \emptyset$.

Summing $|\mathcal{L}(\alpha, I)| \ge 2^{a_\alpha + b_\alpha - 2}$ over all $\alpha \in [N]$ and all $2^{q_\alpha - 1}$ subsets $I \subseteq \{2, \dots, q_\alpha\}$ proves Part 1:
$$L(T) \ge \sum_{\alpha=1}^{N} 2^{q_\alpha - 1} \cdot 2^{a_\alpha + b_\alpha - 2}.$$

**Proof of Part 2 (Uniform quadratic barrier).**
For every integer $q \ge 1$, we claim $q^2 \le \frac{9}{4}\, 2^{q - 1}$: at $q = 1, 2, 3$ the ratios $q^2 / 2^{q - 1}$ are $1, 2, 9/4$, and for $q \ge 3$ the ratio multiplies by $\frac{(q + 1)^2}{2 q^2} \le \frac{16}{18} < 1$ at each step. Also, by Lemma 2.1(2) and (5), since $a_\alpha + b_\alpha \ge 2$,
$$\sum_{\alpha=1}^{N} 2^{-(a_\alpha + b_\alpha - 1)} \le \sum_{\alpha=1}^{N} \frac{1}{\binom{a_\alpha + b_\alpha}{a_\alpha}} \le 1.$$
By Cauchy–Schwarz and Part 1,
$$M^2 = \left(\sum_{\alpha=1}^{N} q_\alpha\right)^2 \le \left(\sum_{\alpha=1}^{N} q_\alpha^2 \cdot 2^{a_\alpha + b_\alpha - 1}\right)\left(\sum_{\alpha=1}^{N} 2^{-(a_\alpha + b_\alpha - 1)}\right) \le \sum_{\alpha=1}^{N} \left(\frac{9}{4}\, 2^{q_\alpha - 1}\right)\!\left(2 \cdot 2^{a_\alpha + b_\alpha - 2}\right) \le \frac{9}{2}\, L(T),$$
so $L(T) \ge \frac{2}{9} M^2 = \frac{2}{9}(d - t)^2$.

**Proof of Part 3 (Single-private logarithmic sharpening).**
Suppose $q_\alpha = 1$ for all $\alpha \in [N]$ and $N \ge 4$. Write $s_\alpha := a_\alpha + b_\alpha \ge 2$. By Lemma 2.1(2) and (5),
$$\sum_{\alpha=1}^{N} \frac{\sqrt{s_\alpha}}{2^{s_\alpha}} \le \sum_{\alpha=1}^{N} \frac{1}{\binom{s_\alpha}{\lfloor s_\alpha / 2 \rfloor}} \le \sum_{\alpha=1}^{N} \frac{1}{\binom{s_\alpha}{a_\alpha}} \le 1.$$
Let $J := \{\alpha \in [N] : \frac{\sqrt{s_\alpha}}{2^{s_\alpha}} \le \frac{2}{N}\}$. Every $\alpha \notin J$ contributes strictly more than $\frac{2}{N}$ to the sum, so $|[N] \setminus J| < N/2$, hence $|J| \ge N/2$. For every $\alpha \in J$, we have $2^{s_\alpha} \ge \frac{N}{2}\sqrt{s_\alpha} > \frac{N}{2}$, whence $s_\alpha \ge \log_2(N/2) \ge 1$ (since $N \ge 4$). Substituting $s_\alpha \ge \log_2(N/2)$ back into $2^{s_\alpha} \ge \frac{N}{2}\sqrt{s_\alpha}$ gives $2^{s_\alpha} \ge \frac{N}{2}\sqrt{\log_2(N/2)}$ for every $\alpha \in J$. By Part 1,
$$L(T) \ge \frac{1}{4} \sum_{\alpha=1}^{N} 2^{s_\alpha} \ge \frac{1}{4} \sum_{\alpha \in J} 2^{s_\alpha} \ge \frac{1}{4} \cdot \frac{N}{2} \cdot \frac{N}{2}\sqrt{\log_2(N/2)} = \frac{1}{16}\, N^2 \sqrt{\log_2(N/2)}. \qquad \blacksquare$$


---

## 5. Proof of Theorem 4 (5-Hub Block Grouping Upper Bound)

### Lemma 5.1 (Exact 80-Leaf 5-Element Top-2 Partition Tree)
There exists a comparison tree $T_5$ on $\mathbb{R}^5$ with exactly $80$ leaves such that each leaf $\ell$ is labeled by a triple $(A_\ell, u_\ell, v_\ell)$ with $A_\ell \in \binom{[5]}{2}$, $u_\ell \in A_\ell$, and $v_\ell \in B_\ell := [5] \setminus A_\ell$, satisfying:
1. For every input $x \in \mathbb{R}^5$ (including inputs with ties), the leaf $\ell = \ell(x)$ satisfies
   $$x_{u_\ell} = \min_{i \in A_\ell} x_i \ge \max_{j \in B_\ell} x_j = x_{v_\ell}.$$
2. Each of the $\binom{5}{2} = 10$ subsets $A \in \binom{[5]}{2}$ appears as $A_\ell$ at exactly $8$ leaves of $T_5$.

*Proof.*
Label the $5$ coordinates $0, 1, 2, 3, 4$. Construct $T_5$ in two stages:

**Stage 1 (3 comparisons, 8 symmetric branches).**
Compare $x_0 < x_1$ to set $(p_0, p_1) = (0, 1)$ if $x_0 < x_1$ else $(1, 0)$ (so $x_{p_0} \le x_{p_1}$); compare $x_2 < x_3$ to set $(p_2, p_3) = (2, 3)$ if $x_2 < x_3$ else $(3, 2)$ (so $x_{p_2} \le x_{p_3}$); compare $x_{p_1} < x_{p_3}$ to set $(a_0, a_1, a_2, a_3) = (p_0, p_1, p_2, p_3)$ if $x_{p_1} < x_{p_3}$ else $(p_2, p_3, p_0, p_1)$. In every one of the $8$ branches, we have $x_{a_0} \le x_{a_1} \le x_{a_3}$ and $x_{a_2} \le x_{a_3}$, and $a_4 := 4$.

**Stage 2 (10-leaf subtree in each branch).**
Test $x_{a_1} < x_{a_2}$:
- *Left branch ($x_{a_1} < x_{a_2}$, so $x_{a_0} \le x_{a_1} \le x_{a_2} \le x_{a_3}$):* insert $x_{a_4}$ among $x_{a_1} \le x_{a_2} \le x_{a_3}$ via three nested tests ($4$ leaves):
  - if $x_{a_4} < x_{a_1}$: output $(\{a_2, a_3\}, a_2, a_1)$;
  - else if $x_{a_4} < x_{a_2}$: output $(\{a_2, a_3\}, a_2, a_4)$;
  - else if $x_{a_4} < x_{a_3}$: output $(\{a_3, a_4\}, a_4, a_2)$;
  - else ($x_{a_4} \ge x_{a_3}$): output $(\{a_3, a_4\}, a_3, a_2)$.
- *Right branch ($x_{a_1} \ge x_{a_2}$, so $x_{a_0}, x_{a_2} \le x_{a_1} \le x_{a_3}$):* test $x_{a_1} < x_{a_4}$:
  - if $x_{a_1} < x_{a_4}$ ($2$ leaves): test $x_{a_4} < x_{a_3}$; if yes output $(\{a_3, a_4\}, a_4, a_1)$, else output $(\{a_3, a_4\}, a_3, a_1)$;
  - else ($x_{a_4} \le x_{a_1}$, so $\{a_1, a_3\}$ are the top $2$ elements with minimum $a_1$, and we find $\max(x_{a_0}, x_{a_2}, x_{a_4})$ in $4$ leaves): test $x_{a_0} < x_{a_4}$; on left test $x_{a_4} < x_{a_2}$ (leaves $(\{a_1, a_3\}, a_1, a_2)$ and $(\{a_1, a_3\}, a_1, a_4)$); on right test $x_{a_0} < x_{a_2}$ (leaves $(\{a_1, a_3\}, a_1, a_2)$ and $(\{a_1, a_3\}, a_1, a_0)$).

In every one of the $10$ leaves, direct inspection of the path inequalities confirms $x_{u_\ell} = \min_{i \in A_\ell} x_i \ge \max_{j \in B_\ell} x_j = x_{v_\ell}$ (including all ties). The total number of leaves is $8 \times (4 + 2 + 4) = 80$.

For the multiplicity of each $A \in \binom{[5]}{2}$:
- Each of the $2$ within-pair sets $\{0, 1\}, \{2, 3\}$ occurs as $\{a_2, a_3\}$ in $4$ of the $8$ Stage-1 branches (once its pair wins the third comparison, with $2 \times 2$ internal pair orderings), contributing $2$ leaves per branch, total $4 \times 2 = 8$ leaves.
- Each of the $4$ cross-pair sets $\{0, 2\}, \{0, 3\}, \{1, 2\}, \{1, 3\}$ occurs as $\{a_1, a_3\}$ in $2$ of the $8$ Stage-1 branches (the $2$ orderings of which element is $a_3$ vs.\ $a_1$, each fixing the two loser identities), contributing $4$ leaves per branch, total $2 \times 4 = 8$ leaves.
- Each of the $4$ sets $\{i, 4\}$ ($i \in \{0, 1, 2, 3\}$) occurs as $\{a_3, a_4\}$ in $2$ of the $8$ Stage-1 branches (the $2$ orderings of the non-winning pair), contributing $2 + 2 = 4$ leaves per branch, total $2 \times 4 = 8$ leaves. $\blacksquare$

### Completion of the Proof of Theorem 4
For $2 \le d \le 5$, nonseparable continuous comparison trees with $2, 4, 6, 9$ leaves exist:
- $d = 2$: $\max(x_1, x_2)$ ($2$ leaves, nonseparable since $K_{12}(\emptyset) = 1$);
- $d = 3$: $\max(x_1, x_2, x_3)$ ($4$ leaves, nonseparable since $K_{12}(\emptyset) = K_{13}(\emptyset) = 1$);
- $d = 4$: $f_4(x) := (x_1 - \max(x_2, x_3))^+ + (x_2 - \max(x_1, x_4))^+$ ($6$ leaves: root tests $x_1 < x_2$, each branch evaluates its single active term in $3$ leaves). Evaluating $F(S) = f_4(\mathbf{1}_S)$ gives $F(\{1\}) = F(\{2\}) = 1$ and $F(\emptyset) = F(\{3\}) = F(\{4\}) = F(\{1, 2\}) = F(\{1, 3\}) = F(\{2, 4\}) = 0$, whence $K_{12}^{f_4}(\emptyset) = 2$ and $K_{13}^{f_4}(\emptyset) = K_{24}^{f_4}(\emptyset) = 1$; the edges $\{1, 2\}, \{1, 3\}, \{2, 4\}$ span $[4]$, so $G_{f_4}$ is connected and $f_4$ is nonseparable by Lemma 1.3(3);
- $d = 5$: $f_5(x) := (x_1 - \max(x_2, x_3))^+ + (x_2 - \max(x_1, x_4, x_5))^+$ ($9$ leaves: root tests $x_1 < x_2$; right branch $x_1 \ge x_2$ computes $(x_1 - \max(x_2, x_3))^+$ in $3$ leaves; left branch $x_1 < x_2$ tests $x_2 < x_4$ ($0$), $x_2 < x_5$ ($0$), then $\max(x_1, x_4, x_5)$ in $4$ leaves, total $6$ leaves). Here $F(\{1\}) = F(\{2\}) = 1$ and $F(\emptyset) = F(\{3\}) = F(\{4\}) = F(\{5\}) = F(\{1, 2\}) = F(\{1, 3\}) = F(\{2, 4\}) = F(\{2, 5\}) = 0$, giving $K_{12}^{f_5}(\emptyset) = 2$ and $K_{13}^{f_5}(\emptyset) = K_{24}^{f_5}(\emptyset) = K_{25}^{f_5}(\emptyset) = 1$; the edges $\{1, 2\}, \{1, 3\}, \{2, 4\}, \{2, 5\}$ span $[5]$, so $G_{f_5}$ is connected and $f_5$ is nonseparable by Lemma 1.3(3).
In all four cases $L \le 9 < 48 \cdot 2^{\log_{10} 320}$.

Now fix any integer $d \ge 6$. Let $g \ge 1$ be the smallest integer such that
$$5 g + 10^g \ge d,$$
and set $r := d - 5 g$. We check $1 \le r \le 10^g$: for $g = 1$ ($6 \le d \le 15$), $r = d - 5 \in \{1, \dots, 10\}$; for $g \ge 2$, minimality of $g$ gives $d > 5(g - 1) + 10^{g - 1}$, so $r > 10^{g - 1} - 5 \ge 5 \ge 1$ and $r \le 10^g$.

Partition $[d]$ into $g$ blocks $H_1, \dots, H_g$ of $5$ hub coordinates each ($H = \bigsqcup_{m=1}^g H_m$, $|H| = 5g$) and $r$ private coordinates $(y_\sigma)_{\sigma \in \mathcal{F}}$ indexed by an arbitrary subset $\mathcal{F} \subseteq \prod_{m=1}^g \binom{H_m}{2}$ of size $|\mathcal{F}| = r$. For each $\sigma = (A_1, \dots, A_g) \in \prod_{m=1}^g \binom{H_m}{2}$, put $S_\sigma := \bigcup_{m=1}^g A_m \subset H$ and $S_\sigma^c := H \setminus S_\sigma$. Define $f_d : \mathbb{R}^d \to \mathbb{R}$ by
$$f_d(x_H, y) := \sum_{\sigma \in \mathcal{F}} \Big(\min\!\big(y_\sigma,\, \min_{i \in S_\sigma} x_i\big) - \max_{j \in S_\sigma^c} x_j\Big)^+.$$

**Continuity and nonseparability.**
Clearly $f_d$ is continuous with $f_d(0) = 0$. For any $U \subseteq [d]$, evaluating the $\sigma$-summand at $\mathbf{1}_U$ yields $1$ if $U \cap H = S_\sigma$ and $y_\sigma \in U$, and $0$ otherwise. Hence for each $\sigma \in \mathcal{F}$, every $i \in S_\sigma$ satisfies $K_{y_\sigma, i}^{f_d}(S_\sigma \setminus \{i\}) = -1 \ne 0$, and every $j \in S_\sigma^c$ satisfies $K_{y_\sigma, j}^{f_d}(S_\sigma) = 1 \ne 0$. Thus $G_{f_d}$ contains the complete bipartite graph between $H$ and $\{y_\sigma : \sigma \in \mathcal{F}\}$. Since $|H| = 5g \ge 5$ and $r \ge 1$, $G_{f_d}$ is connected, so $f_d$ is nonseparable by Lemma 1.3(3).

**Comparison tree construction and correctness (all inputs, ties included).**
Build $T_d$ as follows:
1. Run the $80$-leaf tree $T_5$ of Lemma 5.1 sequentially on each of the $g$ blocks $H_1, \dots, H_g$. This yields a tree with $80^g$ leaves; by Lemma 5.1(2), every $\sigma = (A_1, \dots, A_g) \in \prod_{m=1}^g \binom{H_m}{2}$ occurs at exactly $8^g$ leaves, and at each such leaf we have identified $u_m \in A_m$ and $v_m \in H_m \setminus A_m$ such that $x_{u_m} = \min_{i \in A_m} x_i \ge \max_{j \in H_m \setminus A_m} x_j = x_{v_m}$ for every $m \in [g]$.
2. For any $\sigma' = (A'_1, \dots, A'_g) \ne \sigma$, there exists $m \in [g]$ with $A'_m \ne A_m$. Because $|A'_m| = |A_m| = 2$, there exist $a \in A'_m \setminus A_m = A'_m \cap (H_m \setminus A_m)$ and $b \in A_m \setminus A'_m = A_m \cap (H_m \setminus A'_m)$, whence
   $$\min_{i \in S_{\sigma'}} x_i \le x_a \le x_{v_m} \le x_{u_m} \le x_b \le \max_{j \in S_{\sigma'}^c} x_j.$$
   Therefore every $\sigma' \ne \sigma$ summand of $f_d$ vanishes identically at every point reaching this leaf (ties included).
3. At each leaf of Stage 1 with tuple $\sigma$:
   - If $\sigma \notin \mathcal{F}$, output the constant function $0$ ($1$ leaf).
   - If $\sigma \in \mathcal{F}$, find a minimizing block index $m_* \in \arg\min_{m \in [g]} x_{u_m}$ via a sequential scan of $g - 1$ comparisons ($2^{g - 1}$ branches: initialize $m_* = 1$ and update $m_* \leftarrow m$ whenever $x_{u_m} < x_{u_{m_*}}$ for $m = 2, \dots, g$) and a maximizing block index $m^* \in \arg\max_{m \in [g]} x_{v_m}$ via a sequential scan of $g - 1$ comparisons ($2^{g - 1}$ branches: initialize $m^* = 1$ and update $m^* \leftarrow m$ whenever $x_{v_{m^*}} < x_{v_m}$ for $m = 2, \dots, g$), and set the hub coordinate indices $u := u_{m_*} \in S_\sigma$ and $v := v_{m^*} \in S_\sigma^c$. This produces $4^{g - 1}$ branches on which $x_u = \min_{m \in [g]} x_{u_m} = \min_{i \in S_\sigma} x_i$ and $x_v = \max_{m \in [g]} x_{v_m} = \max_{j \in S_\sigma^c} x_j$. On each of these $4^{g - 1}$ branches, attach a $4$-leaf subtree evaluating $(\min(y_\sigma, x_u) - x_v)^+$: test $x_u < x_v$ (left: $0$), else test $y_\sigma < x_v$ (left: $0$), else test $y_\sigma < x_u$ (left: $y_\sigma - x_v$; right: $x_u - x_v$). (For $g = 1$, $m_* = m^* = 1$ gives $u = u_1$ and $v = v_1$, and $x_u = x_{u_1} \ge x_{v_1} = x_v$ already holds, so the test $x_u < x_v$ may be omitted, using $3$ leaves.)

Thus $T_d$ computes $f_d$ everywhere on $\mathbb{R}^d$ (including all ties), and its total leaf count is
$$L(T_d) \le r \cdot 8^g \cdot 4^g + (10^g - r) \cdot 8^g = r(32^g - 8^g) + 80^g < d \cdot 32^g + 80^g.$$
For $g = 1$ ($6 \le d \le 15$), $L(T_d) = 24 r + 8(10 - r) = 16 r + 80 = 16 d < 48\, d^{\log_{10} 320}$ (since $6^{\log_{10} 320 - 1} = 6^{1.505\dots} > 14 > 1$).
For $g \ge 2$ ($d \ge 16$), minimality of $g$ gives $d > 5(g - 1) + 10^{g - 1} > 10^{g - 1}$, so $10^g < 10 d$. Raising to the powers $\log_{10} 32$ and $\log_{10} 80$ yields
$$32^g = (10^g)^{\log_{10} 32} < 32\, d^{\log_{10} 32}, \qquad 80^g = (10^g)^{\log_{10} 80} < 80\, d^{\log_{10} 80}.$$
Since $1 + \log_{10} 32 = \log_{10} 320$ and $\log_{10} 320 - \log_{10} 80 = \log_{10} 4 > 0.602$, for every $d \ge 16$ we have $d^{\log_{10} 4} \ge 16^{0.602} > 5.3$, whence $80 / d^{\log_{10} 4} < 16$ and therefore
$$L(T_d) < 32\, d^{\log_{10} 320} + 80\, d^{\log_{10} 80} < (32 + 16)\, d^{\log_{10} 320} = 48\, d^{\log_{10} 320}.$$
Finally, $\log_{10} 320 = 2 + \log_{10} 3.2 < 2.5052$ (as $3.2 < 10^{0.5052} \approx 3.20037$). Combining this with Theorems 1 and 2 completes the proof of Theorem 4. $\blacksquare$

