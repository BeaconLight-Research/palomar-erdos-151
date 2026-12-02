# Erdős Problem 151 — Clique Transversal Bounds (Lean 4 / Mathlib)

A self-contained Lean 4 (`v4.35.0`) / Mathlib formalization closing two solved `sorry` targets
in [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/339eb89fa3ccad70e71e864ec31b33ec5810345e/FormalConjectures/ErdosProblems/151.lean)
(pinned commit `339eb89fa3ccad70e71e864ec31b33ec5810345e`):

1. **`Erdos151.erdos_151.variants.cliqueFree_three`**: For every triangle-free graph $G$ on $n$
   vertices, $\tau(G) \le n - H(n)$, where $\tau(G)$ is the clique transversal number (minimum
   size of a vertex set meeting every maximal clique of size $\ge 2$) and $H(n)$ is the largest
   $k$ such that every triangle-free graph on $n$ vertices has an independent set of size $k$.
2. **`Erdos151.erdos_151.variants.sqrt_bound`**: For every graph $G$ on $n$ vertices,
   $\tau(G) \le n - \lfloor\sqrt{n}\rfloor$.

## Proof Overview

- **Triangle-free bound (`cliqueFree_three`)**: The defining set of $H(n)$ is nonempty
  (contains $0$) and bounded above by $n$, so $H(n)$ belongs to it. Thus any triangle-free
  graph $G$ on $\mathrm{Fin}\,n$ admits an independent set $s$ of cardinality $H(n)$. Its
  complement $T = \mathrm{univ} \setminus s$ has cardinality $n - H(n)$ and intersects every
  clique of size $\ge 2$, giving $\tau(G) \le n - H(n)$.
- **General square-root bound (`sqrt_bound`)**: Let $k = \lfloor\sqrt{n}\rfloor$.
  - If some vertex $v$ has degree $\ge k$, then its open neighborhood $N(v)$ contains no
    maximal clique (any clique $c \subseteq N(v)$ can be strictly extended by inserting $v$).
    Hence $T = \mathrm{univ} \setminus N(v)$ is a clique transversal of size $n - \deg(v) \le n - k$.
  - Otherwise every vertex has degree $< k$, so a maximum independent set $I$ dominates all
    $n$ vertices via $\mathrm{univ} \subseteq \bigcup_{v \in I} (\{v\} \cup N(v))$, yielding
    $k^2 \le n \le |I| \cdot k$, hence $|I| \ge k$. Its complement $T = \mathrm{univ} \setminus I$
    is a clique transversal of size $n - |I| \le n - k$.

## Build & Verification

```bash
lake --wfail build Erdos151
lake --wfail build Solution
```

Both theorems compile with zero `sorry`, zero `native_decide`, and only standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## License

`Challenge.lean` reproduces upstream definitions and theorem statements under the Apache-2.0
License. All other files in this repository are licensed under the MIT License; see `LICENSE`.
