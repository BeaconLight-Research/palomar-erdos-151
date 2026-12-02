/-
Copyright 2026 The Formal Conjectures Authors.
Modifications Copyright 2026 Drew Garman / BeaconLight Research.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

The definitions `SimpleGraph.IsBigMaximalClique`, `SimpleGraph.IsCliqueTransversal`,
`SimpleGraph.cliqueTransversalNumber`, and `Erdos151.H`, together with the theorem
statements `Erdos151.erdos_151.variants.cliqueFree_three` and
`Erdos151.erdos_151.variants.sqrt_bound`, are reproduced verbatim from
`google-deepmind/formal-conjectures` (`FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean`
and `FormalConjectures/ErdosProblems/151.lean`, commit
`339eb89fa3ccad70e71e864ec31b33ec5810345e`, Apache-2.0). All other material in this
repository is licensed under the MIT License; see LICENSE.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Nat.Sqrt

/-!
# Erdős Problem 151 — Clique Transversal Bounds

This challenge module states the exact solved variants
`Erdos151.erdos_151.variants.cliqueFree_three` and `Erdos151.erdos_151.variants.sqrt_bound`
from `google-deepmind/formal-conjectures` (`FormalConjectures/ErdosProblems/151.lean`, commit
`339eb89fa3ccad70e71e864ec31b33ec5810345e`), using only Mathlib imports.

*References:*
- P. Erdős, *Problems and results in combinatorial analysis and graph theory*,
  Discrete Math. **72** (1988), 81–92.
- P. Erdős, T. Gallai, and Zs. Tuza, *Covering the cliques of a graph with vertices*,
  Discrete Math. **108** (1992), 279–289.
- Erdős Problems, Problem 151, https://www.erdosproblems.com/151.
-/

@[expose] public section

namespace SimpleGraph

/-- `s` is a maximal clique of `G` with at least two vertices. -/
def IsBigMaximalClique {V : Type*} (G : SimpleGraph V) (s : Finset V) : Prop :=
  Maximal (fun t : Finset V ↦ G.IsClique (t : Set V)) s ∧ 2 ≤ s.card

/-- `T` meets every maximal clique of `G` with at least two vertices. -/
def IsCliqueTransversal {V : Type*} (G : SimpleGraph V) (T : Finset V) : Prop :=
  ∀ s, G.IsBigMaximalClique s → ∃ v ∈ s, v ∈ T

/-- The clique transversal number $\tau(G)$: the minimal number of vertices that meet every
maximal clique of `G` with at least two vertices, so isolated vertices are not counted. -/
noncomputable def cliqueTransversalNumber {V : Type*} (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ T : Finset V, G.IsCliqueTransversal T ∧ T.card = k}

end SimpleGraph

namespace Erdos151

open SimpleGraph

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

/--
If $G$ is triangle-free, then $\tau(G)\leq n-H(n)$: the complement of an independent set meets
every edge.
-/
theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  sorry

/--
It is easy to see that $\tau(G)\leq n-\sqrt{n}$. We state this with $\lfloor\sqrt{n}\rfloor$:
with the real square root the bound fails for a single edge ($n = 2$, $\tau = 1$).
-/
theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  sorry

end Erdos151
