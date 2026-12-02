module

public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Sqrt
public import Mathlib.Tactic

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
open scoped BigOperators

/-- $H(n)$: the largest `k` such that every triangle-free graph on `n` vertices contains an
independent set on `k` vertices. -/
noncomputable def H (n : ℕ) : ℕ :=
  sSup {k | ∀ G : SimpleGraph (Fin n), G.CliqueFree 3 → ∃ s, G.IsNIndepSet k s}

private theorem bound_of_no_clique_subset {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (h : ∀ c, G.IsBigMaximalClique c → ¬ c ⊆ s) :
    cliqueTransversalNumber G ≤ n - s.card := by
  have ht : G.IsCliqueTransversal sᶜ := by
    intro c hc
    obtain ⟨v, hvc, hvs⟩ := Finset.not_subset.mp (h c hc)
    exact ⟨v, hvc, Finset.mem_compl.mpr hvs⟩
  calc
    cliqueTransversalNumber G ≤ (sᶜ : Finset (Fin n)).card := by
      unfold cliqueTransversalNumber
      exact Nat.sInf_le ⟨sᶜ, ht, rfl⟩
    _ = n - s.card := by rw [Finset.card_compl, Fintype.card_fin]

private theorem bound_of_indepSet {n : ℕ} (G : SimpleGraph (Fin n))
    (s : Finset (Fin n)) (hs : G.IsIndepSet (s : Set (Fin n))) :
    cliqueTransversalNumber G ≤ n - s.card := by
  apply bound_of_no_clique_subset G s
  intro c hc hsub
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hc.2
  exact hs (hsub hu) (hsub hv) huv (hc.1.1 hu hv huv)

theorem erdos_151.variants.cliqueFree_three (n : ℕ) (G : SimpleGraph (Fin n))
    (hG : G.CliqueFree 3) : cliqueTransversalNumber G ≤ n - H n := by
  let A : Set ℕ :=
    {k | ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 → ∃ s, F.IsNIndepSet k s}
  have hzero : 0 ∈ A := by
    intro F _
    refine ⟨∅, ⟨?_, rfl⟩⟩
    rw [Finset.coe_empty]
    exact Set.pairwise_empty _
  have hbounded : BddAbove A := by
    refine ⟨n, ?_⟩
    intro k hk
    have hbot : (⊥ : SimpleGraph (Fin n)).CliqueFree 3 :=
      SimpleGraph.cliqueFree_bot (by decide)
    obtain ⟨s, hs⟩ := hk (⊥ : SimpleGraph (Fin n)) hbot
    rw [← hs.card_eq]
    simpa only [Fintype.card_fin] using s.card_le_univ
  have hH : H n ∈ A := Nat.sSup_mem ⟨0, hzero⟩ hbounded
  obtain ⟨s, hs⟩ := hH G hG
  simpa only [hs.card_eq] using bound_of_indepSet G s hs.isIndepSet

theorem erdos_151.variants.sqrt_bound (n : ℕ) (G : SimpleGraph (Fin n)) :
    cliqueTransversalNumber G ≤ n - Nat.sqrt n := by
  classical
  let k := Nat.sqrt n
  by_cases hlarge : ∃ v : Fin n, k ≤ (G.neighborFinset v).card
  · obtain ⟨v, hv⟩ := hlarge
    calc
      cliqueTransversalNumber G ≤ n - (G.neighborFinset v).card := by
        apply bound_of_no_clique_subset G (G.neighborFinset v)
        intro c hc hsub
        have hins : G.IsClique ((insert v c : Finset (Fin n)) : Set (Fin n)) := by
          rw [Finset.coe_insert, SimpleGraph.isClique_insert]
          exact ⟨hc.1.1, fun u hu _ ↦ (G.mem_neighborFinset v u).mp (hsub hu)⟩
        have hback : insert v c ⊆ c := hc.1.2 hins (Finset.subset_insert v c)
        exact G.notMem_neighborFinset_self v (hsub (hback (Finset.mem_insert_self v c)))
      _ ≤ n - Nat.sqrt n := Nat.sub_le_sub_left hv n
  · obtain ⟨I, hI⟩ := SimpleGraph.maximumIndepSet_exists (G := G)
    let B (v : Fin n) : Finset (Fin n) := insert v (G.neighborFinset v)
    have hcover : Finset.univ ⊆ I.biUnion B := by
      intro u _
      by_contra hmiss
      have hout (v : Fin n) (hv : v ∈ I) : u ∉ B v :=
        fun hu ↦ hmiss (Finset.mem_biUnion.mpr ⟨v, hv, hu⟩)
      have huI : u ∉ I := fun hu ↦ hout u hu (Finset.mem_insert_self u _)
      have hins : G.IsIndepSet ((insert u I : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_insert, SimpleGraph.isIndepSet_iff, Set.pairwise_insert]
        refine ⟨hI.isIndepSet, ?_⟩
        intro v hv _
        have hnonadj : ¬ G.Adj v u := fun hvu ↦
          hout v hv (Finset.mem_insert_of_mem ((G.mem_neighborFinset v u).mpr hvu))
        exact ⟨fun huv ↦ hnonadj huv.symm, hnonadj⟩
      have hc := hI.maximum (insert u I) hins
      rw [Finset.card_insert_of_notMem huI] at hc
      omega
    have hsize (v : Fin n) : (B v).card ≤ k := by
      have hv : (G.neighborFinset v).card < k :=
        lt_of_not_ge (fun h ↦ hlarge ⟨v, h⟩)
      exact (Finset.card_insert_le v (G.neighborFinset v)).trans (Nat.succ_le_of_lt hv)
    have hcount : n ≤ I.card * k := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := by simp
        _ ≤ (I.biUnion B).card := Finset.card_le_card hcover
        _ ≤ ∑ v ∈ I, (B v).card := Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ I, k := Finset.sum_le_sum (fun v _ ↦ hsize v)
        _ = I.card * k := Finset.sum_const_nat (fun _ _ ↦ rfl)
    have hsquare : k * k ≤ I.card * k := (Nat.sqrt_le n).trans hcount
    have hk : k ≤ I.card := by
      apply le_of_not_gt
      intro hlt
      have hpos : 0 < k := lt_of_le_of_lt (Nat.zero_le I.card) hlt
      exact (not_lt_of_ge hsquare) (Nat.mul_lt_mul_of_pos_right hlt hpos)
    exact (bound_of_indepSet G I hI.isIndepSet).trans (Nat.sub_le_sub_left hk n)

end Erdos151