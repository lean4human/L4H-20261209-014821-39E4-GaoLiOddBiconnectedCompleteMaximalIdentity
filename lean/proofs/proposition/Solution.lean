import Target
import Mathlib

open scoped BigOperators

/-- Three copies of a five-vertex clique with the terminal edge removed.
The right terminal of each copy is joined to the next left terminal. -/
private def GaoLiRing.adj (u v : Fin 15) : Prop :=
  u ≠ v ∧
    ((u.val / 5 = v.val / 5 ∧ ¬ (u.val % 5 = 0 ∧ v.val % 5 = 4) ∧
        ¬ (u.val % 5 = 4 ∧ v.val % 5 = 0)) ∨
      (u.val % 5 = 4 ∧ v = u + 1) ∨ (v.val % 5 = 4 ∧ u = v + 1))

private instance GaoLiRing.decAdj (u v : Fin 15) : Decidable (GaoLiRing.adj u v) := by
  unfold GaoLiRing.adj
  infer_instance

private def GaoLiRing.graph : SimpleGraph (Fin 15) where
  Adj := GaoLiRing.adj
  symm.symm := by
    intro u v
    unfold GaoLiRing.adj
    tauto
  loopless.irrefl := fun _ h => h.1 rfl

private instance GaoLiRing.decGraph : DecidableRel GaoLiRing.graph.Adj := GaoLiRing.decAdj

private theorem GaoLiRing.cycle_le : SimpleGraph.cycleGraph 15 ≤ GaoLiRing.graph := by
  change ∀ u v : Fin 15, (SimpleGraph.cycleGraph 15).Adj u v → GaoLiRing.adj u v
  decide +kernel

private def GaoLiRing.distance (s v : Fin 15) : ℕ := (v - (s + 1)).val

private theorem GaoLiRing.predecessor : ∀ s v : Fin 15,
    v ≠ s → v ≠ s + 1 →
    v - 1 ≠ s ∧ GaoLiRing.adj v (v - 1) ∧
      GaoLiRing.distance s (v - 1) < GaoLiRing.distance s v := by
  decide +kernel

private theorem GaoLiRing.deleted_connected (s : Fin 15) :
    (GaoLiRing.graph.induce {v | v ≠ s}).Connected := by
  let root : {v : Fin 15 // v ≠ s} := ⟨s + 1, by
    have h : ∀ s : Fin 15, s + 1 ≠ s := by decide +kernel
    exact h s⟩
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨root, fun v => ?_⟩
  apply SimpleGraph.Reachable.symm
  generalize hd : GaoLiRing.distance s v.val = n
  induction n using Nat.strong_induction_on generalizing v with
  | h n ih =>
    by_cases e : v.val = s + 1
    · have hroot : v = root := Subtype.ext e
      exact hroot ▸ SimpleGraph.Reachable.rfl
    · obtain ⟨hns, hadj, hlt⟩ := GaoLiRing.predecessor s v.val v.prop e
      let p : {v : Fin 15 // v ≠ s} := ⟨v.val - 1, hns⟩
      exact (SimpleGraph.Adj.reachable (show (GaoLiRing.graph.induce {v | v ≠ s}).Adj v p
        from hadj)).trans (ih _ (hd ▸ hlt) p rfl)

/-- Potentials for a terminal sink and an interior sink in the first block. -/
private def GaoLiRing.terminal : List ℤ :=
  [0, 8, 8, 8, 13, 25, 28, 28, 28, 28, 25, 23, 23, 23, 18]

private def GaoLiRing.interior : List ℤ :=
  [12, 0, 9, 9, 12, 27, 31, 31, 31, 32, 32, 31, 31, 31, 27]

/-- Rotate the sink block to the first block. Reflect for the right terminal,
or exchange the two interior labels when the sink is not label one. -/
private def GaoLiRing.potential (s v : Fin 15) : ℤ :=
  let localSink := s.val % 5
  let u := v - Fin.ofNat 15 (5 * (s.val / 5))
  if localSink = 0 then GaoLiRing.terminal[u.val]?.getD 0
  else if localSink = 4 then GaoLiRing.terminal[(4 - u : Fin 15).val]?.getD 0
  else
    let i := if u.val = localSink then 1 else if u.val = 1 then localSink else u.val
    GaoLiRing.interior[i]?.getD 0

private theorem GaoLiRing.potential_zero : ∀ s : Fin 15, GaoLiRing.potential s s = 0 := by
  decide +kernel

private theorem GaoLiRing.degree : ∀ v : Fin 15, GaoLiRing.graph.degree v = 4 := by
  decide +kernel

private def GaoLiRing.entry (v w : Fin 15) : ℤ :=
  (if v = w then 4 else 0) - (if GaoLiRing.adj v w then 1 else 0)

private theorem GaoLiRing.rows : ∀ s v : Fin 15, v ≠ s →
    (∑ w : Fin 15, GaoLiRing.entry v w * GaoLiRing.potential s w) = 3 := by
  have checked : ∀ s v : Fin 15, v ≠ s →
      (List.ofFn (fun w : Fin 15 => GaoLiRing.entry v w * GaoLiRing.potential s w)).sum = 3 := by
    decide +kernel
  simpa only [List.sum_ofFn] using checked

private theorem GaoLiRing.entry_eq (v w : Fin 15) :
    GaoLiRing.graph.lapMatrix ℤ v w = GaoLiRing.entry v w := by
  rw [SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply]
  change (if v = w then (GaoLiRing.graph.degree v : ℤ) else 0) -
    (if GaoLiRing.adj v w then 1 else 0) = GaoLiRing.entry v w
  rw [GaoLiRing.degree]
  rfl

private theorem GaoLiRing.maximal (s : Fin 15) : gaoLiMaximalIdentityAt GaoLiRing.graph s := by
  have verified : ∃ f : {w : Fin 15 // w ≠ s} → ℤ,
      ∀ v : {v : Fin 15 // v ≠ s},
        (∑ w : {w : Fin 15 // w ≠ s}, GaoLiRing.graph.lapMatrix ℤ v.val w.val * f w) =
          (GaoLiRing.graph.degree v.val : ℤ) - 1 := by
    refine ⟨fun w => GaoLiRing.potential s w.val, fun v => ?_⟩
    simp only [GaoLiRing.degree, GaoLiRing.entry_eq]
    change (∑ w : {w : Fin 15 // w ≠ s},
      GaoLiRing.entry v.val w.val * GaoLiRing.potential s w.val) = 3
    calc
      _ = ∑ w ∈ (Finset.univ : Finset (Fin 15)).filter (fun w => w ≠ s),
          GaoLiRing.entry v.val w * GaoLiRing.potential s w := by
        rw [← Finset.sum_subtype_eq_sum_filter, Finset.subtype_univ]
      _ = ∑ w : Fin 15, GaoLiRing.entry v.val w * GaoLiRing.potential s w := by
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro w _ hw
        have hws : w = s := by simpa using hw
        rw [hws, GaoLiRing.potential_zero, mul_zero]
      _ = 3 := GaoLiRing.rows s v.val v.prop
  unfold gaoLiMaximalIdentityAt
  convert verified using 1
  congr!

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hconn : gaoLiBiconnected GaoLiRing.graph :=
    ⟨SimpleGraph.connected_cycleGraph_add_one.mono GaoLiRing.cycle_le,
      GaoLiRing.deleted_connected⟩
  rcases h 15 GaoLiRing.graph (by decide) ⟨7, by decide⟩ hconn GaoLiRing.maximal with hIso | e
  · obtain ⟨iso⟩ := hIso
    have he := iso.degree_eq (0 : Fin 15)
    rw [GaoLiRing.degree, SimpleGraph.cycleGraph_degree_three_le] at he
    omega
  · have missing : ¬ GaoLiRing.adj 0 4 := by decide
    apply missing
    change GaoLiRing.graph.Adj 0 4
    rw [e]
    decide
