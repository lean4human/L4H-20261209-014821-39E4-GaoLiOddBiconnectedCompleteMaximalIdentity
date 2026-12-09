import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.LapMatrix

/-- A connected graph stays connected after any one vertex is deleted. -/
def gaoLiBiconnected {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  G.Connected ∧ ∀ v : Fin n, (G.induce {w : Fin n | w ≠ v}).Connected

/-- Deleting the sink row and column gives the reduced integer Laplacian.
The maximal stable configuration represents zero exactly when this equation has
an integer solution. -/
def gaoLiMaximalIdentityAt {n : ℕ} (G : SimpleGraph (Fin n)) (s : Fin n) : Prop := by
  classical
  exact ∃ f : {v : Fin n // v ≠ s} → ℤ,
    ∀ v : {v : Fin n // v ≠ s},
      ∑ w : {w : Fin n // w ≠ s}, G.lapMatrix ℤ v.val w.val * f w =
        (G.degree v.val : ℤ) - 1

/-- Gao and Li, arXiv:2008.10079v1, Question 3.5. -/
def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)),
    1 < n → Odd n → gaoLiBiconnected G →
      (∀ s : Fin n, gaoLiMaximalIdentityAt G s) →
      Nonempty (G ≃g SimpleGraph.cycleGraph n) ∨ G = ⊤
