import Mathlib

/-- Each undirected edge is indexed once, from its smaller vertex to its larger vertex. -/
abbrev wishpoolSurfaceEdge {n : ℕ} (G : SimpleGraph (Fin n)) :=
  {e : Fin n × Fin n // e.1 < e.2 ∧ G.Adj e.1 e.2}

/-- A surface drawing uses distinct vertex points and a simple arc for every edge. -/
def wishpoolGraphEmbeds {X : Type} [TopologicalSpace X] {n : ℕ}
    (G : SimpleGraph (Fin n)) : Prop :=
  ∃ (point : Fin n → X) (arc : wishpoolSurfaceEdge G → unitInterval → X),
    Function.Injective point ∧
    (∀ e, Continuous (arc e) ∧ Function.Injective (arc e) ∧
      arc e 0 = point e.val.1 ∧ arc e 1 = point e.val.2) ∧
    (∀ e (t : unitInterval) (v : Fin n), t ≠ 0 → t ≠ 1 → arc e t ≠ point v) ∧
    (∀ e f, e ≠ f → ∀ t s, arc e t = arc f s →
      ∃ v, (v = e.val.1 ∨ v = e.val.2) ∧
        (v = f.val.1 ∨ v = f.val.2) ∧ arc e t = point v)

abbrev wishpoolTorus : Type := ↥(Metric.sphere (0 : ℂ) 1) × ↥(Metric.sphere (0 : ℂ) 1)

/-- Toroidal means genus one, as in Section 1 of the source paper. -/
def wishpoolIsToroidal {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  wishpoolGraphEmbeds (X := wishpoolTorus) G ∧
    ¬ wishpoolGraphEmbeds (X := ℝ × ℝ) G

noncomputable def wishpoolCNMatrix {V : Type} [Fintype V] (g : SimpleGraph V) :
    Matrix V V ℝ := by
  classical
  exact fun i j => if i = j then 0 else
    ((Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ g.Adj i k ∧ g.Adj j k)).card : ℝ)

private theorem wishpoolCNMatrixIsHermitian {V : Type} [Fintype V] (g : SimpleGraph V) :
    (wishpoolCNMatrix g).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  simp [wishpoolCNMatrix, eq_comm, and_comm, and_left_comm]

/-- The eigenvalue multiset has one entry per vertex, including repeated eigenvalues. -/
noncomputable def wishpoolCNEnergy {V : Type} [Fintype V] (g : SimpleGraph V) : ℝ := by
  classical
  let spectrum : Multiset ℝ := Finset.univ.val.map
    (RCLike.ofReal ∘ (wishpoolCNMatrixIsHermitian g).eigenvalues)
  exact (spectrum.map abs).sum

def wishpool_target_prop : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)), wishpoolIsToroidal G →
    wishpoolCNEnergy G ≤ wishpoolCNEnergy (⊤ : SimpleGraph (Fin n))
