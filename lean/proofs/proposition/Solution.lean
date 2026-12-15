import Target

open Finset Matrix
open scoped BigOperators

private theorem CN.hermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (wishpoolCNMatrix G).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro i j
  simp [wishpoolCNMatrix, eq_comm, and_comm, and_left_comm]

private theorem CN.diag_zero {n : ℕ} (G : SimpleGraph (Fin n)) :
    (wishpoolCNMatrix G).trace = 0 := by
  simp [Matrix.trace, wishpoolCNMatrix]

private theorem CN.decompose {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    wishpoolCNMatrix G =
      G.adjMatrix ℝ * G.adjMatrix ℝ - Matrix.diagonal (fun i => (G.degree i : ℝ)) := by
  classical
  ext i j
  by_cases h : i = j
  · subst j
    simp [wishpoolCNMatrix, G.adjMatrix_mul_self_apply_self]
  · simp only [wishpoolCNMatrix, ite_eq_right h, Matrix.sub_apply,
      Matrix.diagonal_apply_ne _ h, sub_zero, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    simp only [G.adj_comm _ j, ite_mul, one_mul, zero_mul, ← ite_and,
      ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    apply congrArg (fun s : Finset (Fin n) => (s.card : ℝ))
    ext k
    simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun hk => hk.2.2, fun hk => ⟨?_, ?_, hk⟩⟩
    · rintro rfl
      exact G.irrefl hk.1
    · rintro rfl
      exact G.irrefl hk.2

private theorem CN.entries {n : ℕ} (G : SimpleGraph (Fin n)) (i j : Fin n) :
    0 ≤ wishpoolCNMatrix G i j ∧ wishpoolCNMatrix G i j ≤ (n - 2 : ℕ) := by
  classical
  by_cases hij : i = j
  · simp [wishpoolCNMatrix, hij]
  · simp only [wishpoolCNMatrix, ite_eq_right hij]
    refine ⟨by positivity, ?_⟩
    exact_mod_cast
      (show (univ.filter fun k => k ≠ i ∧ k ≠ j ∧ G.Adj i k ∧ G.Adj j k).card ≤
          n - 2 from by
        have hsub : univ.filter (fun k => k ≠ i ∧ k ≠ j ∧ G.Adj i k ∧ G.Adj j k) ⊆
            ((univ : Finset (Fin n)).erase i).erase j := by
          intro k hk
          have hk' := (mem_filter.mp hk).2
          simp [hk'.1, hk'.2.1]
        calc
          _ ≤ (((univ : Finset (Fin n)).erase i).erase j).card := card_le_card hsub
          _ = _ := by
            rw [card_erase_of_mem (by simp [Ne.symm hij]), card_erase_of_mem (mem_univ i),
              card_univ, Fintype.card_fin]
            omega)

private theorem CN.row_bound {n : ℕ} (G : SimpleGraph (Fin n)) (i : Fin n) :
    ∑ j, wishpoolCNMatrix G i j ≤ ((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ) := by
  classical
  have hdiag : wishpoolCNMatrix G i i = 0 := by simp [wishpoolCNMatrix]
  have hsum := sum_erase_add univ (fun j => wishpoolCNMatrix G i j) (mem_univ i)
  rw [hdiag, add_zero] at hsum
  rw [← hsum]
  calc
    _ ≤ ∑ _j ∈ (univ : Finset (Fin n)).erase i, ((n - 2 : ℕ) : ℝ) :=
      sum_le_sum fun j _ => (CN.entries G i j).2
    _ = _ := by
      simp [card_erase_of_mem (mem_univ i), nsmul_eq_mul]

private theorem CN.eigen_lower {n : ℕ} (G : SimpleGraph (Fin n))
    (hC : (wishpoolCNMatrix G).IsHermitian) (i : Fin n) :
    -((n - 1 : ℕ) : ℝ) ≤ hC.eigenvalues i := by
  classical
  let d : ℝ := (n - 1 : ℕ)
  let A := G.adjMatrix ℝ
  let v : Fin n → ℝ := ⇑(hC.eigenvectorBasis i)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hC.eigenvectorBasis.orthonormal.ne_zero i)
  have hA : Aᴴ = A := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial]
    exact G.isSymm_adjMatrix.eq
  have hD : (Matrix.diagonal (fun j : Fin n => d - (G.degree j : ℝ))).PosSemidef :=
    Matrix.PosSemidef.diagonal fun j => sub_nonneg.mpr (by
      change (G.degree j : ℝ) ≤ ((n - 1 : ℕ) : ℝ)
      exact_mod_cast (show G.degree j ≤ n - 1 from by
        have h := G.degree_lt_card_verts j
        simp only [Fintype.card_fin] at h
        omega))
  have hP : (wishpoolCNMatrix G + d • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    convert (Matrix.posSemidef_conjTranspose_mul_self A).add hD using 1
    rw [hA, CN.decompose]
    ext j k
    by_cases h : j = k
    · subst k
      simp [A]
      ring
    · simp [A, h, Matrix.diagonal_apply_ne, Matrix.one_apply_ne]
  have hq := hP.dotProduct_mulVec_nonneg v
  have heig : wishpoolCNMatrix G *ᵥ v = hC.eigenvalues i • v :=
    hC.mulVec_eigenvectorBasis i
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, heig,
    ← add_smul, dotProduct_smul] at hq
  have hvq : 0 < star v ⬝ᵥ v := by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
    have hj' : v j ≠ 0 := hj
    change 0 < ∑ j, star v j * v j
    simp only [Pi.star_apply, star_trivial]
    exact sum_pos' (fun j _ => mul_self_nonneg _) ⟨j, mem_univ j, mul_self_pos.mpr hj'⟩
  change 0 ≤ (hC.eigenvalues i + d) * (star v ⬝ᵥ v) at hq
  have h := nonneg_of_mul_nonneg_left hq hvq
  change -d ≤ _
  linarith

private theorem CN.eigen_upper {n : ℕ} (G : SimpleGraph (Fin n))
    (hC : (wishpoolCNMatrix G).IsHermitian) (i : Fin n) :
    hC.eigenvalues i ≤ ((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ) := by
  classical
  let v : Fin n → ℝ := ⇑(hC.eigenvectorBasis i)
  have hv : v ≠ 0 := (WithLp.ofLp_eq_zero 2).ne.mpr (hC.eigenvectorBasis.orthonormal.ne_zero i)
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hv
  obtain ⟨k, _, hk⟩ := exists_max_image univ (fun k => |v k|) ⟨i, mem_univ i⟩
  have hkpos : 0 < |v k| := (abs_pos.mpr (show v j ≠ 0 from hj)).trans_le (hk j (mem_univ j))
  have he := congrFun (hC.mulVec_eigenvectorBasis i) k
  change (∑ j, wishpoolCNMatrix G k j * v j) = hC.eigenvalues i * v k at he
  apply le_of_mul_le_mul_right _ hkpos
  calc
    _ ≤ |hC.eigenvalues i| * |v k| := mul_le_mul_of_nonneg_right (le_abs_self _) hkpos.le
    _ = |∑ j, wishpoolCNMatrix G k j * v j| := by rw [he, abs_mul]
    _ ≤ ∑ j, |wishpoolCNMatrix G k j * v j| := abs_sum_le_sum_abs ..
    _ ≤ ∑ j, wishpoolCNMatrix G k j * |v k| := by
      apply sum_le_sum
      intro j hj
      rw [abs_mul, abs_of_nonneg (CN.entries G k j).1]
      exact mul_le_mul_of_nonneg_left (hk j hj) (CN.entries G k j).1
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (CN.row_bound G k) hkpos.le

private theorem CN.sum_signs {n : ℕ} (e : Fin n → ℝ) (hz : ∑ i, e i = 0) :
    (∑ i, |e i|) = 2 * (∑ i ∈ univ.filter (fun i => 0 < e i), e i) ∧
    (∑ i, |e i|) = 2 * (∑ i ∈ univ.filter (fun i => ¬0 < e i), -e i) := by
  classical
  let p := univ.filter (fun i => 0 < e i)
  let q := univ.filter (fun i => ¬0 < e i)
  have h₁ := sum_filter_add_sum_filter_not univ (fun i => 0 < e i) e
  have h₂ := sum_filter_add_sum_filter_not univ (fun i => 0 < e i) (fun i => |e i|)
  change (∑ i ∈ p, e i) + (∑ i ∈ q, e i) = _ at h₁
  change (∑ i ∈ p, |e i|) + (∑ i ∈ q, |e i|) = _ at h₂
  have hp : (∑ i ∈ p, |e i|) = ∑ i ∈ p, e i :=
    sum_congr rfl fun i hi => abs_of_pos (mem_filter.mp hi).2
  have hq : (∑ i ∈ q, |e i|) = -(∑ i ∈ q, e i) := by
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun i hi => abs_of_nonpos (le_of_not_gt (mem_filter.mp hi).2)
  rw [hp, hq] at h₂
  rw [hz] at h₁
  constructor
  · change (∑ i, |e i|) = 2 * (∑ i ∈ p, e i)
    linarith
  · change (∑ i, |e i|) = 2 * (∑ i ∈ q, -e i)
    rw [sum_neg_distrib]
    linarith

private theorem CN.energy_eq {n : ℕ} (G : SimpleGraph (Fin n))
    (hC : (wishpoolCNMatrix G).IsHermitian) :
    wishpoolCNEnergy G = ∑ i, |hC.eigenvalues i| := by
  classical
  unfold wishpoolCNEnergy
  dsimp only
  rw [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

private theorem CN.energy_upper {n : ℕ} (G : SimpleGraph (Fin n)) :
    wishpoolCNEnergy G ≤ 2 * (((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ)) := by
  classical
  let hC : (wishpoolCNMatrix G).IsHermitian := CN.hermitian G
  let e := hC.eigenvalues
  have hz : ∑ i, e i = 0 := hC.trace_eq_sum_eigenvalues.symm.trans (CN.diag_zero G)
  let p := univ.filter (fun i => 0 < e i)
  let q := univ.filter (fun i => ¬0 < e i)
  rw [CN.energy_eq G hC]
  change (∑ i, |e i|) ≤ _
  rcases CN.sum_signs e hz with ⟨hp, hq⟩
  by_cases hp1 : p.card ≤ 1
  · rw [hp]
    gcongr
    calc
      _ ≤ ∑ _i ∈ p, ((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ) :=
        sum_le_sum fun i _ => CN.eigen_upper G hC i
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        exact mul_le_of_le_one_left (by positivity) (by exact_mod_cast hp1)
  · rw [hq]
    have hcard : q.card ≤ n - 2 := by
      have h := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
        (fun i => 0 < e i)
      change p.card + q.card = _ at h
      simp only [card_univ, Fintype.card_fin] at h
      omega
    gcongr
    calc
      _ ≤ ∑ _i ∈ q, ((n - 1 : ℕ) : ℝ) :=
        sum_le_sum fun i _ => neg_le.mp (CN.eigen_lower G hC i)
      _ ≤ _ := by
        simp only [sum_const, nsmul_eq_mul]
        rw [mul_comm (q.card : ℝ)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hcard) (by positivity)

private theorem CN.complete_lower {n : ℕ} (hn : 2 ≤ n) :
    2 * (((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ)) ≤
      wishpoolCNEnergy (⊤ : SimpleGraph (Fin n)) := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  let C := wishpoolCNMatrix G
  let hC : C.IsHermitian := CN.hermitian G
  let L : ℝ := ((n - 1 : ℕ) : ℝ) * (n - 2 : ℕ)
  let v : Fin n → ℝ := fun _ => 1
  have hrow (i j : Fin n) (hij : i ≠ j) : C i j = ((n - 2 : ℕ) : ℝ) := by
    simp only [C, wishpoolCNMatrix, ite_eq_right hij]
    calc
      _ = ((((univ : Finset (Fin n)).erase i).erase j).card : ℝ) := by
        apply congrArg (fun s : Finset (Fin n) => (s.card : ℝ))
        ext k
        simp [G, SimpleGraph.top_adj, ne_comm, and_comm, and_left_comm]
      _ = _ := by
        rw [card_erase_of_mem (by simp [Ne.symm hij]), card_erase_of_mem (mem_univ i),
          card_univ, Fintype.card_fin]
        exact_mod_cast (show n - 1 - 1 = n - 2 by omega)
  have hv : v ≠ 0 := by
    intro h
    have := congrFun h (⟨0, by omega⟩ : Fin n)
    norm_num [v] at this
  have hmul : C *ᵥ v = L • v := by
    ext i
    change (∑ j, C i j * 1) = L * 1
    simp only [mul_one]
    have h := sum_erase_add univ (fun j => C i j) (mem_univ i)
    have hd : C i i = 0 := by simp [C, wishpoolCNMatrix]
    rw [hd, add_zero] at h
    rw [← h]
    calc
      _ = ∑ _j ∈ (univ : Finset (Fin n)).erase i, ((n - 2 : ℕ) : ℝ) :=
        sum_congr rfl fun j hj => hrow i j (mem_erase.mp hj).1.symm
      _ = _ := by simp [L, card_erase_of_mem (mem_univ i), nsmul_eq_mul]
  have hvec : Module.End.HasEigenvector C.toLin' L v := by
    refine Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv⟩
    exact hmul
  have he : L ∈ spectrum ℝ C := by
    rw [← Matrix.spectrum_toLin']
    exact (Module.End.hasEigenvalue_of_hasEigenvector hvec).mem_spectrum
  obtain ⟨i, hi⟩ := hC.spectrum_real_eq_range_eigenvalues ▸ he
  have hz : ∑ i, hC.eigenvalues i = 0 :=
    hC.trace_eq_sum_eigenvalues.symm.trans (CN.diag_zero G)
  rw [CN.energy_eq (⊤ : SimpleGraph (Fin n)) hC]
  change 2 * L ≤ ∑ i, |hC.eigenvalues i|
  rw [(CN.sum_signs hC.eigenvalues hz).1]
  gcongr
  by_cases hL : 0 < L
  · rw [← hi]
    apply single_le_sum
    · intro j hj
      exact (mem_filter.mp hj).2.le
    · simp [hi, hL]
  · exact (le_of_not_gt hL).trans (sum_nonneg fun j hj => (mem_filter.mp hj).2.le)

theorem wishpool_solution : wishpool_target_prop := by
  intro n G _
  by_cases hn : 2 ≤ n
  · exact (CN.energy_upper G).trans (CN.complete_lower hn)
  · have h : Subsingleton (Fin n) := ⟨fun i j => Fin.ext (by omega)⟩
    have hG : G = ⊤ := by
      ext i j
      have hij := h.elim i j
      subst j
      simp
    rw [hG]
