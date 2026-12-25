import Mathlib
import Target

private lemma posSemidef_eq_gram {V : Type} [Fintype V] [DecidableEq V]
    {X : Matrix V V ℝ} (hX : X.PosSemidef) :
    ∃ R : Matrix V V ℝ, ∀ i j, X i j = ∑ t : V, R t i * R t j := by
  let hH := hX.isHermitian
  let U : Matrix V V ℝ := (hH.eigenvectorUnitary : Matrix V V ℝ)
  let D : Matrix V V ℝ := Matrix.diagonal (fun t => Real.sqrt (hH.eigenvalues t))
  let R : Matrix V V ℝ := D * U.conjTranspose
  refine ⟨R, fun i j => ?_⟩
  have hspec := hH.spectral_theorem
  have hD : D * D = Matrix.diagonal hH.eigenvalues := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    ext t
    exact Real.mul_self_sqrt (hX.eigenvalues_nonneg t)
  have hD_herm : D.conjTranspose = D := by
    ext a b
    by_cases hab : a = b
    · subst hab; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, hab, Ne.symm hab]
  have hXeq : X = R.conjTranspose * R := by
    have hRconj : R.conjTranspose = U * D := by
      simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hD_herm]
    rw [hRconj]
    calc
      X = U * Matrix.diagonal hH.eigenvalues * U.conjTranspose := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hspec
      _ = U * (D * D) * U.conjTranspose := by rw [hD]
      _ = (U * D) * (D * U.conjTranspose) := by simp [Matrix.mul_assoc]
      _ = (U * D) * R := rfl
  have hij := congrArg (fun M : Matrix V V ℝ => M i j) hXeq
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using hij

private lemma gram_posSemidef {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V]
    (f : ι → V → ℝ) :
    (Matrix.of (fun i j : ι => ∑ t : V, f i t * f j t)).PosSemidef := by
  let A : Matrix V ι ℝ := Matrix.of (fun t i => f i t)
  have hEq : Matrix.of (fun i j : ι => ∑ t : V, f i t * f j t) = A.conjTranspose * A := by
    ext i j
    simp [A, Matrix.mul_apply]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

private def thetaBlock {V : Type} (x : V → ℝ) (Y : Matrix V V ℝ) :
    Matrix (Option V) (Option V) ℝ :=
  Matrix.of (fun a b : Option V =>
    match a, b with
    | none, none => (1 : ℝ)
    | none, some j => x j
    | some i, none => x i
    | some i, some j => Y i j)

private lemma thetaBlock_quad {V : Type} [Fintype V] (x : V → ℝ) (Y : Matrix V V ℝ)
    (f : Option V → ℝ) :
    dotProduct (star f) (Matrix.mulVec (thetaBlock x Y) f) =
      (f none) ^ 2 + 2 * f none * (∑ i : V, x i * f (some i)) +
        ∑ i : V, ∑ j : V, f (some i) * Y i j * f (some j) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_option, star_trivial, thetaBlock,
    Matrix.of_apply]
  have h1 : f none * (1 * f none + ∑ j : V, x j * f (some j)) =
      (f none) ^ 2 + f none * ∑ j : V, x j * f (some j) := by ring
  have h2 : ∑ i : V, f (some i) * (x i * f none + ∑ j : V, Y i j * f (some j)) =
      f none * (∑ i : V, x i * f (some i)) +
        ∑ i : V, ∑ j : V, f (some i) * Y i j * f (some j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_add, Finset.mul_sum]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun j _ => by ring
  rw [h1, h2]
  ring

private lemma thetaBlock_posSemidef_iff {V : Type} [Fintype V] [DecidableEq V]
    (x : V → ℝ) (Y : Matrix V V ℝ) :
    (thetaBlock x Y).PosSemidef ↔
      Y.IsHermitian ∧ ∀ f : Option V → ℝ,
        0 ≤ dotProduct (star f) (Matrix.mulVec (thetaBlock x Y) f) := by
  constructor
  · intro h
    refine ⟨?_, fun f => h.dotProduct_mulVec_nonneg f⟩
    ext i j
    have hij := congrArg (fun M : Matrix (Option V) (Option V) ℝ => M (some i) (some j)) h.1
    simpa [thetaBlock, Matrix.conjTranspose_apply] using hij
  · rintro ⟨hY, hq⟩
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ hq
    ext a b
    cases a with
    | none => cases b <;> simp [thetaBlock, Matrix.conjTranspose_apply]
    | some i =>
      cases b with
      | none => simp [thetaBlock, Matrix.conjTranspose_apply]
      | some j =>
        have hij := congrArg (fun M : Matrix V V ℝ => M i j) hY
        simpa [thetaBlock, Matrix.conjTranspose_apply] using hij

private lemma thetaBody_bounds {V : Type} [Fintype V] [DecidableEq V]
    {x : V → ℝ} {Y : Matrix V V ℝ}
    (hdiag : ∀ i, Y i i = x i) (hB : (thetaBlock x Y).PosSemidef) :
    (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧ ∀ i j, -1 ≤ Y i j ∧ Y i j ≤ 1 := by
  have hx : ∀ i, 0 ≤ x i ∧ x i ≤ 1 := by
    intro i
    have h0 : 0 ≤ Y i i := by
      simpa [thetaBlock] using hB.diag_nonneg (i := some i)
    have h0' : 0 ≤ x i := by rwa [hdiag i] at h0
    let f : Option V → ℝ := fun a => match a with
      | none => x i
      | some j => if j = i then -1 else 0
    have hf := hB.dotProduct_mulVec_nonneg f
    rw [thetaBlock_quad] at hf
    have hs1 : ∑ j : V, x j * f (some j) = -x i := by
      simp [f]
    have hs2 : ∑ a : V, ∑ b : V, f (some a) * Y a b * f (some b) = x i := by
      simp [f, hdiag i]
    rw [hs1, hs2] at hf
    refine ⟨h0', ?_⟩
    nlinarith
  refine ⟨hx, fun i j => ?_⟩
  by_cases hij : i = j
  · subst hij
    rw [hdiag i]
    exact ⟨by linarith [(hx i).1], (hx i).2⟩
  · have hsym : Y j i = Y i j := by
      have hH := (thetaBlock_posSemidef_iff x Y).mp hB |>.1
      have := congrArg (fun M : Matrix V V ℝ => M i j) hH
      simpa [Matrix.conjTranspose_apply] using this
    let fp : Option V → ℝ := fun a => match a with
      | none => 0
      | some t => (if t = i then 1 else 0) + (if t = j then 1 else 0)
    let fm : Option V → ℝ := fun a => match a with
      | none => 0
      | some t => (if t = i then 1 else 0) - (if t = j then 1 else 0)
    have hqp := hB.dotProduct_mulVec_nonneg fp
    have hqm := hB.dotProduct_mulVec_nonneg fm
    rw [thetaBlock_quad] at hqp hqm
    have hp_eval : ∑ a : V, ∑ b : V, fp (some a) * Y a b * fp (some b) =
        x i + x j + 2 * Y i j := by
      have : ∀ a : V, ∑ b : V, fp (some a) * Y a b * fp (some b) =
          fp (some a) * (Y a i + Y a j) := by
        intro a
        simp only [fp, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [this, fp, add_mul, Finset.sum_add_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdiag i, hdiag j, hsym]
      ring
    have hm_eval : ∑ a : V, ∑ b : V, fm (some a) * Y a b * fm (some b) =
        x i + x j - 2 * Y i j := by
      have : ∀ a : V, ∑ b : V, fm (some a) * Y a b * fm (some b) =
          fm (some a) * (Y a i - Y a j) := by
        intro a
        simp only [fm, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      simp_rw [this, fm, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true, hdiag i, hdiag j, hsym]
      ring
    simp only [fp, fm, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_mul,
      zero_add] at hqp hqm
    rw [hp_eval] at hqp
    rw [hm_eval] at hqm
    constructor <;> linarith [(hx i).2, (hx j).2]

private lemma thetaBody_convex {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Convex ℝ {x : V → ℝ | ∃ Y : Matrix V V ℝ,
      (∀ i, Y i i = x i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      (thetaBlock x Y).PosSemidef} := by
  rintro x1 ⟨Y1, hd1, ha1, hB1⟩ x2 ⟨Y2, hd2, ha2, hB2⟩ a b ha hb hab
  refine ⟨a • Y1 + b • Y2, ?_, ?_, ?_⟩
  · intro i
    simp [hd1 i, hd2 i]
  · intro i j hij
    simp [ha1 i j hij, ha2 i j hij]
  · have hEq : thetaBlock (a • x1 + b • x2) (a • Y1 + b • Y2) =
        a • thetaBlock x1 Y1 + b • thetaBlock x2 Y2 := by
      ext p q
      cases p <;> cases q <;> simp [thetaBlock, hab]
    rw [hEq]
    exact (hB1.smul ha).add (hB2.smul hb)

private lemma thetaBody_isClosed {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    IsClosed {x : V → ℝ | ∃ Y : Matrix V V ℝ,
      (∀ i, Y i i = x i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      (thetaBlock x Y).PosSemidef} := by
  let K : Set ((V → ℝ) × Matrix V V ℝ) :=
    {p | (∀ i, p.2 i i = p.1 i) ∧ (∀ i j, G.Adj i j → p.2 i j = 0) ∧
      (thetaBlock p.1 p.2).PosSemidef}
  have hProj : {x : V → ℝ | ∃ Y : Matrix V V ℝ,
      (∀ i, Y i i = x i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      (thetaBlock x Y).PosSemidef} = Prod.fst '' K := by
    ext x
    simp [K]
  rw [hProj]
  have hK_closed : IsClosed K := by
    have h1 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | ∀ i, p.2 i i = p.1 i} := by
      have : {p : (V → ℝ) × Matrix V V ℝ | ∀ i, p.2 i i = p.1 i} =
          ⋂ i : V, {p | p.2 i i = p.1 i} := by ext p; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_eq ?_ ?_
      · exact ((continuous_apply i).comp ((continuous_apply i).comp continuous_snd))
      · exact (continuous_apply i).comp continuous_fst
    have h2 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | ∀ i j, G.Adj i j → p.2 i j = 0} := by
      have : {p : (V → ℝ) × Matrix V V ℝ | ∀ i j, G.Adj i j → p.2 i j = 0} =
          ⋂ i : V, ⋂ j : V, ⋂ _ : G.Adj i j, {p | p.2 i j = 0} := by ext p; simp
      rw [this]
      refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ => ?_
      exact isClosed_eq ((continuous_apply j).comp ((continuous_apply i).comp continuous_snd))
        continuous_const
    have h3 : IsClosed {p : (V → ℝ) × Matrix V V ℝ | (thetaBlock p.1 p.2).PosSemidef} := by
      have hEq : {p : (V → ℝ) × Matrix V V ℝ | (thetaBlock p.1 p.2).PosSemidef} =
          (⋂ i : V, ⋂ j : V, {p | p.2 j i = p.2 i j}) ∩
          (⋂ f : Option V → ℝ,
            {p | 0 ≤ dotProduct (star f) (Matrix.mulVec (thetaBlock p.1 p.2) f)}) := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
          thetaBlock_posSemidef_iff]
        constructor
        · rintro ⟨hH, hq⟩
          refine ⟨fun i j => ?_, hq⟩
          have := congrArg (fun M : Matrix V V ℝ => M i j) hH
          simpa [Matrix.conjTranspose_apply] using this
        · rintro ⟨hH, hq⟩
          refine ⟨?_, hq⟩
          ext i j
          simpa [Matrix.conjTranspose_apply] using hH i j
      rw [hEq]
      refine IsClosed.inter ?_ ?_
      · refine isClosed_iInter fun i => isClosed_iInter fun j => isClosed_eq ?_ ?_
        · exact (continuous_apply i).comp ((continuous_apply j).comp continuous_snd)
        · exact (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
      · refine isClosed_iInter fun f => isClosed_le continuous_const ?_
        have hentry : ∀ i j : V,
            Continuous (fun p : (V → ℝ) × Matrix V V ℝ => p.2 i j) := fun i j =>
          (continuous_apply j).comp ((continuous_apply i).comp continuous_snd)
        have hcont : Continuous (fun p : (V → ℝ) × Matrix V V ℝ =>
            (f none) ^ 2 + 2 * f none * (∑ i : V, p.1 i * f (some i)) +
              ∑ i : V, ∑ j : V, f (some i) * p.2 i j * f (some j)) := by
          refine Continuous.add (Continuous.add continuous_const ?_) ?_
          · refine Continuous.mul continuous_const (continuous_finsetSum _ fun i _ => ?_)
            exact ((continuous_apply i).comp continuous_fst).mul continuous_const
          · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
            exact (continuous_const.mul (hentry i j)).mul continuous_const
        simpa only [thetaBlock_quad] using hcont
    have hKeq : K = {p | ∀ i, p.2 i i = p.1 i} ∩
        ({p | ∀ i j, G.Adj i j → p.2 i j = 0} ∩ {p | (thetaBlock p.1 p.2).PosSemidef}) := by
      ext p; simp [K]
    rw [hKeq]
    exact h1.inter (h2.inter h3)
  let Bbox : Set ((V → ℝ) × Matrix V V ℝ) :=
    (Set.univ.pi fun _ : V => Set.Icc (0 : ℝ) 1) ×ˢ
    (Set.univ.pi fun _ : V => Set.univ.pi fun _ : V => Set.Icc (-1 : ℝ) 1)
  have hBbox_compact : IsCompact Bbox :=
    (isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc)
  have hK_sub : K ⊆ Bbox := by
    rintro ⟨x, Y⟩ ⟨hd, _, hB⟩
    have hb := thetaBody_bounds hd hB
    exact ⟨fun i _ => hb.1 i, fun i _ j _ => hb.2 i j⟩
  exact ((hBbox_compact.of_isClosed_subset hK_closed hK_sub).image continuous_fst).isClosed

private lemma thetaBody_downward {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {z z' : V → ℝ}
    (hz : ∃ Y : Matrix V V ℝ, (∀ i, Y i i = z i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      (thetaBlock z Y).PosSemidef)
    (h0 : ∀ i, 0 ≤ z' i) (hle : ∀ i, z' i ≤ z i) :
    ∃ Y' : Matrix V V ℝ, (∀ i, Y' i i = z' i) ∧ (∀ i j, G.Adj i j → Y' i j = 0) ∧
      (thetaBlock z' Y').PosSemidef := by
  rcases hz with ⟨Y, hdiag, hadj, hB⟩
  let d : V → ℝ := fun i => if z i = 0 then 0 else z' i / z i
  have hd_mul : ∀ i, d i * z i = z' i := by
    intro i
    by_cases hzi : z i = 0
    · have hz'0 : z' i = 0 := le_antisymm (by linarith [hle i]) (h0 i)
      simp [d, hzi, hz'0]
    · simp [d, hzi, div_mul_cancel₀ _ hzi]
  have hd_le_one : ∀ i, d i ≤ 1 := by
    intro i
    by_cases hzi : z i = 0
    · simp [d, hzi]
    · have hzpos : 0 < z i := lt_of_le_of_ne (le_trans (h0 i) (hle i)) (Ne.symm hzi)
      simp only [d, hzi, ite_false]
      exact (div_le_one hzpos).mpr (hle i)
  let Y' : Matrix V V ℝ := Matrix.of (fun i j =>
    d i * d j * Y i j + if i = j then z' i - d i * d i * z i else 0)
  refine ⟨Y', ?_, ?_, ?_⟩
  · intro i
    simp [Y', hdiag i]
  · intro i j hij
    have hne : i ≠ j := G.ne_of_adj hij
    simp [Y', hadj i j hij, hne]
  · rw [thetaBlock_posSemidef_iff]
    have hH := (thetaBlock_posSemidef_iff z Y).mp hB |>.1
    refine ⟨?_, ?_⟩
    · ext i j
      have hsym : Y j i = Y i j := by
        have := congrArg (fun M : Matrix V V ℝ => M i j) hH
        simpa [Matrix.conjTranspose_apply] using this
      simp only [Y', Matrix.conjTranspose_apply, Matrix.of_apply, star_trivial, hsym]
      by_cases hij : i = j
      · subst hij; ring
      · have hji : j ≠ i := Ne.symm hij
        simp only [hij, hji, ite_false, add_zero]
        ring
    · intro f
      rw [thetaBlock_quad]
      let g : Option V → ℝ := fun a => match a with
        | none => f none
        | some i => d i * f (some i)
      have hBg := hB.dotProduct_mulVec_nonneg g
      rw [thetaBlock_quad] at hBg
      have hEq : (f none) ^ 2 + 2 * f none * (∑ i : V, z' i * f (some i)) +
          ∑ i : V, ∑ j : V, f (some i) * Y' i j * f (some j) =
          ((g none) ^ 2 + 2 * g none * (∑ i : V, z i * g (some i)) +
            ∑ i : V, ∑ j : V, g (some i) * Y i j * g (some j)) +
          ∑ i : V, (f (some i)) ^ 2 * (z' i - d i * d i * z i) := by
        have hsum1 : ∑ i : V, z' i * f (some i) = ∑ i : V, z i * g (some i) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [g]
          rw [← hd_mul i]
          ring
        have hsum2 : ∑ i : V, ∑ j : V, f (some i) * Y' i j * f (some j) =
            (∑ i : V, ∑ j : V, g (some i) * Y i j * g (some j)) +
            ∑ i : V, (f (some i)) ^ 2 * (z' i - d i * d i * z i) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have : ∀ j : V, f (some i) * Y' i j * f (some j) =
              g (some i) * Y i j * g (some j) +
              if i = j then (f (some i)) ^ 2 * (z' i - d i * d i * z i) else 0 := by
            intro j
            simp only [Y', Matrix.of_apply, g]
            by_cases hij : i = j
            · subst hij; simp; ring
            · simp [hij]; ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        rw [hsum1, hsum2]
        simp only [g]
        ring
      rw [hEq]
      have hrem : 0 ≤ ∑ i : V, (f (some i)) ^ 2 * (z' i - d i * d i * z i) := by
        refine Finset.sum_nonneg fun i _ => mul_nonneg (sq_nonneg _) ?_
        have h1 : d i * d i * z i = d i * z' i := by
          rw [mul_assoc, hd_mul i]
        rw [h1]
        nlinarith [hd_le_one i, h0 i]
      linarith

private lemma vartheta_gram_bound {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (k : ℝ) (u : V → NNReal)
    {X : Matrix V V ℝ} (hX : X.PosSemidef) (htr : X.trace = k)
    (hadj : ∀ i j, G.Adj i j → X i j = 0) :
    ∃ z : V → ℝ,
      (∃ Y : Matrix V V ℝ, (∀ i, Y i i = z i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
        (thetaBlock z Y).PosSemidef) ∧
      (∑ i : V, ∑ j : V, Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ)) ≤
        k * ∑ i : V, (u i : ℝ) * z i := by
  rcases posSemidef_eq_gram hX with ⟨R, hR⟩
  let v : V → ℝ := fun i => Real.sqrt (u i : ℝ)
  let a : V → V → ℝ := fun i t => R t i
  let d : V → ℝ := fun t => ∑ i : V, v i * a i t
  have hr_eq : (∑ i : V, ∑ j : V, v i * X i j * v j) = ∑ t : V, (d t) ^ 2 := by
    calc
      ∑ i : V, ∑ j : V, v i * X i j * v j
          = ∑ i : V, ∑ j : V, ∑ t : V, (v i * a i t) * (v j * a j t) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hR i j, Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun t _ => by simp [a]; ring
      _ = ∑ i : V, ∑ t : V, ∑ j : V, (v i * a i t) * (v j * a j t) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = ∑ t : V, ∑ i : V, ∑ j : V, (v i * a i t) * (v j * a j t) := Finset.sum_comm
      _ = ∑ t : V, (d t) ^ 2 := by
            refine Finset.sum_congr rfl fun t _ => ?_
            simp only [d, sq, Finset.sum_mul, Finset.mul_sum]
            exact Finset.sum_comm
  set r : ℝ := ∑ i : V, ∑ j : V, v i * X i j * v j
  have hr_nonneg : 0 ≤ r := by
    rw [hr_eq]
    exact Finset.sum_nonneg fun t _ => sq_nonneg _
  by_cases hr0 : r = 0
  · refine ⟨0, ⟨0, fun _ => rfl, fun _ _ _ => rfl, ?_⟩, ?_⟩
    · let f0 : Option V → Unit → ℝ := fun p _ => match p with
        | none => 1
        | some _ => 0
      have hEq : thetaBlock (0 : V → ℝ) (0 : Matrix V V ℝ) =
          Matrix.of (fun p q : Option V => ∑ t : Unit, f0 p t * f0 q t) := by
        ext p q
        cases p <;> cases q <;> simp [thetaBlock, f0]
      rw [hEq]
      exact gram_posSemidef f0
    · simp [hr0]
  · have hr_pos : 0 < r := lt_of_le_of_ne hr_nonneg (Ne.symm hr0)
    have hsqr_ne : Real.sqrt r ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hr_pos)
    let c : V → ℝ := fun t => d t / Real.sqrt r
    have hc_norm : ∑ t : V, c t * c t = 1 := by
      have : ∑ t : V, c t * c t = (∑ t : V, (d t) ^ 2) / (Real.sqrt r) ^ 2 := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun t _ => by simp only [c]; ring
      rw [this, ← hr_eq, Real.sq_sqrt hr_nonneg, div_self hr0]
    let normSq : V → ℝ := fun i => ∑ t : V, a i t * a i t
    have hnormSq_eq : ∀ i, normSq i = X i i := fun i => (hR i i).symm
    have hnormSq_nonneg : ∀ i, 0 ≤ normSq i := fun i =>
      Finset.sum_nonneg fun t _ => mul_self_nonneg _
    let ip : V → ℝ := fun i => ∑ t : V, c t * a i t
    have hip_zero : ∀ i, normSq i = 0 → ip i = 0 := by
      intro i h0
      have ha0 : ∀ t : V, a i t = 0 := by
        intro t
        have hsq : ∑ s : V, (a i s) ^ 2 = 0 := by
          simpa only [sq] using h0
        have := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => sq_nonneg (a i s))).mp hsq t
          (Finset.mem_univ t)
        exact sq_eq_zero_iff.mp this
      simp [ip, ha0]
    let b : V → V → ℝ := fun i t => if normSq i = 0 then 0 else (ip i / normSq i) * a i t
    let z : V → ℝ := fun i => if normSq i = 0 then 0 else (ip i) ^ 2 / normSq i
    let Y : Matrix V V ℝ := Matrix.of (fun i j => ∑ t : V, b i t * b j t)
    have hcb : ∀ i, ∑ t : V, c t * b i t = z i := by
      intro i
      by_cases h0 : normSq i = 0
      · simp [b, z, h0]
      · simp only [b, z, h0, ite_false]
        calc
          ∑ t : V, c t * (ip i / normSq i * a i t)
              = (ip i / normSq i) * ∑ t : V, c t * a i t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
          _ = (ip i) ^ 2 / normSq i := by
                change (ip i / normSq i) * ip i = (ip i) ^ 2 / normSq i
                ring
    have hbb : ∀ i, Y i i = z i := by
      intro i
      by_cases h0 : normSq i = 0
      · simp [Y, b, z, h0]
      · simp only [Y, Matrix.of_apply, b, z, h0, ite_false]
        calc
          ∑ t : V, (ip i / normSq i * a i t) * (ip i / normSq i * a i t)
              = (ip i / normSq i) ^ 2 * ∑ t : V, a i t * a i t := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun t _ => by ring
          _ = (ip i / normSq i) ^ 2 * normSq i := rfl
          _ = (ip i) ^ 2 / normSq i := by field_simp [h0]
    have hY_adj : ∀ i j, G.Adj i j → Y i j = 0 := by
      intro i j hij
      simp only [Y, Matrix.of_apply, b]
      by_cases hi : normSq i = 0
      · simp [hi]
      · by_cases hj : normSq j = 0
        · simp [hj]
        · simp only [hi, hj, ite_false]
          have hdot : ∑ t : V, a i t * a j t = 0 := by
            rw [← hR i j]
            exact hadj i j hij
          calc
            ∑ t : V, (ip i / normSq i * a i t) * (ip j / normSq j * a j t)
                = (ip i / normSq i) * (ip j / normSq j) * ∑ t : V, a i t * a j t := by
                  rw [Finset.mul_sum]
                  refine Finset.sum_congr rfl fun t _ => by ring
            _ = 0 := by rw [hdot, mul_zero]
    have hB : (thetaBlock z Y).PosSemidef := by
      let vec : Option V → V → ℝ := fun p => match p with
        | none => c
        | some i => b i
      have hEq : thetaBlock z Y =
          Matrix.of (fun p q : Option V => ∑ t : V, vec p t * vec q t) := by
        ext p q
        cases p with
        | none =>
          cases q with
          | none => simp [thetaBlock, vec, hc_norm]
          | some j => simp [thetaBlock, vec, hcb j]
        | some i =>
          cases q with
          | none =>
            simp only [thetaBlock, Matrix.of_apply, vec]
            have : ∑ t : V, b i t * c t = ∑ t : V, c t * b i t :=
              Finset.sum_congr rfl fun t _ => mul_comm _ _
            rw [this, hcb i]
          | some j => simp [thetaBlock, Y, vec]
      rw [hEq]
      exact gram_posSemidef vec
    refine ⟨z, ⟨Y, hbb, hY_adj, hB⟩, ?_⟩
    have hsum_vip : ∑ i : V, v i * ip i = Real.sqrt r := by
      calc
        ∑ i : V, v i * ip i
            = ∑ i : V, ∑ t : V, c t * (v i * a i t) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              simp only [ip, Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ => by ring
        _ = ∑ t : V, ∑ i : V, c t * (v i * a i t) := Finset.sum_comm
        _ = ∑ t : V, c t * d t := by
              refine Finset.sum_congr rfl fun t _ => ?_
              simp only [d, Finset.mul_sum]
        _ = (∑ t : V, (d t) ^ 2) / Real.sqrt r := by
              rw [Finset.sum_div]
              refine Finset.sum_congr rfl fun t _ => by simp only [c]; ring
        _ = r / Real.sqrt r := by rw [← hr_eq]
        _ = Real.sqrt r := by
              field_simp [hsqr_ne]
              exact (Real.sq_sqrt hr_nonneg).symm
    let f : V → ℝ := fun i => if normSq i = 0 then 0 else v i * ip i / Real.sqrt (normSq i)
    let g : V → ℝ := fun i => Real.sqrt (normSq i)
    have hfg : ∀ i, f i * g i = v i * ip i := by
      intro i
      by_cases h0 : normSq i = 0
      · simp [f, g, h0, hip_zero i h0]
      · have hpos : 0 < normSq i := lt_of_le_of_ne (hnormSq_nonneg i) (Ne.symm h0)
        have hsne : Real.sqrt (normSq i) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
        simp only [f, g, h0, ite_false]
        exact div_mul_cancel₀ _ hsne
    have hf2 : ∀ i, (f i) ^ 2 = (u i : ℝ) * z i := by
      intro i
      by_cases h0 : normSq i = 0
      · simp [f, z, h0]
      · simp only [f, z, h0, ite_false, div_pow, mul_pow, Real.sq_sqrt (hnormSq_nonneg i)]
        have hv2 : (v i) ^ 2 = (u i : ℝ) := Real.sq_sqrt (u i).2
        rw [hv2]
        ring
    have hg2 : ∑ i : V, (g i) ^ 2 = k := by
      calc
        ∑ i : V, (g i) ^ 2 = ∑ i : V, normSq i :=
          Finset.sum_congr rfl fun i _ => Real.sq_sqrt (hnormSq_nonneg i)
        _ = ∑ i : V, X i i := Finset.sum_congr rfl fun i _ => hnormSq_eq i
        _ = X.trace := rfl
        _ = k := htr
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    simp_rw [hfg, hf2] at hcs
    rw [hsum_vip, Real.sq_sqrt hr_nonneg, hg2] at hcs
    linarith

private lemma subgradient_of_monotoneGauge {V : Type} [Fintype V] [DecidableEq V]
    (κ : (V → NNReal) → ℝ)
    (hnonneg : ∀ x, 0 ≤ κ x)
    (hhom : ∀ (t : NNReal) (x : V → NNReal), κ (fun i => t * x i) = (t : ℝ) * κ x)
    (hsub : ∀ x y, κ (x + y) ≤ κ x + κ y)
    (hmono : ∀ x y, (∀ i, x i ≤ y i) → κ x ≤ κ y)
    (w : V → NNReal) :
    ∃ x : V → ℝ, (∀ i, 0 ≤ x i) ∧
      (∀ u : V → NNReal, ∑ i : V, (u i : ℝ) * x i ≤ κ u) ∧
      ∑ i : V, (w i : ℝ) * x i = κ w := by
  let posPart : (V → ℝ) → (V → NNReal) := fun z i => ⟨max (z i) 0, le_max_right _ _⟩
  let N : (V → ℝ) → ℝ := fun z => κ (posPart z)
  have hN_hom : ∀ (c : ℝ), 0 < c → ∀ z : V → ℝ, N (c • z) = c * N z := by
    intro c hc z
    let t : NNReal := ⟨c, le_of_lt hc⟩
    have hpos : posPart (c • z) = fun i => t * posPart z i := by
      ext i
      change max (c * z i) 0 = c * max (z i) 0
      rw [mul_max_of_nonneg _ _ (le_of_lt hc), mul_zero]
    simp only [N, hpos, hhom t (posPart z)]
    rfl
  have hN_sub : ∀ z1 z2 : V → ℝ, N (z1 + z2) ≤ N z1 + N z2 := by
    intro z1 z2
    have hle : ∀ i, posPart (z1 + z2) i ≤ (posPart z1 + posPart z2) i := by
      intro i
      change max (z1 i + z2 i) 0 ≤ max (z1 i) 0 + max (z2 i) 0
      exact max_le (add_le_add (le_max_left _ _) (le_max_left _ _))
        (add_nonneg (le_max_right _ _) (le_max_right _ _))
    exact (hmono _ _ hle).trans (hsub _ _)
  have hκ0 : κ 0 = 0 := by
    have := hhom 0 0
    have hzero : (fun i : V => (0 : NNReal) * (0 : V → NNReal) i) = 0 := by ext i; simp
    rw [hzero] at this
    simpa using this
  let wR : V → ℝ := fun i => (w i : ℝ)
  by_cases hw0 : wR = 0
  · refine ⟨0, fun _ => le_refl 0, fun u => by simp [hnonneg u], ?_⟩
    have hw_zero : w = 0 := by
      ext i
      have := congrFun hw0 i
      simpa [wR] using this
    simp [hw_zero, hκ0]
  · have hH : ∀ c : ℝ, c • wR = 0 → c • κ w = 0 := fun c hc =>
      (smul_eq_zero.mp hc).elim (fun hc0 => by rw [hc0, zero_smul]) fun h => absurd h hw0
    let f0 : (V → ℝ) →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' wR (κ w) hH
    have hf0_le : ∀ z : f0.domain, f0 z ≤ N z := by
      rintro ⟨z, hz⟩
      rcases Submodule.mem_span_singleton.mp hz with ⟨c, rfl⟩
      have hval : f0 ⟨c • wR, hz⟩ = c * κ w := by
        simpa [f0, smul_eq_mul] using LinearPMap.mkSpanSingleton'_apply wR (κ w) hH c hz
      rw [hval]
      by_cases hc : 0 ≤ c
      · let t : NNReal := ⟨c, hc⟩
        have hpos : posPart (c • wR) = fun i => t * w i := by
          ext i
          change max (c * (w i : ℝ)) 0 = c * (w i : ℝ)
          exact max_eq_left (mul_nonneg hc (w i).2)
        change c * κ w ≤ κ (posPart (c • wR))
        rw [hpos, hhom t w]
        exact le_refl _
      · push Not at hc
        have h1 : c * κ w ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (le_of_lt hc) (hnonneg w)
        exact le_trans h1 (hnonneg _)
    rcases exists_extension_of_le_sublinear f0 N hN_hom hN_sub hf0_le with ⟨g, hg_ext, hg_le⟩
    let x : V → ℝ := fun i => g (Pi.single (M := fun _ => ℝ) i (1 : ℝ))
    have hg_eq : ∀ z : V → ℝ, g z = ∑ i : V, z i * x i := by
      intro z
      have hz : z = ∑ i : V, z i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hz]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul]
    refine ⟨x, ?_, ?_, ?_⟩
    · intro i
      have hle := hg_le (-Pi.single (M := fun _ => ℝ) i (1 : ℝ))
      have hpos0 : posPart (-Pi.single (M := fun _ => ℝ) i (1 : ℝ)) = 0 := by
        ext j
        change max (-(Pi.single (M := fun _ => ℝ) i (1 : ℝ) j)) 0 = 0
        by_cases hji : j = i
        · subst hji; simp
        · simp [Pi.single_eq_of_ne hji]
      have hN0 : N (-Pi.single (M := fun _ => ℝ) i (1 : ℝ)) = 0 := by simp [N, hpos0, hκ0]
      rw [map_neg, hN0] at hle
      linarith
    · intro u
      have hle := hg_le (fun i => (u i : ℝ))
      rw [hg_eq] at hle
      have hpos : posPart (fun i => (u i : ℝ)) = u := by
        ext i
        change max (u i : ℝ) 0 = (u i : ℝ)
        exact max_eq_left (u i).2
      simpa [N, hpos] using hle
    · have hw_mem : wR ∈ f0.domain := Submodule.mem_span_singleton_self wR
      have hgw := hg_ext ⟨wR, hw_mem⟩
      rw [hg_eq] at hgw
      have hf0w : f0 ⟨wR, hw_mem⟩ = κ w :=
        LinearPMap.mkSpanSingleton'_apply_self wR (κ w) hH hw_mem
      simpa [wR, hf0w] using hgw

theorem wishpool_solution : wishpool_target_prop := by
  unfold wishpool_target_prop
  intro V _ _ G k hk0 hkn
  dsimp only
  set vartheta : (V → NNReal) → ℝ := fun w =>
    let v : V → ℝ := fun i => Real.sqrt (w i : ℝ)
    sSup {r : ℝ | ∃ X : Matrix V V ℝ,
      X.PosSemidef ∧ (1 - X).PosSemidef ∧ X.trace = k ∧
      (∀ i j, G.Adj i j → X i j = 0) ∧
      r = Finset.univ.sum (fun i => Finset.univ.sum (fun j => v i * X i j * v j))}
  set thetaBody : Set (V → ℝ) :=
    {x | ∃ Y : Matrix V V ℝ,
      (∀ i, Y i i = x i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
      (thetaBlock x Y).PosSemidef}
  set thetaFold : (V → NNReal) → ℝ := fun w =>
    sSup {r : ℝ | ∃ x : V → ℝ,
      (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
      (∃ y ∈ thetaBody, ∀ i, x i = k * y i) ∧
      r = Finset.univ.sum (fun i => (w i : ℝ) * x i)}
  set monotoneGauge : ((V → NNReal) → ℝ) → Prop := fun κ =>
    (∀ x, 0 ≤ κ x) ∧
    (∀ (t : NNReal) (x : V → NNReal), κ (fun i => t * x i) = (t : ℝ) * κ x) ∧
    (∀ x y, κ (x + y) ≤ κ x + κ y) ∧
    (∀ x y, (∀ i, x i ≤ y i) → κ x ≤ κ y)
  have h0_thetaBody : (0 : V → ℝ) ∈ thetaBody := by
    refine ⟨0, fun _ => rfl, fun _ _ _ => rfl, ?_⟩
    let f0 : Option V → Unit → ℝ := fun p _ => match p with
      | none => 1
      | some _ => 0
    have hEq : thetaBlock (0 : V → ℝ) (0 : Matrix V V ℝ) =
        Matrix.of (fun p q : Option V => ∑ t : Unit, f0 p t * f0 q t) := by
      ext p q
      cases p <;> cases q <;> simp [thetaBlock, f0]
    rw [hEq]
    exact gram_posSemidef f0
  have hthetaFold_bdd : ∀ w : V → NNReal,
      BddAbove {r : ℝ | ∃ x : V → ℝ,
        (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
        (∃ y ∈ thetaBody, ∀ i, x i = k * y i) ∧
        r = Finset.univ.sum (fun i => (w i : ℝ) * x i)} := by
    intro w
    refine ⟨∑ i : V, (w i : ℝ), ?_⟩
    rintro r ⟨x, hx, _, rfl⟩
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [(w i).2, (hx i).2]
  have hthetaFold_nonneg : ∀ w : V → NNReal, 0 ≤ thetaFold w := by
    intro w
    refine le_csSup (hthetaFold_bdd w) ?_
    refine ⟨0, fun _ => ⟨le_refl 0, zero_le_one⟩, ⟨0, h0_thetaBody, fun _ => by simp⟩, by simp⟩
  have hvartheta_nonneg : ∀ u : V → NNReal, 0 ≤ vartheta u := by
    intro u
    by_cases hk : k = 0
    · have hS : {r : ℝ | ∃ X : Matrix V V ℝ,
          X.PosSemidef ∧ (1 - X).PosSemidef ∧ X.trace = k ∧
          (∀ i j, G.Adj i j → X i j = 0) ∧
          r = Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
            Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ)))} = {0} := by
        ext r
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · rintro ⟨X, hX, _, htr, _, rfl⟩
          have hX0 : X = 0 := hX.trace_eq_zero_iff.mp (by rwa [hk] at htr)
          simp [hX0]
        · rintro rfl
          refine ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
            by simp [hk], fun _ _ _ => rfl, by simp⟩
      simp [vartheta, hS]
    · have hkpos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hk)
      have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hkpos hkn
      have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard_pos
      let c : ℝ := k / (Fintype.card V : ℝ)
      have hc0 : 0 ≤ c := div_nonneg hk0 (le_of_lt hcard_pos)
      have hc1 : c ≤ 1 := (div_le_one hcard_pos).mpr hkn
      let X0 : Matrix V V ℝ := c • (1 : Matrix V V ℝ)
      have hX0_psd : X0.PosSemidef := Matrix.PosSemidef.one.smul hc0
      have h1X0_psd : (1 - X0).PosSemidef := by
        have hEq : (1 : Matrix V V ℝ) - X0 = (1 - c) • (1 : Matrix V V ℝ) := by
          ext i j; simp [X0]; ring
        rw [hEq]
        exact Matrix.PosSemidef.one.smul (by linarith)
      have hX0_tr : X0.trace = k := by
        simp [X0, Matrix.trace_smul, Matrix.trace_one, c, div_mul_cancel₀ _ hcard_ne]
      have hX0_adj : ∀ i j, G.Adj i j → X0 i j = 0 := by
        intro i j hij
        simp [X0, Matrix.one_apply_ne (G.ne_of_adj hij)]
      have hX0_val : 0 ≤ ∑ i : V, ∑ j : V,
          Real.sqrt (u i : ℝ) * X0 i j * Real.sqrt (u j : ℝ) := by
        have := hX0_psd.dotProduct_mulVec_nonneg (fun i => Real.sqrt (u i : ℝ))
        simpa [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc] using this
      have hbdd : BddAbove {r : ℝ | ∃ X : Matrix V V ℝ,
          X.PosSemidef ∧ (1 - X).PosSemidef ∧ X.trace = k ∧
          (∀ i j, G.Adj i j → X i j = 0) ∧
          r = Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
            Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ)))} := by
        refine ⟨∑ i : V, (u i : ℝ), ?_⟩
        rintro r ⟨X, _, h1X, _, _, rfl⟩
        have hq := h1X.dotProduct_mulVec_nonneg (fun i => Real.sqrt (u i : ℝ))
        have hq' : ∑ i : V, ∑ j : V,
            Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ) ≤
            ∑ i : V, (Real.sqrt (u i : ℝ)) ^ 2 := by
          have hsub : dotProduct (star (fun i => Real.sqrt (u i : ℝ)))
              (Matrix.mulVec (1 - X) (fun i => Real.sqrt (u i : ℝ))) =
              (∑ i : V, (Real.sqrt (u i : ℝ)) ^ 2) -
              ∑ i : V, ∑ j : V, Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ) := by
            rw [Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub]
            simp only [dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum]
            congr 1
            · refine Finset.sum_congr rfl fun i _ => by ring
            · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          linarith
        calc
          ∑ i : V, ∑ j : V, Real.sqrt (u i : ℝ) * X i j * Real.sqrt (u j : ℝ)
              ≤ ∑ i : V, (Real.sqrt (u i : ℝ)) ^ 2 := hq'
          _ = ∑ i : V, (u i : ℝ) := Finset.sum_congr rfl fun i _ => Real.sq_sqrt (u i).2
      exact le_trans hX0_val (le_csSup hbdd ⟨X0, hX0_psd, h1X0_psd, hX0_tr, hX0_adj, rfl⟩)
  intro w
  change sSup {r : ℝ | ∃ κ : (V → NNReal) → ℝ, monotoneGauge κ ∧ (∀ x, κ x ≤ vartheta x) ∧ r = κ w} ≤ thetaFold w
  refine csSup_le ?_ ?_
  · refine ⟨0, 0, ?_, fun x => hvartheta_nonneg x, rfl⟩
    exact ⟨fun _ => le_refl 0, fun _ _ => by simp, fun _ _ => by simp, fun _ _ _ => le_refl 0⟩
  · rintro r ⟨κ, ⟨hκ_nonneg, hκ_hom, hκ_sub, hκ_mono⟩, hκ_le, rfl⟩
    by_cases hk : k = 0
    · have hv0 : vartheta w = 0 := by
        have hS : {r : ℝ | ∃ X : Matrix V V ℝ,
            X.PosSemidef ∧ (1 - X).PosSemidef ∧ X.trace = k ∧
            (∀ i j, G.Adj i j → X i j = 0) ∧
            r = Finset.univ.sum (fun i => Finset.univ.sum (fun j =>
              Real.sqrt (w i : ℝ) * X i j * Real.sqrt (w j : ℝ)))} = {0} := by
          ext r
          simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
          constructor
          · rintro ⟨X, hX, _, htr, _, rfl⟩
            have hX0 : X = 0 := hX.trace_eq_zero_iff.mp (by rwa [hk] at htr)
            simp [hX0]
          · rintro rfl
            refine ⟨0, Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one,
              by simp [hk], fun _ _ _ => rfl, by simp⟩
        simp [vartheta, hS]
      exact le_trans (hκ_le w) (by rw [hv0]; exact hthetaFold_nonneg w)
    · have hkpos : 0 < k := lt_of_le_of_ne hk0 (Ne.symm hk)
      rcases subgradient_of_monotoneGauge κ hκ_nonneg hκ_hom hκ_sub hκ_mono w with
        ⟨x, hx0, hx_le, hxw⟩
      have hx1 : ∀ i : V, x i ≤ 1 := by
        intro i
        let ei : V → NNReal := Pi.single (M := fun _ => NNReal) i 1
        have hle1 : ∑ j : V, (ei j : ℝ) * x j ≤ vartheta ei :=
          (hx_le ei).trans (hκ_le ei)
        have hsum_ei : ∑ j : V, (ei j : ℝ) * x j = x i := by
          simp [ei, Pi.single_apply, apply_ite]
        rw [hsum_ei] at hle1
        have hv_le1 : vartheta ei ≤ 1 := by
          have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hkpos hkn
          have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard_pos
          let c : ℝ := k / (Fintype.card V : ℝ)
          let X0 : Matrix V V ℝ := c • (1 : Matrix V V ℝ)
          refine csSup_le ?_ ?_
          · refine ⟨_, X0, Matrix.PosSemidef.one.smul (div_nonneg hk0 (le_of_lt hcard_pos)),
              ?_, by simp [X0, Matrix.trace_smul, Matrix.trace_one, c, div_mul_cancel₀ _ hcard_ne],
              fun a b hab => by simp [X0, Matrix.one_apply_ne (G.ne_of_adj hab)], rfl⟩
            have hEq : (1 : Matrix V V ℝ) - X0 = (1 - c) • (1 : Matrix V V ℝ) := by
              ext a b; simp [X0]; ring
            rw [hEq]
            exact Matrix.PosSemidef.one.smul (by linarith [(div_le_one hcard_pos).mpr hkn])
          · rintro s ⟨X, _, h1X, _, _, rfl⟩
            have hdiag : 0 ≤ (1 - X) i i := h1X.diag_nonneg (i := i)
            have hXii : X i i ≤ 1 := by
              simp only [Matrix.sub_apply, Matrix.one_apply_eq] at hdiag
              linarith
            have hse : (∑ a : V, ∑ b : V,
                Real.sqrt (ei a : ℝ) * X a b * Real.sqrt (ei b : ℝ)) = X i i := by
              have hsqrt : ∀ a : V, Real.sqrt (ei a : ℝ) = if a = i then 1 else 0 := by
                intro a
                by_cases ha : a = i
                · subst ha; simp [ei]
                · simp [ei, ha]
              simp_rw [hsqrt]
              simp
            rw [hse]
            exact hXii
        exact le_trans hle1 hv_le1
      let y : V → ℝ := fun i => x i / k
      have hy_mem : y ∈ thetaBody := by
        by_contra hy_not
        rcases geometric_hahn_banach_closed_point (thetaBody_convex G) (thetaBody_isClosed G)
          hy_not with ⟨L, α, hL_lt, hα_lt⟩
        let u : V → NNReal := fun i =>
          ⟨max (L (Pi.single (M := fun _ => ℝ) i (1 : ℝ))) 0, le_max_right _ _⟩
        have hL_eq : ∀ z : V → ℝ,
            L z = ∑ i : V, z i * L (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) := by
          intro z
          have hz : z = ∑ i : V, z i • Pi.single (M := fun _ => ℝ) i (1 : ℝ) := by
            ext j
            simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hz]
          rw [map_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [map_smul, smul_eq_mul]
        have hu_thetaBody : ∀ z ∈ thetaBody, ∑ i : V, (u i : ℝ) * z i < α := by
          intro z hz
          let z' : V → ℝ := fun i =>
            if 0 ≤ L (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) then z i else 0
          have hz_nonneg : ∀ i, 0 ≤ z i := by
            rcases hz with ⟨Y, hd, _, hB⟩
            exact fun i => (thetaBody_bounds hd hB).1 i |>.1
          have hz'_mem : z' ∈ thetaBody :=
            thetaBody_downward G hz
              (fun i => by dsimp only [z']; split_ifs <;> [exact hz_nonneg i; exact le_refl 0])
              (fun i => by dsimp only [z']; split_ifs <;> [exact le_refl _; exact hz_nonneg i])
          have hsum_eq : ∑ i : V, (u i : ℝ) * z i = L z' := by
            rw [hL_eq]
            refine Finset.sum_congr rfl fun i _ => ?_
            have hu_coe : (u i : ℝ) = max (L (Pi.single (M := fun _ => ℝ) i (1 : ℝ))) 0 := rfl
            rw [hu_coe]
            dsimp only [z']
            split_ifs with h
            · rw [max_eq_left h]; ring
            · push Not at h
              rw [max_eq_right (le_of_lt h)]
              ring
          rw [hsum_eq]
          exact hL_lt z' hz'_mem
        have hu_y : α < ∑ i : V, (u i : ℝ) * y i := by
          have h1 : L y ≤ ∑ i : V, (u i : ℝ) * y i := by
            rw [hL_eq]
            refine Finset.sum_le_sum fun i _ => ?_
            have hyi : 0 ≤ y i := div_nonneg (hx0 i) (le_of_lt hkpos)
            have hle : L (Pi.single (M := fun _ => ℝ) i (1 : ℝ)) ≤ (u i : ℝ) := le_max_left _ _
            nlinarith
          exact lt_of_lt_of_le hα_lt h1
        have hv_le : vartheta u ≤ k * α := by
          have hcard_pos : (0 : ℝ) < (Fintype.card V : ℝ) := lt_of_lt_of_le hkpos hkn
          have hcard_ne : (Fintype.card V : ℝ) ≠ 0 := ne_of_gt hcard_pos
          let c : ℝ := k / (Fintype.card V : ℝ)
          let X0 : Matrix V V ℝ := c • (1 : Matrix V V ℝ)
          refine csSup_le ?_ ?_
          · refine ⟨_, X0, Matrix.PosSemidef.one.smul (div_nonneg hk0 (le_of_lt hcard_pos)),
              ?_, by simp [X0, Matrix.trace_smul, Matrix.trace_one, c, div_mul_cancel₀ _ hcard_ne],
              fun a b hab => by simp [X0, Matrix.one_apply_ne (G.ne_of_adj hab)], rfl⟩
            have hEq : (1 : Matrix V V ℝ) - X0 = (1 - c) • (1 : Matrix V V ℝ) := by
              ext a b; simp [X0]; ring
            rw [hEq]
            exact Matrix.PosSemidef.one.smul (by linarith [(div_le_one hcard_pos).mpr hkn])
          · rintro s ⟨X, hX, _, htr, hadj, rfl⟩
            rcases vartheta_gram_bound G k u hX htr hadj with ⟨z, hz, hle⟩
            have hz_lt := hu_thetaBody z hz
            nlinarith
        have hux_le : ∑ i : V, (u i : ℝ) * x i ≤ k * α :=
          ((hx_le u).trans (hκ_le u)).trans hv_le
        have hux_eq : ∑ i : V, (u i : ℝ) * x i = k * ∑ i : V, (u i : ℝ) * y i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [y]
          field_simp [ne_of_gt hkpos]
        rw [hux_eq] at hux_le
        nlinarith
      rw [← hxw]
      refine le_csSup (hthetaFold_bdd w) ?_
      refine ⟨x, fun i => ⟨hx0 i, hx1 i⟩, ⟨y, hy_mem, fun i => ?_⟩, rfl⟩
      simp only [y]
      exact (mul_div_cancel₀ (x i) (ne_of_gt hkpos)).symm
