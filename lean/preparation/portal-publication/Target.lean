import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V],
    ∀ (G : SimpleGraph V) (k : ℝ), 0 ≤ k → k ≤ (Fintype.card V : ℝ) →
      let vartheta : (V → NNReal) → ℝ := fun w =>
        let v : V → ℝ := fun i => Real.sqrt (w i : ℝ)
        sSup {r : ℝ | ∃ X : Matrix V V ℝ,
          X.PosSemidef ∧ (1 - X).PosSemidef ∧ X.trace = k ∧
          (∀ i j, G.Adj i j → X i j = 0) ∧
          r = Finset.univ.sum (fun i => Finset.univ.sum (fun j => v i * X i j * v j))}
      let thetaBody : Set (V → ℝ) :=
        {x | ∃ Y : Matrix V V ℝ,
          (∀ i, Y i i = x i) ∧ (∀ i j, G.Adj i j → Y i j = 0) ∧
          (Matrix.of (fun a b : Option V =>
            match a, b with
            | none, none => (1 : ℝ)
            | none, some j => x j
            | some i, none => x i
            | some i, some j => Y i j)).PosSemidef}
      let thetaFold : (V → NNReal) → ℝ := fun w =>
        sSup {r : ℝ | ∃ x : V → ℝ,
          (∀ i, 0 ≤ x i ∧ x i ≤ 1) ∧
          (∃ y ∈ thetaBody, ∀ i, x i = k * y i) ∧
          r = Finset.univ.sum (fun i => (w i : ℝ) * x i)}
      let monotoneGauge : ((V → NNReal) → ℝ) → Prop := fun κ =>
        (∀ x, 0 ≤ κ x) ∧
        (∀ (t : NNReal) (x : V → NNReal), κ (fun i => t * x i) = (t : ℝ) * κ x) ∧
        (∀ x y, κ (x + y) ≤ κ x + κ y) ∧
        (∀ x y, (∀ i, x i ≤ y i) → κ x ≤ κ y)
      ∀ w : V → NNReal,
        sSup {r : ℝ | ∃ κ : (V → NNReal) → ℝ,
          monotoneGauge κ ∧ (∀ x, κ x ≤ vartheta x) ∧ r = κ w} ≤ thetaFold w
