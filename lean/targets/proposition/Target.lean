import Mathlib

def hasProjectivePlaneOfOrder (d : ℕ) : Prop :=
  let planeSize := d * d + d + 1
  ∃ incident : Fin planeSize → Fin planeSize → Prop,
    (∀ (p q : Fin planeSize), p ≠ q →
      ∃! line : Fin planeSize, incident p line ∧ incident q line) ∧
    (∀ (line other : Fin planeSize), line ≠ other →
      ∃! p : Fin planeSize, incident p line ∧ incident p other) ∧
    (∀ line : Fin planeSize,
      Nonempty (Fin (d + 1) ≃ {p : Fin planeSize // incident p line}))

def hasCompleteMutuallyUnbiasedBases (d : ℕ) : Prop :=
  ∃ bases : Fin (d + 1) → Fin d → Fin d → ℂ,
    let inner (u v : Fin d → ℂ) : ℂ :=
      Finset.univ.sum (fun r : Fin d => star (u r) * v r)
    (∀ (b : Fin (d + 1)) (i j : Fin d),
      inner (bases b i) (bases b j) = (if i = j then (1 : ℂ) else 0)) ∧
    (∀ (b c : Fin (d + 1)), b ≠ c → ∀ i j : Fin d,
      Complex.normSq (inner (bases b i) (bases c j)) = (1 : ℝ) / (d : ℝ))

def wishpool_target_prop : Prop :=
  ∀ d : ℕ, 2 ≤ d →
    (¬ hasProjectivePlaneOfOrder d ↔ ¬ hasCompleteMutuallyUnbiasedBases d)
