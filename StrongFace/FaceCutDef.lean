-- SPDX-License-Identifier: Apache-2.0
module

public import StrongFace.FaceMatrix

@[expose] public section

namespace StrongFace

variable {m : ℕ}

def cut (M : Mat m) (I : Finset (Fin m)) (p : Z m) : Z m :=
  fun k => M.det.sign * (M.det * p k - ∑ i ∈ I, normal M i k * (M i ⬝ᵥ p))

noncomputable def reprice (M : Mat m) (I : Finset (Fin m)) (w : R m) : R m :=
  fun k => (M.det.sign : ℝ) * ∑ i ∈ I, (normal M i k : ℝ) * val w (M i)

end StrongFace
