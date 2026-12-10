import Mathlib

open Polynomial

-- Source (note.tex, eq:rec): P_0 = 1, P_1 = x, P_{k+2} = x P_{k+1} - q_k P_k.
noncomputable def KO_cont (q : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | (k + 2) => X * KO_cont q (k + 1) - C (q k) * KO_cont q k

-- Source (note.tex, eq:drec): the variation (dot) of P_k induced by a variation
-- qd of the parameters q: Pdot_0 = Pdot_1 = 0,
-- Pdot_{k+2} = x Pdot_{k+1} - qd_k P_k - q_k Pdot_k.
noncomputable def KO_contDot (q qd : ℕ → ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => 0
  | (k + 2) => X * KO_contDot q qd (k + 1) - C (qd k) * KO_cont q k
      - C (q k) * KO_contDot q qd k

def wishpool_target_prop : Prop :=
  ∀ (m : ℕ) (q qd : ℕ → ℝ),
    (∀ k, k < m → q k ≠ 0) →
    KO_contDot q qd m = 0 → KO_contDot q qd (m + 1) = 0 →
    ∀ k, k < m → qd k = 0
