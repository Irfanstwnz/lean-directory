import Poc.Amm

open Poc.Amm in
theorem Poc.Amm.addLiq_removeLiq_le_deposit (p : Pool) (a0 a1 : Nat)
    (hempty : p.shares = 0 → p.r0 = 0 ∧ p.r1 = 0) :
    (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.1 ≤ a0 ∧
      (removeLiq (addLiq p a0 a1).1 (addLiq p a0 a1).2).2.2 ≤ a1 := by
  -- If `m ≤ a * s / r` then `m * r ≤ a * s` (also when `r = 0`, where
  -- the left side is `0`).
  have key : ∀ m r a s : Nat, m ≤ a * s / r → m * r ≤ a * s := by
    intro m r a s hm
    cases r with
    | zero => simp
    | succ r =>
      exact Nat.le_trans (Nat.mul_le_mul hm (Nat.le_refl (r + 1)))
        (Nat.div_mul_le_self (a * s) (r + 1))
  by_cases hS : p.shares = 0
  · -- First deposit: reserves were zero, `Nat.sqrt (a0 * a1)` shares are
    -- minted against reserves `(a0, a1)`, and burning all of them pays
    -- `sqrt * a0 / sqrt ≤ a0` (and symmetrically for `a1`).
    obtain ⟨hr0, hr1⟩ := hempty hS
    have h1 : (addLiq p a0 a1).1 =
        { p with r0 := a0, r1 := a1, shares := Nat.sqrt (a0 * a1) } := by
      simp [addLiq, hS, hr0, hr1]
    have h2 : (addLiq p a0 a1).2 = Nat.sqrt (a0 * a1) := by
      simp [addLiq, hS]
    rw [h1, h2]
    constructor
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a0 /
          Nat.sqrt (a0 * a1) ≤ a0
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
    · show min (Nat.sqrt (a0 * a1)) (Nat.sqrt (a0 * a1)) * a1 /
          Nat.sqrt (a0 * a1) ≤ a1
      rw [Nat.min_self]
      apply Nat.div_le_of_le_mul
      exact Nat.le_refl _
  · -- Later deposit: `m` minted shares satisfy `m * r0 ≤ a0 * shares` and
    -- `m * r1 ≤ a1 * shares`, so burning `m` of the `shares + m` total
    -- pays `m * (r0 + a0) / (shares + m) ≤ a0`, and similarly for `a1`.
    obtain ⟨m, hm⟩ : ∃ m, m = min (a0 * p.shares / p.r0) (a1 * p.shares / p.r1) := ⟨_, rfl⟩
    have h1 : (addLiq p a0 a1).1 =
        { p with r0 := p.r0 + a0, r1 := p.r1 + a1, shares := p.shares + m } := by
      simp [addLiq, hS, ← hm]
    have h2 : (addLiq p a0 a1).2 = m := by
      simp [addLiq, hS, ← hm]
    rw [h1, h2]
    have hk0 : m * p.r0 ≤ a0 * p.shares :=
      key m p.r0 a0 p.shares (by rw [hm]; exact Nat.min_le_left _ _)
    have hk1 : m * p.r1 ≤ a1 * p.shares :=
      key m p.r1 a1 p.shares (by rw [hm]; exact Nat.min_le_right _ _)
    constructor
    · show min m (p.shares + m) * (p.r0 + a0) / (p.shares + m) ≤ a0
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      calc m * (p.r0 + a0) = m * p.r0 + m * a0 := Nat.mul_add _ _ _
        _ ≤ a0 * p.shares + m * a0 := Nat.add_le_add_right hk0 _
        _ = a0 * (p.shares + m) := by
            rw [Nat.mul_add, Nat.mul_comm m a0]
        _ = (p.shares + m) * a0 := Nat.mul_comm _ _
    · show min m (p.shares + m) * (p.r1 + a1) / (p.shares + m) ≤ a1
      rw [Nat.min_eq_left (Nat.le_add_left m p.shares)]
      apply Nat.div_le_of_le_mul
      calc m * (p.r1 + a1) = m * p.r1 + m * a1 := Nat.mul_add _ _ _
        _ ≤ a1 * p.shares + m * a1 := Nat.add_le_add_right hk1 _
        _ = a1 * (p.shares + m) := by
            rw [Nat.mul_add, Nat.mul_comm m a1]
        _ = (p.shares + m) * a1 := Nat.mul_comm _ _
