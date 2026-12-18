import TokenSwap

open TokenSwap

/-- If each reserve grows at least in proportion to the supply change, the reserve
product per squared supply does not decrease. -/
private theorem prod_le_prod_of_le {a b a' b' s s' : Nat}
    (ha : a * s' ≤ a' * s) (hb : b * s' ≤ b' * s) :
    a * b * s' ^ 2 ≤ a' * b' * s ^ 2 := by
  have h := Nat.mul_le_mul ha hb
  have e1 : a * b * s' ^ 2 = (a * s') * (b * s') := by
    rw [show s' ^ 2 = s' * s' by simp [Nat.pow_succ]]; ac_rfl
  have e2 : a' * b' * s ^ 2 = (a' * s) * (b' * s) := by
    rw [show s ^ 2 = s * s by simp [Nat.pow_succ]]; ac_rfl
  rw [e1, e2]; exact h

/-- A deposit minting at most the proportional amount on both sides. -/
private theorem deposit_share_le {effA effB useA useB supply liq : Nat}
    (heA : 0 < effA) (heB : 0 < effB)
    (hA : liq ≤ useA * supply / effA) (hB : liq ≤ useB * supply / effB) :
    effA * effB * (supply + liq) ^ 2 ≤ (effA + useA) * (effB + useB) * supply ^ 2 := by
  apply prod_le_prod_of_le
  · have h1 : liq * effA ≤ useA * supply := (Nat.le_div_iff_mul_le heA).1 hA
    rw [Nat.mul_comm liq effA] at h1
    rw [Nat.mul_add, Nat.add_mul]; omega
  · have h1 : liq * effB ≤ useB * supply := (Nat.le_div_iff_mul_le heB).1 hB
    rw [Nat.mul_comm liq effB] at h1
    rw [Nat.mul_add, Nat.add_mul]; omega

/-- A withdrawal paying out at most the proportional amount on both sides. -/
private theorem withdraw_share_le {effA effB outA outB supply amount : Nat}
    (hA : outA * supply ≤ amount * effA) (hB : outB * supply ≤ amount * effB) :
    effA * effB * (supply - amount) ^ 2 ≤ (effA - outA) * (effB - outB) * supply ^ 2 := by
  rw [Nat.mul_comm amount effA] at hA
  rw [Nat.mul_comm amount effB] at hB
  apply prod_le_prod_of_le
  · rw [Nat.mul_sub, Nat.sub_mul]; omega
  · rw [Nat.mul_sub, Nat.sub_mul]; omega

/-- Same supply on both sides: a non-decreasing reserve product suffices. -/
private theorem same_supply_le {a b a' b' supply : Nat} (h : a * b ≤ a' * b') :
    a * b * supply ^ 2 ≤ a' * b' * supply ^ 2 :=
  Nat.mul_le_mul_right _ h

theorem TokenSwap.step_lp_share_value_nondecreasing (config : Config) (pool pool' : Pool)
    (hp : pool.Inv) (hs : Step config pool pool') :
    pool.effectiveA * pool.effectiveB * (pool'.lpSupply + MINIMUM_LIQUIDITY) ^ 2 ≤
      pool'.effectiveA * pool'.effectiveB * (pool.lpSupply + MINIMUM_LIQUIDITY) ^ 2 := by
  cases hs with
  | deposit w w' amountA amountB minimumLpOut h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    have eA := hp.effectiveA_pos; have eB := hp.effectiveB_pos
    simp only [Pool.effectiveA, Pool.effectiveB] at eA eB
    unfold depositLiquidity depositAndMint at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      have hA : ∀ x, pool.vaultA + x - pool.owedA = (pool.vaultA - pool.owedA) + x :=
        fun x => by omega
      have hB : ∀ x, pool.vaultB + x - pool.owedB = (pool.vaultB - pool.owedB) + x :=
        fun x => by omega
      have hS : ∀ l, pool.lpSupply + l + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) + l := fun l => by omega
      rw [hA, hB, hS]
      exact deposit_share_le eA eB (Nat.min_le_left _ _) (Nat.min_le_right _ _)
  | withdraw w w' amount minimumAOut minimumBOut h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    unfold withdrawLiquidity at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      have hAmt : amount ≤ pool.lpSupply := by assumption
      have hA : ∀ x, pool.vaultA - x - pool.owedA = (pool.vaultA - pool.owedA) - x :=
        fun x => by omega
      have hB : ∀ x, pool.vaultB - x - pool.owedB = (pool.vaultB - pool.owedB) - x :=
        fun x => by omega
      have hS : pool.lpSupply - amount + MINIMUM_LIQUIDITY
          = (pool.lpSupply + MINIMUM_LIQUIDITY) - amount := by omega
      rw [hA, hB, hS]
      exact withdraw_share_le (Nat.div_mul_le_self _ _) (Nat.div_mul_le_self _ _)
  | swap w w' inputIsA input minimumOutput h =>
    unfold swapTokens feeSplit swapOutput at h
    ok_facts h
    all_goals
      try subst pool'
      simp only [Pool.effectiveA, Pool.effectiveB]
      apply same_supply_le
      first | assumption | omega
  | claim w w' h =>
    have oA := hp.owedA_le; have oB := hp.owedB_le
    unfold claimAdminFees at h
    simp only [debit, credit] at h
    repeat' (first | (split at h) | (split at *))
    all_goals simp_all [throw, throwThe, MonadExceptOf.throw, bind, Except.bind, pure, Except.pure]
    all_goals
      obtain ⟨rfl, -⟩ := h
      simp only [Pool.effectiveA, Pool.effectiveB]
      simp_all
