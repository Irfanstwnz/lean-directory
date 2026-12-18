import LeanMultisig.Model.StateMachine

namespace LeanMultisig.Model

theorem spendingLimitUse_facts_b004 (sl sl' : SpendingLimit) (useAmount now : Nat)
    (h : spendingLimitUse sl useAmount now = .ok sl') :
    sl.lastReset ≤ sl'.lastReset ∧
      ((sl'.lastReset = sl.lastReset ∧
        sl'.remainingAmount = sl.remainingAmount - useAmount ∧
        useAmount ≤ sl.remainingAmount) ∨
       sl.lastReset < sl'.lastReset) := by
  unfold spendingLimitUse at h
  dsimp only at h
  by_cases hreset :
      (sl.periodSeconds > 0 && now > sl.lastReset &&
        now - sl.lastReset > sl.periodSeconds) = true
  · simp only [hreset, ↓reduceIte] at h
    have hc : sl.periodSeconds > 0 ∧ now > sl.lastReset ∧
        now - sl.lastReset > sl.periodSeconds := by
      simpa [Bool.and_eq_true, decide_eq_true_eq, and_assoc] using hreset
    by_cases hgt : useAmount > sl.amount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      simp only
      have hperiods : 0 < (now - sl.lastReset) / sl.periodSeconds :=
        Nat.div_pos (Nat.le_of_lt hc.2.2) hc.1
      have : sl.lastReset <
          sl.lastReset + (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds := by
        have hmul : 0 < (now - sl.lastReset) / sl.periodSeconds * sl.periodSeconds :=
          Nat.mul_pos hperiods hc.1
        omega
      exact ⟨Nat.le_of_lt this, Or.inr this⟩
  · simp only [hreset, Bool.false_eq_true, ↓reduceIte] at h
    by_cases hgt : useAmount > sl.remainingAmount
    · simp [hgt] at h
    · simp [hgt] at h
      cases h
      exact ⟨Nat.le_refl _, Or.inl ⟨rfl, rfl, Nat.le_of_not_gt hgt⟩⟩

theorem spendingLimitUse_fold_aux_b004 :
    ∀ (uses : List (Nat × Nat)) (sl sl' : SpendingLimit),
      uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl' →
      sl.lastReset ≤ sl'.lastReset ∧
        (sl'.lastReset = sl.lastReset →
          (uses.map Prod.fst).sum ≤ sl.remainingAmount) := by
  intro uses
  induction uses with
  | nil =>
      intro sl sl' h
      cases h
      exact ⟨Nat.le_refl _, fun _ => by simp⟩
  | cons u uses ih =>
      intro sl sl' h
      simp only [List.foldlM_cons] at h
      cases hstep : spendingLimitUse sl u.1 u.2 with
      | error e => rw [hstep] at h; cases h
      | ok sl1 =>
          rw [hstep] at h
          have hfacts := spendingLimitUse_facts_b004 sl sl1 u.1 u.2 hstep
          have hrest := ih sl1 sl' h
          refine ⟨Nat.le_trans hfacts.1 hrest.1, fun hfinal => ?_⟩
          cases hfacts.2 with
          | inl hnr =>
              have hfinal1 : sl'.lastReset = sl1.lastReset := by
                rw [hfinal, hnr.1]
              have hsum := hrest.2 hfinal1
              simp only [List.map_cons, List.sum_cons]
              omega
          | inr hreset =>
              omega

theorem spendingLimitUse_total_within_period (sl sl' : SpendingLimit)
    (uses : List (Nat × Nat))
    (h : uses.foldlM (fun s u => spendingLimitUse s u.1 u.2) sl = .ok sl')
    (hsame : sl'.lastReset = sl.lastReset) :
    (uses.map Prod.fst).sum ≤ sl.remainingAmount :=
  (spendingLimitUse_fold_aux_b004 uses sl sl' h).2 hsame

end LeanMultisig.Model
