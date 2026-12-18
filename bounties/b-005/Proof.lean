import Postbasis.Policy

namespace Postbasis.Policy

theorem check_pending_b005 (s : State) (a : Action) (f : Facts)
    (h : check s a f = 0) (hpend : s.pending = 1) : a.op = 4 ∨ a.op = 6 := by
  by_cases h6 : a.op = 6
  · exact Or.inr h6
  by_cases h4 : a.op = 4
  · exact Or.inl h4
  exfalso
  unfold check checkAuthorized at h
  simp [hpend, h6, h4] at h
  repeat' split at h
  all_goals cases h

theorem check_amount_b005 (s : State) (a : Action) (f : Facts)
    (h : check s a f = 0) (hop : a.op = 1) :
    a.amount.toNat ≤ s.balance.toNat := by
  by_cases hle : a.amount.toNat ≤ s.balance.toNat
  · exact hle
  exfalso
  unfold check checkAuthorized at h
  simp [hop] at h
  repeat' split at h
  all_goals try cases h
  rename_i hnot
  exact hnot (Or.inr (UInt64.lt_iff_toNat_lt.mpr (by omega)))

theorem step_facts_b005 (s : State) (a : Action) (f : Facts) :
    ((step s a f).state.balance.toNat +
        (if (step s a f).code = 0 ∧ a.op = 1 then a.amount.toNat else 0) =
      s.balance.toNat) ∧
      (s.pending = 1 → (step s a f).code = 0 → a.op = 4 ∨ a.op = 6) := by
  by_cases hcode : check s a f = 0
  · have hstep : step s a f = commit s a := by
      unfold step
      simp [hcode]
    constructor
    · rw [hstep]
      by_cases hop : a.op = 1
      · have hle := check_amount_b005 s a f hcode hop
        unfold commit
        simp [hop, UInt64.toNat_sub_of_le _ _
          (UInt64.le_iff_toNat_le.mpr hle)]
        omega
      · unfold commit
        simp [hop]
    · intro hpend _
      exact check_pending_b005 s a f hcode hpend
  · have hstep : step s a f = { code := check s a f, effect := 0, state := s } := by
      unfold step
      simp [hcode]
    constructor
    · rw [hstep]
      simp [hcode]
    · intro _ hzero
      rw [hstep] at hzero
      simp at hzero
      exact absurd hzero hcode

theorem withdrawals_fold_aux_b005 :
    ∀ (tr : List (Action × Facts)) (s : State) (n : Nat),
      let r := tr.foldl (fun (acc : State × Nat) af =>
        let res := step acc.1 af.1 af.2
        (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, n)
      r.1.balance.toNat + r.2 = s.balance.toNat + n := by
  intro tr
  induction tr with
  | nil => intro s n; simp
  | cons af tr ih =>
      intro s n
      simp only [List.foldl_cons]
      have hfacts := (step_facts_b005 s af.1 af.2).1
      have hrest := ih (step s af.1 af.2).state
        (n + (if (step s af.1 af.2).code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))
      simp only [] at hrest ⊢
      omega

theorem withdrawals_paused_and_balance_accounted (s : State)
    (tr : List (Action × Facts)) :
    let r := tr.foldl (fun (acc : State × Nat) af =>
      let res := step acc.1 af.1 af.2
      (res.state, acc.2 + (if res.code = 0 ∧ af.1.op = 1 then af.1.amount.toNat else 0))) (s, 0)
    r.1.balance.toNat + r.2 = s.balance.toNat ∧
      ∀ (t : State) (a : Action) (f : Facts), t.pending = 1 → (step t a f).code = 0 →
        a.op = 4 ∨ a.op = 6 := by
  constructor
  · have h := withdrawals_fold_aux_b005 tr s 0
    simpa using h
  · intro t a f hpending hcode
    exact (step_facts_b005 t a f).2 hpending hcode

end Postbasis.Policy
