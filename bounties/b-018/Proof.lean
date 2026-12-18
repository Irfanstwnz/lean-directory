import LeanMultisig.Model.Proofs

open LeanMultisig.Model
open LeanMultisig.Model.Proofs

private def InvB018 (ms : Multisig) (q : Proposal) : Prop :=
  q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length)

private theorem approve_mem_b018 (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalApprove ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k = member ∨ k ∈ q.approved := by
  unfold proposalApprove at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact (mem_insertKeySorted member k q.approved).mp hk
  | _ => rw [hst] at h; cases h

private theorem reject_mem_b018 (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalReject ms q member now = .ok q') :
    ∀ k ∈ q'.approved, k ∈ q.approved := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro k hk
      exact mem_removeKey_imp member k q.approved hk
  | _ => rw [hst] at h; cases h

private theorem reject_not_approved_b018 (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int)
    (h : proposalReject ms q member now = .ok q') :
    ∀ ts, q'.status ≠ .approved ts := by
  unfold proposalReject at h
  split at h; · cases h
  split at h; · cases h
  cases hst : q.status with
  | active ts =>
      rw [hst] at h
      dsimp only at h
      split at h; · cases h
      split at h; · cases h
      cases h
      intro ts' happ
      dsimp only at happ
      split at happ
      · cases happ
      · cases happ
  | _ => rw [hst] at h; cases h

private theorem approve_inv_b018 (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : InvB018 ms q)
    (h : proposalApprove ms q member now = .ok q') : InvB018 ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalApprove_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    cases approve_mem_b018 ms q q' member now h k hk with
    | inl hkm =>
        rw [hkm]
        exact (proposalApprove_requires_vote ms q q' member now h).2
    | inr hkq => exact hperm k hkq
  · intro ts happ
    exact proposalApprove_approved_implies_threshold ms q q' member now ts h happ

private theorem reject_inv_b018 (ms : Multisig) (q q' : Proposal)
    (member : Pubkey) (now : Int) (hinv : InvB018 ms q)
    (h : proposalReject ms q member now = .ok q') : InvB018 ms q' := by
  obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hinv
  obtain ⟨hndA', hndR', hdisj'⟩ :=
    proposalReject_preserves_disjoint_and_nodup ms q q' member now hndA hndR hdisj h
  refine ⟨hndA', hndR', hdisj', ?_, ?_⟩
  · intro k hk
    exact hperm k (reject_mem_b018 ms q q' member now h k hk)
  · intro ts happ
    exact absurd happ (reject_not_approved_b018 ms q q' member now h ts)

private theorem fold_inv_b018 (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (q p : Proposal),
      InvB018 ms q →
      votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        q = .ok p →
      InvB018 ms p := by
  intro votes
  induction votes with
  | nil =>
      intro q p hinv h
      cases h
      exact hinv
  | cons v votes ih =>
      intro q p hinv h
      simp only [List.foldlM_cons] at h
      cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
          else proposalReject ms q v.2.1 v.2.2) with
      | error e => rw [hstep] at h; cases h
      | ok q1 =>
          rw [hstep] at h
          cases hv : v.1 with
          | true =>
              simp only [hv, ↓reduceIte] at hstep
              exact ih q1 p (approve_inv_b018 ms q q1 v.2.1 v.2.2 hinv hstep) h
          | false =>
              simp only [hv, Bool.false_eq_true, ↓reduceIte] at hstep
              exact ih q1 p (reject_inv_b018 ms q q1 v.2.1 v.2.2 hinv hstep) h

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hinv0 : InvB018 ms p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro ts' happ'
    simp at happ'
  have hinv := fold_inv_b018 ms votes p0 p hinv0 hrun
  exact ⟨hinv.1, hinv.2.2.2.1, hinv.2.2.2.2 ts happ⟩
