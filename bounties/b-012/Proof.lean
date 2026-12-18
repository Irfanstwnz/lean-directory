import FoundraSpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  obtain ⟨after1, hAfter⟩ : ∃ a, AccountView.nextCursor authority state = .ok a state := by
    refine ⟨if state.readU8 authority == ABI.nonDupMarker then
      authority + ((state.readU64 (authority + ABI.accDataLenOffset) + ABI.accStrideRoundAdd) &&&
        ABI.align8Mask)
      else authority + 8, ?_⟩
    rw [nextCursor_ok_iff]
    exact ⟨rfl, rfl⟩
  by_cases countEq : state.readU64 input = 2
  · have hParse : Input.parse2 input state =
        .ok (Input.firstAccount input, authority,
          { ptr := after1 + 8, len := state.readU64 after1 },
          after1 + 8 + state.readU64 after1) state := by
      unfold Input.parse2 Input.numAccounts Input.skipAccounts
      simp [rawLoadU64, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
        Pure.pure, countEq, second, hAfter]
    have keyCheck := (pubkeyEq_ok_iff (AccountView.ownerPtr (Input.firstAccount input))
      (after1 + 8 + 24)
      (decide (readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
        readPubkey state (after1 + 8 + 24))) state state).mpr ⟨rfl, rfl⟩
    by_cases ixLen : state.readU64 after1 = 24
    · by_cases nonDupQ : state.readU8 (Input.firstAccount input) = ABI.nonDupMarker
      · by_cases nonDupA : state.readU8 authority = ABI.nonDupMarker
        · by_cases writable :
              state.readU8 (Input.firstAccount input + ABI.accIsWritableOffset) ≠ 0
          · by_cases signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0
            · by_cases ownerEq :
                  readPubkey state (AccountView.ownerPtr (Input.firstAccount input)) =
                    readPubkey state (after1 + 8 + 24)
              · by_cases sizeEq :
                    state.readU64 (Input.firstAccount input + ABI.accDataLenOffset) =
                      Foundra.SpendQuota.quotaSize
                · by_cases op1 : state.readU64 (after1 + 8) = 1
                  · have hEntry : entrypoint input state =
                        Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
                          (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16))
                          state := by
                      simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64,
                        rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
                        Pure.pure, AccountView.requireNonDup, AccountView.requireWritable,
                        AccountView.isWritable, AccountView.requireSigner, AccountView.isSigner,
                        requireKeyEq, AccountView.dataLen, loadU64, countEq, hParse, ixLen,
                        nonDupQ, nonDupA, writable, signer, ownerEq, sizeEq, keyCheck, op1]
                    have hRej := Foundra.SpendQuota.initializeQuotaRejectsInitialized
                      (Input.firstAccount input) authority (state.readU64 (after1 + 8 + 8))
                      (state.readU64 (after1 + 8 + 16)) state (by simp [initialized])
                    have accepted' : SolanaM.runEntry
                        (Foundra.SpendQuota.initializeQuota (Input.firstAccount input) authority
                          (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16)))
                        state = (0, result) := by
                      simpa [SolanaM.runEntry, hEntry] using accepted
                    rw [accepted'] at hRej
                    exact absurd rfl hRej.1
                  · by_cases op2 : state.readU64 (after1 + 8) = 2
                    · have hEntry : entrypoint input state =
                          Foundra.SpendQuota.reserveQuota (Input.firstAccount input) authority
                            (state.readU64 (after1 + 8 + 8)) (state.readU64 (after1 + 8 + 16))
                            state := by
                        simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64,
                          rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
                          Pure.pure, AccountView.requireNonDup, AccountView.requireWritable,
                          AccountView.isWritable, AccountView.requireSigner,
                          AccountView.isSigner, requireKeyEq, AccountView.dataLen, loadU64,
                          countEq, hParse, ixLen, nonDupQ, nonDupA, writable, signer, ownerEq,
                          sizeEq, keyCheck, op2]
                      by_cases keyEq :
                          readPubkey state
                              (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
                            readPubkey state (AccountView.keyPtr authority)
                      · exact ⟨signer, keyEq⟩
                      · have initialized' :
                            state.readU64 (Input.firstAccount input + ABI.accDataOffset) = 1 :=
                          initialized
                        have keyEq' : readPubkey state
                              (Input.firstAccount input + ABI.accDataOffset + authorityOffset) ≠
                            readPubkey state (AccountView.keyPtr authority) := keyEq
                        have keyCheck2 := (pubkeyEq_ok_iff
                            (Input.firstAccount input + ABI.accDataOffset + authorityOffset)
                            (AccountView.keyPtr authority)
                            (decide (readPubkey state
                                (Input.firstAccount input + ABI.accDataOffset + authorityOffset) =
                              readPubkey state (AccountView.keyPtr authority)))
                            state state).mpr ⟨rfl, rfl⟩
                        have hRes : Foundra.SpendQuota.reserveQuota (Input.firstAccount input)
                              authority (state.readU64 (after1 + 8 + 8))
                              (state.readU64 (after1 + 8 + 16)) state =
                            .err Err.incorrectProgramId state := by
                          simp [Foundra.SpendQuota.reserveQuota, requireKeyEq,
                            AccountView.readDataU64, rawLoadU64, Bind.bind, SolanaM.bind,
                            SolanaM.require, SolanaM.pure, SolanaM.fail, AccountView.dataPtr,
                            initialized', keyCheck2, keyEq']
                        have hErr : entrypoint input state =
                            .err Err.incorrectProgramId state := hEntry.trans hRes
                        simp only [SolanaM.runEntry, hErr, Prod.mk.injEq] at accepted
                        exact absurd accepted.1 (by decide)
                    · have hEntry : entrypoint input state =
                          .err Err.invalidInstructionData state := by
                        simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64,
                          rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
                          SolanaM.fail, Pure.pure, AccountView.requireNonDup,
                          AccountView.requireWritable, AccountView.isWritable,
                          AccountView.requireSigner, AccountView.isSigner, requireKeyEq,
                          AccountView.dataLen, loadU64, countEq, hParse, ixLen, nonDupQ,
                          nonDupA, writable, signer, ownerEq, sizeEq, keyCheck, op1, op2]
                      simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
                      exact absurd accepted.1 (by decide)
                · have hEntry : entrypoint input state =
                      .err Err.invalidAccountData state := by
                    simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64,
                      rawLoadU8, Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure,
                      SolanaM.fail, Pure.pure, AccountView.requireNonDup,
                      AccountView.requireWritable, AccountView.isWritable,
                      AccountView.requireSigner, AccountView.isSigner, requireKeyEq,
                      AccountView.dataLen, countEq, hParse, ixLen, nonDupQ, nonDupA,
                      writable, signer, ownerEq, sizeEq, keyCheck]
                  simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
                  exact absurd accepted.1 (by decide)
              · have hEntry : entrypoint input state = .err Err.illegalOwner state := by
                  simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                    Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
                    Pure.pure, AccountView.requireNonDup, AccountView.requireWritable,
                    AccountView.isWritable, AccountView.requireSigner, AccountView.isSigner,
                    requireKeyEq, countEq, hParse, ixLen, nonDupQ,
                    nonDupA, writable, signer, ownerEq, keyCheck]
                simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
                exact absurd accepted.1 (by decide)
            · have hEntry : entrypoint input state =
                  .err Err.missingRequiredSignature state := by
                simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                  Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure,
                  AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
                  AccountView.requireSigner, AccountView.isSigner,
                  countEq, hParse, ixLen, nonDupQ, nonDupA,
                  writable, signer]
              simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
              exact absurd accepted.1 (by decide)
          · have hEntry : entrypoint input state = .err Err.invalidAccountData state := by
              simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
                Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail, Pure.pure,
                AccountView.requireNonDup, AccountView.requireWritable, AccountView.isWritable,
                countEq, hParse, ixLen, nonDupQ, nonDupA, writable]
            simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
            exact absurd accepted.1 (by decide)
        · have hEntry : entrypoint input state = .err Err.invalidAccountData state := by
            simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
              Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
              AccountView.requireNonDup,
              countEq, hParse, ixLen, nonDupQ, nonDupA]
          simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
          exact absurd accepted.1 (by decide)
      · have hEntry : entrypoint input state = .err Err.invalidAccountData state := by
          simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, rawLoadU8,
            Bind.bind, SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
            AccountView.requireNonDup,
            countEq, hParse, ixLen, nonDupQ]
        simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
        exact absurd accepted.1 (by decide)
    · have hEntry : entrypoint input state = .err Err.invalidInstructionData state := by
        simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, Bind.bind,
          SolanaM.bind, SolanaM.require, SolanaM.pure, SolanaM.fail,
          countEq, hParse, ixLen]
      simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
      exact absurd accepted.1 (by decide)
  · have hEntry : entrypoint input state = .err Err.invalidArgument state := by
      simp [Foundra.SpendQuota.entrypoint, Input.numAccounts, rawLoadU64, Bind.bind, SolanaM.bind,
        SolanaM.require, SolanaM.fail, countEq]
    simp only [SolanaM.runEntry, hEntry, Prod.mk.injEq] at accepted
    exact absurd accepted.1 (by decide)
