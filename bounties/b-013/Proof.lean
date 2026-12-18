import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

private theorem b013_writeData (quota : AccountView) (off v : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have haddr : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
    unfold AccountView.dataPtr
    rw [UInt64.add_assoc]
  have hto : (AccountView.dataPtr quota + off).toNat =
      (AccountView.dataPtr quota).toNat + off.toNat :=
    u64_add_toNat_noWrap (by omega)
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  refine WritesWithin.weaken ?_ (WritesWithin.writeDataU64 quota off v ?_)
  · intro x hx
    unfold inSpan at hx ⊢
    rw [haddr, hto, h8] at hx
    rw [h72]
    omega
  · rw [haddr, hto]
    omega

private theorem b013_pubkeyCopy (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hoff : (Foundra.SpendQuota.authorityOffset).toNat = 8 := rfl
  have hto : (AccountView.dataPtr quota + Foundra.SpendQuota.authorityOffset).toNat =
      (AccountView.dataPtr quota).toNat + 8 := by
    rw [u64_add_toNat_noWrap (by rw [hoff]; omega), hoff]
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  refine WritesWithin.weaken ?_ (WritesWithin.pubkeyCopy _ _ ?_)
  · intro x hx
    unfold inSpan at hx ⊢
    rw [hto, h32] at hx
    rw [h72]
    omega
  · rw [hto]; omega

private theorem b013_pure {α : Type} {m : SolanaM α} (R : UInt64 → Prop) (hp : PureM m) :
    WritesWithin R m :=
  WritesWithin.of_pureM_any R hp

private theorem b013_initialize (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine WritesWithin.bind (b013_pure _ ?_) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (b013_pubkeyCopy quota authority fits) fun _ =>
    WritesWithin.bind (b013_writeData quota _ _ fits (by decide)) fun _ =>
    WritesWithin.bind (b013_writeData quota _ _ fits (by decide)) fun _ =>
    WritesWithin.bind (b013_writeData quota _ _ fits (by decide)) fun _ =>
    WritesWithin.bind (b013_writeData quota _ _ fits (by decide)) fun _ =>
    b013_writeData quota _ _ fits (by decide)
  exact PureM.bind (PureM.isSigner quota) (fun _ => PureM.require _ _)

private theorem b013_reserve_pure (budget perRequest reserved expected sequence amount : UInt64) :
    PureM (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  intro s a s' h
  unfold Foundra.SpendQuota.reserve at h
  split at h
  · cases h
  · split at h
    · cases h
    · split at h
      · cases h
      · split at h
        · cases h
        · cases h; rfl

private theorem b013_reserveQuota (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota 0)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.readDataU64 quota _)) fun _ =>
    WritesWithin.bind (b013_pure _ (b013_reserve_pure _ _ _ _ _ _)) fun _ =>
    WritesWithin.bind (b013_writeData quota _ _ fits (by decide)) fun _ =>
    b013_writeData quota _ _ fits (by decide)

private theorem b013_parse2_fst (input : Ptr) (s s' : SvmState)
    (r : AccountView × AccountView × ByteSlice × Ptr)
    (h : Input.parse2 input s = .ok r s') : r.1 = Input.firstAccount input := by
  unfold Input.parse2 at h
  simp only [bind_ok_iff] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
  simp only [pure_ok_iff] at h
  rw [h.1]

/-- Every error code produced by `m` is nonzero. -/
private def B013ErrNe {α : Type} (m : SolanaM α) : Prop :=
  ∀ s code s', m s = .err code s' → code ≠ 0

namespace B013ErrNe

theorem bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : B013ErrNe m) (hf : ∀ a, B013ErrNe (f a)) : B013ErrNe (m >>= f) := by
  intro s code s' h
  change SolanaM.bind m f s = .err code s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c st =>
    rw [hm_eq] at h
    cases h
    exact hm s code s' hm_eq
  | ok a st =>
    rw [hm_eq] at h
    exact hf a st code s' h

theorem pure {α : Type} (a : α) : B013ErrNe (Pure.pure a : SolanaM α) := by
  intro s code s' h
  cases h

theorem fail {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    B013ErrNe (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hcode

theorem require {cond : Bool} {code : UInt64} (hcode : code ≠ 0) :
    B013ErrNe (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact fail hcode
  · exact pure ()

theorem cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : b = true → B013ErrNe t) (he : b = false → B013ErrNe e) :
    B013ErrNe (if b then t else e) := by
  cases b with
  | true => exact ht rfl
  | false => exact he rfl

theorem ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : c → B013ErrNe t) (he : ¬ c → B013ErrNe e) :
    B013ErrNe (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact ht hc
  · simp only [hc, ↓reduceIte]; exact he hc

theorem rawLoadU8 (ptr : Ptr) : B013ErrNe (rawLoadU8 ptr) := by
  intro s code s' h; cases h

theorem rawLoadU64 (ptr : Ptr) : B013ErrNe (rawLoadU64 ptr) := by
  intro s code s' h; cases h

theorem rawStoreU64 (ptr v : UInt64) : B013ErrNe (rawStoreU64 ptr v) := by
  intro s code s' h; cases h

theorem readDataU64 (acc : AccountView) (off : UInt64) :
    B013ErrNe (AccountView.readDataU64 acc off) :=
  rawLoadU64 _

theorem writeDataU64 (acc : AccountView) (off v : UInt64) :
    B013ErrNe (AccountView.writeDataU64 acc off v) :=
  rawStoreU64 _ _

theorem isSigner (acc : AccountView) : B013ErrNe (AccountView.isSigner acc) := by
  unfold AccountView.isSigner
  exact bind (rawLoadU8 _) (fun _ => pure _)

theorem isWritable (acc : AccountView) : B013ErrNe (AccountView.isWritable acc) := by
  unfold AccountView.isWritable
  exact bind (rawLoadU8 _) (fun _ => pure _)

theorem requireSigner (acc : AccountView) {err : UInt64} (hcode : err ≠ 0) :
    B013ErrNe (AccountView.requireSigner acc err) := by
  unfold AccountView.requireSigner
  exact bind (isSigner acc) (fun _ => require hcode)

theorem requireWritable (acc : AccountView) {err : UInt64} (hcode : err ≠ 0) :
    B013ErrNe (AccountView.requireWritable acc err) := by
  unfold AccountView.requireWritable
  exact bind (isWritable acc) (fun _ => require hcode)

theorem requireNonDup (acc : AccountView) {err : UInt64} (hcode : err ≠ 0) :
    B013ErrNe (AccountView.requireNonDup acc err) := by
  unfold AccountView.requireNonDup
  exact bind (rawLoadU8 _) (fun _ => require hcode)

theorem pubkeyEq (p1 p2 : Ptr) : B013ErrNe (LeanSVM.pubkeyEq p1 p2) := by
  unfold LeanSVM.pubkeyEq
  refine bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ =>
    cond _ (fun _ => pure _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawLoadU64 _) fun _ => pure _

theorem requireKeyEq (p1 p2 : Ptr) {err : UInt64} (hcode : err ≠ 0) :
    B013ErrNe (LeanSVM.requireKeyEq p1 p2 err) := by
  unfold LeanSVM.requireKeyEq
  exact bind (pubkeyEq p1 p2) (fun _ => require hcode)

theorem pubkeyCopy (dst src : Ptr) : B013ErrNe (LeanSVM.pubkeyCopy dst src) := by
  unfold LeanSVM.pubkeyCopy
  refine bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => bind (rawStoreU64 _ _) fun _ =>
    bind (rawLoadU64 _) fun _ => rawStoreU64 _ _

theorem nextCursor (acc : AccountView) : B013ErrNe (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine bind (rawLoadU8 _) fun _ =>
    cond _ (fun _ => bind (rawLoadU64 _) fun _ => pure _) (fun _ => pure _)

theorem skipAccounts (cursor : Ptr) (rem : UInt64) :
    B013ErrNe (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      B013ErrNe (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    subst hr0
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine bind (nextCursor c) fun _ => ih (r - 1) _ ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
    omega

theorem parse2 (input : Ptr) : B013ErrNe (Input.parse2 input) := by
  unfold Input.parse2
  refine bind (rawLoadU64 _) fun _ => bind (require (by decide)) fun _ =>
    bind (nextCursor _) fun _ => bind (nextCursor _) fun _ =>
    bind (skipAccounts _ _) fun _ => bind (rawLoadU64 _) fun _ => pure _

end B013ErrNe

private theorem b013_reserve_errNe (budget perRequest reserved expected sequence amount : UInt64) :
    B013ErrNe (Foundra.SpendQuota.reserve budget perRequest reserved expected sequence amount) := by
  unfold Foundra.SpendQuota.reserve
  refine B013ErrNe.ite _ (fun _ => B013ErrNe.fail (by decide)) fun _ =>
    B013ErrNe.ite _ (fun _ => B013ErrNe.fail (by decide)) fun _ =>
    B013ErrNe.ite _ (fun _ => B013ErrNe.fail (by decide)) fun _ =>
    B013ErrNe.ite _ (fun _ => B013ErrNe.fail (by decide)) fun _ =>
    B013ErrNe.pure _

private theorem b013_initialize_errNe (quota authority : AccountView) (budget perRequest : UInt64) :
    B013ErrNe (Foundra.SpendQuota.initializeQuota quota authority budget perRequest) := by
  unfold Foundra.SpendQuota.initializeQuota
  refine B013ErrNe.bind (B013ErrNe.requireSigner quota (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.readDataU64 quota 0) fun _ =>
    B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.pubkeyCopy _ _) fun _ =>
    B013ErrNe.bind (B013ErrNe.writeDataU64 quota _ _) fun _ =>
    B013ErrNe.bind (B013ErrNe.writeDataU64 quota _ _) fun _ =>
    B013ErrNe.bind (B013ErrNe.writeDataU64 quota _ _) fun _ =>
    B013ErrNe.bind (B013ErrNe.writeDataU64 quota _ _) fun _ =>
    B013ErrNe.writeDataU64 quota _ _

private theorem b013_reserveQuota_errNe (quota authority : AccountView) (sequence amount : UInt64) :
    B013ErrNe (Foundra.SpendQuota.reserveQuota quota authority sequence amount) := by
  unfold Foundra.SpendQuota.reserveQuota
  refine B013ErrNe.bind (B013ErrNe.readDataU64 quota 0) fun _ =>
    B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireKeyEq _ _ (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.readDataU64 quota _) fun _ =>
    B013ErrNe.bind (B013ErrNe.readDataU64 quota _) fun _ =>
    B013ErrNe.bind (B013ErrNe.readDataU64 quota _) fun _ =>
    B013ErrNe.bind (B013ErrNe.readDataU64 quota _) fun _ =>
    B013ErrNe.bind (b013_reserve_errNe _ _ _ _ _ _) fun _ =>
    B013ErrNe.bind (B013ErrNe.writeDataU64 quota _ _) fun _ =>
    B013ErrNe.writeDataU64 quota _ _

private theorem b013_entrypoint_errNe (input : Ptr) :
    B013ErrNe (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine B013ErrNe.bind (B013ErrNe.rawLoadU64 _) fun _ =>
    B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.parse2 input) fun r => ?_
  obtain ⟨quota, authority, ix, programId⟩ := r
  refine B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireNonDup quota (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireNonDup authority (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireWritable quota (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireSigner authority (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.requireKeyEq _ _ (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.rawLoadU64 _) fun _ =>
    B013ErrNe.bind (B013ErrNe.require (by decide)) fun _ =>
    B013ErrNe.bind (B013ErrNe.rawLoadU64 _) fun _ =>
    B013ErrNe.bind (B013ErrNe.rawLoadU64 _) fun _ =>
    B013ErrNe.bind (B013ErrNe.rawLoadU64 _) fun _ =>
    B013ErrNe.cond _ (fun _ => b013_initialize_errNe quota authority _ _) fun _ =>
    B013ErrNe.cond _ (fun _ => b013_reserveQuota_errNe quota authority _ _) fun _ =>
    B013ErrNe.fail (by decide)

private theorem b013_entrypoint_writes (input : Ptr)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72)
      (Foundra.SpendQuota.entrypoint input) := by
  unfold Foundra.SpendQuota.entrypoint
  refine WritesWithin.bind (b013_pure _ (PureM.numAccounts input)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ => ?_
  intro s a s' hok x hx
  rcases (bind_ok_iff _ _ a s s').mp hok with
    ⟨⟨quota, authority, ix, programId⟩, s1, hparse, hrest⟩
  have hquota : quota = Input.firstAccount input := b013_parse2_fst input s s1 _ hparse
  have hs1 : s1 = s := PureM.parse2 input s _ s1 hparse
  subst hs1
  dsimp only at hrest
  refine (show WritesWithin (inSpan (AccountView.dataPtr (Input.firstAccount input)) 72) _ from ?_)
    s1 a s' hrest x hx
  subst hquota
  refine WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.requireNonDup _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.requireNonDup _)) fun _ =>
    WritesWithin.bind (b013_pure _ ?_) fun _ =>
    WritesWithin.bind (b013_pure _ ?_) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.requireKeyEq _ _ _)) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.dataLen _)) fun _ =>
    WritesWithin.bind (WritesWithin.require _ _ _) fun _ =>
    WritesWithin.bind (b013_pure _ (PureM.loadU64 _ _)) fun operation =>
    WritesWithin.bind (b013_pure _ (PureM.loadU64 _ _)) fun first =>
    WritesWithin.bind (b013_pure _ (PureM.loadU64 _ _)) fun second =>
    WritesWithin.cond _ (fun _ => b013_initialize _ authority first second fits) fun _ =>
    WritesWithin.cond _ (fun _ => b013_reserveQuota _ authority first second fits) fun _ =>
    WritesWithin.fail _ _
  · exact PureM.bind (PureM.isWritable _) (fun _ => PureM.require _ _)
  · exact PureM.bind (PureM.isSigner _) (fun _ => PureM.require _ _)

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    cases h : Foundra.SpendQuota.entrypoint input state with
    | ok u s' =>
      cases u
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      have hs' : s' = result := congrArg Prod.snd accepted
      subst hs'
      rfl
    | err code s' =>
      unfold SolanaM.runEntry at accepted
      rw [h] at accepted
      have hcode : code = 0 := congrArg Prod.fst accepted
      exact absurd hcode (b013_entrypoint_errNe input state code s' h)
  have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    intro hin
    unfold inSpan at hin
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72] at hin
    omega
  exact WritesWithin.readU8_outside (b013_entrypoint_writes input fits) hok hnot
