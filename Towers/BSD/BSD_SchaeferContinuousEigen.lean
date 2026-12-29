import Towers.BSD.BSD_SchaeferContinuous

/-!
# Eigenvectors in Fh; the Galois form of Fh/K0 (C1-2)

Route C1, brick 2. For a continuous h (`BSD_ContQ h`,
C1-1), the ε_r-eigenvectors of the Fix-action exist in
Fh: the Dedekind projection over Fix ⧸ ker h is a
nonzero operator (independence of the restricted
automorphisms — distinct cosets give distinct
restrictions exactly by C1-1's closedness), producing
β_r ∈ Fh, β_r ≠ 0, τ.1 β_r = ε_r(τ) β_r, β_r² ∈ K0.
Galois content of Fh/K0 in action form
(`BSD_Fh_galois_certificate_Q`): K0 ≤ Fh, Fh Fix-stable,
action kernel exactly ker h — the fixed-field pair of
ker h ⊲ Fix, finite quotient.
Honesty: model-internal, continuous part only.
Identification OPEN, B-I1 owed. (KLG)/(GEN₂) OPEN.
The typeclass packaging `IsGalois ↥K0 ↥(fixedField H)`
(H = ker h across `fixingSubgroupEquiv`) is NOT landed:
it needs the (b1) identification (probed, ~70 lines)
plus equiv transport (~60), overrunning this ceiling;
carried in action form, a priced follow-up (~140).
No Selmer finiteness, no Sel² = 0 / Ш[2] = 0 claim.-/

namespace Towers.BSD

theorem BSD_mem_K0_Q {x : BSD_KbarQ} :
    x ∈ BSD_K0_Q ↔ ∀ σ : BSD_FixSubgroup_Q, σ.1 x = x := by
  rw [BSD_K0_Q, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx σ
    exact hx σ.1 σ.2
  · intro hx f hf
    exact hx ⟨f, hf⟩

theorem BSD_mem_Fh_Q
    {h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q}
    {x : BSD_KbarQ} :
    x ∈ BSD_Fh_Q h ↔
      ∀ τ : BSD_FixSubgroup_Q, τ ∈ MonoidHom.ker h → τ.1 x = x := by
  rw [BSD_Fh_Q, IntermediateField.mem_fixedField_iff]
  constructor
  · intro hx τ hτ
    exact hx τ.1 ⟨τ, hτ, rfl⟩
  · intro hx f hf
    obtain ⟨τ, hτ, rfl⟩ := hf
    exact hx τ hτ

theorem BSD_K0_le_Fh_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    BSD_K0_Q ≤ BSD_Fh_Q h := by
  intro x hx
  rw [BSD_mem_K0_Q] at hx
  rw [BSD_mem_Fh_Q]
  intro τ _
  exact hx τ

/-- Fh is Fix-stable (ker h normal in Fix). -/
theorem BSD_Fh_stable_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (τ : BSD_FixSubgroup_Q) {z : BSD_KbarQ}
    (hz : z ∈ BSD_Fh_Q h) : τ.1 z ∈ BSD_Fh_Q h := by
  rw [BSD_mem_Fh_Q] at hz ⊢
  intro κ hκ
  haveI : (MonoidHom.ker h).Normal := MonoidHom.normal_ker h
  have hconj : τ⁻¹ * κ * (τ⁻¹)⁻¹ ∈ MonoidHom.ker h :=
    Subgroup.Normal.conj_mem κ hκ τ⁻¹
  rw [inv_inv] at hconj
  have h1 : (τ⁻¹ * κ * τ).1 z = z := hz (τ⁻¹ * κ * τ) hconj
  have hcoe : ((τ⁻¹ * κ * τ : BSD_FixSubgroup_Q) :
      BSD_galoisGroup_Q) = (τ.1)⁻¹ * κ.1 * τ.1 := by
    rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  rw [hcoe, AlgEquiv.mul_apply, AlgEquiv.mul_apply] at h1
  have h1' : (τ.1).symm (κ.1 (τ.1 z)) = z := h1
  have h3 : κ.1 (τ.1 z) = τ.1 z := by
    have h4 := congrArg τ.1 h1'
    rwa [AlgEquiv.apply_symm_apply] at h4
  exact h3

/-- Galois certificate for Fh/K0, action form. -/
theorem BSD_Fh_galois_certificate_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (hcont : BSD_ContQ h) :
    BSD_K0_Q ≤ BSD_Fh_Q h ∧
    (∀ τ : BSD_FixSubgroup_Q, ∀ z ∈ BSD_Fh_Q h,
      τ.1 z ∈ BSD_Fh_Q h) ∧
    (∀ τ : BSD_FixSubgroup_Q,
      (∀ z ∈ BSD_Fh_Q h, τ.1 z = z) ↔
        τ ∈ MonoidHom.ker h) := by
  refine ⟨BSD_K0_le_Fh_Q h,
    fun τ z hz => BSD_Fh_stable_Q h τ hz, fun τ => ?_⟩
  constructor
  · intro hτ
    exact BSD_closed_of_cont_Q h hcont hτ
  · intro hτ z hz
    exact (BSD_mem_Fh_Q.mp hz) τ hτ

noncomputable def BSD_eps_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) (τ : BSD_FixSubgroup_Q) :
    BSD_KbarQ :=
  BSD_signVec_Q (Multiplicative.toAdd (h τ)) r

theorem BSD_eps_one_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) : BSD_eps_Q h r 1 = 1 := by
  show BSD_signVec_Q (Multiplicative.toAdd (h 1)) r = 1
  rw [map_one, toAdd_one]
  exact congrFun BSD_signVec_zero_Q r

theorem BSD_eps_mul_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q)
    (σ τ : BSD_FixSubgroup_Q) :
    BSD_eps_Q h r (σ * τ) = BSD_eps_Q h r σ * BSD_eps_Q h r τ := by
  show BSD_signVec_Q (Multiplicative.toAdd (h (σ * τ))) r = _
  rw [map_mul, toAdd_mul, BSD_signVec_add_Q]
  rfl

theorem BSD_eps_ker_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) {τ : BSD_FixSubgroup_Q}
    (hτ : τ ∈ MonoidHom.ker h) : BSD_eps_Q h r τ = 1 := by
  have h1 : h τ = 1 := hτ
  show BSD_signVec_Q (Multiplicative.toAdd (h τ)) r = 1
  rw [h1, toAdd_one]
  exact congrFun BSD_signVec_zero_Q r

theorem BSD_eps_sq_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) (τ : BSD_FixSubgroup_Q) :
    (BSD_eps_Q h r τ) ^ 2 = 1 := by
  show (BSD_signVec_Q (Multiplicative.toAdd (h τ)) r) ^ 2 = 1
  have h2 := BSD_signVec_sq_Q (Multiplicative.toAdd (h τ))
  have := congrFun h2 r
  rwa [Pi.pow_apply, Pi.one_apply] at this

theorem BSD_fixed_of_sq_eq_one_Q {v : BSD_KbarQ}
    (hv : v ^ 2 = 1) (σ : BSD_galoisGroup_Q) : σ v⁻¹ = v⁻¹ := by
  rcases (sq_eq_one_iff.mp hv) with rfl | rfl
  · simp
  · simp

noncomputable instance BSD_quotientKerFintype_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q) :
    Fintype (BSD_FixSubgroup_Q ⧸ MonoidHom.ker h) :=
  Fintype.ofFinite _

noncomputable def BSD_epsQ_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q)
    (γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h) : BSD_KbarQ :=
  Quotient.lift (fun τ => BSD_eps_Q h r τ)
    (fun a b hab => by
      have hab' : a⁻¹ * b ∈ MonoidHom.ker h :=
        QuotientGroup.leftRel_apply.mp hab
      have hb : b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
      rw [hb, BSD_eps_mul_Q, BSD_eps_ker_Q h r hab', mul_one]) γ

theorem BSD_epsQ_mk_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) (τ : BSD_FixSubgroup_Q) :
    BSD_epsQ_Q h r (QuotientGroup.mk τ) = BSD_eps_Q h r τ :=
  rfl

noncomputable def BSD_FhActHom_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h) :
    BSD_Fh_Q h →ₐ[ℚ] BSD_KbarQ :=
  Quotient.lift
    (fun τ => (τ.1.toAlgHom).comp (BSD_Fh_Q h).val)
    (fun a b hab => by
      have hab' : a⁻¹ * b ∈ MonoidHom.ker h :=
        QuotientGroup.leftRel_apply.mp hab
      have hfix : ∀ z ∈ BSD_Fh_Q h, (a⁻¹ * b).1 z = z :=
        BSD_ker_le_Krho_Q h hab'
      ext x
      have ha : ((a.1.toAlgHom).comp (BSD_Fh_Q h).val) x
          = a.1 x.1 := by
        rw [AlgHom.comp_apply, IntermediateField.coe_val,
          AlgEquiv.coe_toAlgHom]
      have hbv : ((b.1.toAlgHom).comp (BSD_Fh_Q h).val) x
          = b.1 x.1 := by
        rw [AlgHom.comp_apply, IntermediateField.coe_val,
          AlgEquiv.coe_toAlgHom]
      rw [ha, hbv]
      have hb : b = a * (a⁻¹ * b) := (mul_inv_cancel_left a b).symm
      have hcoe : ((a * (a⁻¹ * b) : BSD_FixSubgroup_Q) :
          BSD_galoisGroup_Q) = a.1 * (a⁻¹ * b).1 := by
        rw [Subgroup.coe_mul]
      conv_rhs => rw [hb, hcoe, AlgEquiv.mul_apply, hfix x.1 x.2]) γ

theorem BSD_FhActHom_mk_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (τ : BSD_FixSubgroup_Q) (x : BSD_Fh_Q h) :
    BSD_FhActHom_Q h (QuotientGroup.mk τ) x = τ.1 x.1 := by
  show (τ.1.toAlgHom).comp (BSD_Fh_Q h).val x = τ.1 x.1
  rw [AlgHom.comp_apply, IntermediateField.coe_val,
    AlgEquiv.coe_toAlgHom]

theorem BSD_FhActHom_mem_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h)
    (x : BSD_Fh_Q h) : BSD_FhActHom_Q h γ x ∈ BSD_Fh_Q h := by
  induction γ using Quotient.inductionOn with
  | _ τ =>
    rw [BSD_FhActHom_mk_Q]
    exact BSD_Fh_stable_Q h τ x.2

noncomputable def BSD_dedekindOp_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) (x : BSD_Fh_Q h) : BSD_KbarQ :=
  ∑ γ : (BSD_FixSubgroup_Q ⧸ MonoidHom.ker h),
    (BSD_epsQ_Q h r γ)⁻¹ * BSD_FhActHom_Q h γ x

/-- The Dedekind projection is ε_r-eigen. -/
theorem BSD_dedekindOp_eigen_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (r : BSD_SchaeferRootSet_Q) (τ₀ : BSD_FixSubgroup_Q)
    (x : BSD_Fh_Q h) :
    τ₀.1 (BSD_dedekindOp_Q h r x) =
      BSD_eps_Q h r τ₀ * BSD_dedekindOp_Q h r x := by
  have hinv : (BSD_eps_Q h r τ₀)⁻¹ = BSD_eps_Q h r τ₀ := by
    rcases (sq_eq_one_iff.mp (BSD_eps_sq_Q h r τ₀)) with hh | hh
    · rw [hh]; simp
    · rw [hh]; simp
  have hsq : BSD_eps_Q h r τ₀ * BSD_eps_Q h r τ₀ = 1 := by
    have h2 := BSD_eps_sq_Q h r τ₀
    rwa [pow_two] at h2
  have hterm : ∀ γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h,
      τ₀.1 ((BSD_epsQ_Q h r γ)⁻¹ * BSD_FhActHom_Q h γ x)
        = BSD_eps_Q h r τ₀ *
          ((BSD_epsQ_Q h r ((QuotientGroup.mk τ₀) * γ))⁻¹ *
            BSD_FhActHom_Q h ((QuotientGroup.mk τ₀) * γ) x) := by
    intro γ
    induction γ using Quotient.inductionOn with
    | _ τ =>
      have hcoe : ((τ₀ * τ : BSD_FixSubgroup_Q) :
          BSD_galoisGroup_Q) = τ₀.1 * τ.1 := by simp
      have key : BSD_eps_Q h r τ₀ *
          (BSD_eps_Q h r τ₀ * (BSD_eps_Q h r τ)⁻¹ *
            τ₀.1 (τ.1 x.1))
          = (BSD_eps_Q h r τ)⁻¹ * τ₀.1 (τ.1 x.1) := by
        calc BSD_eps_Q h r τ₀ *
            (BSD_eps_Q h r τ₀ * (BSD_eps_Q h r τ)⁻¹ *
              τ₀.1 (τ.1 x.1))
            = (BSD_eps_Q h r τ)⁻¹ *
              (BSD_eps_Q h r τ₀ * BSD_eps_Q h r τ₀) *
              τ₀.1 (τ.1 x.1) := by ring
          _ = (BSD_eps_Q h r τ)⁻¹ * τ₀.1 (τ.1 x.1) := by
              rw [hsq, mul_one]
      rw [← QuotientGroup.mk_mul, BSD_epsQ_mk_Q, BSD_epsQ_mk_Q,
        BSD_FhActHom_mk_Q, BSD_FhActHom_mk_Q, BSD_eps_mul_Q,
        map_mul, BSD_fixed_of_sq_eq_one_Q (BSD_eps_sq_Q h r τ)
          τ₀.1, hcoe, AlgEquiv.mul_apply, mul_inv, hinv]
      exact key.symm
  unfold BSD_dedekindOp_Q
  rw [map_sum, Finset.sum_congr rfl (fun γ _ => hterm γ),
    ← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft (QuotientGroup.mk τ₀))
    (fun γ => (BSD_epsQ_Q h r γ)⁻¹ * BSD_FhActHom_Q h γ x)

/-- **Eigenvectors in Fh** (headline). -/
theorem BSD_exists_eigen_of_cont_Q
    (h : BSD_FixSubgroup_Q →* Multiplicative BSD_E2_Q)
    (hcont : BSD_ContQ h) (r : BSD_SchaeferRootSet_Q) :
    ∃ β : BSD_KbarQ, β ∈ BSD_Fh_Q h ∧ β ≠ 0 ∧
      (∀ τ : BSD_FixSubgroup_Q,
        τ.1 β = BSD_eps_Q h r τ * β) ∧
      β ^ 2 ∈ BSD_K0_Q := by
  have hAinj : Function.Injective (BSD_FhActHom_Q h) := by
    intro γ₁ γ₂ hγ
    induction γ₁ using Quotient.inductionOn with
    | _ τ₁ =>
    induction γ₂ using Quotient.inductionOn with
    | _ τ₂ =>
      have hfix : ∀ z ∈ BSD_Fh_Q h, (τ₂⁻¹ * τ₁).1 z = z := by
        intro z hz
        have heq0 := AlgHom.ext_iff.mp hγ ⟨z, hz⟩
        rw [BSD_FhActHom_mk_Q, BSD_FhActHom_mk_Q] at heq0
        have heq : τ₁.1 z = τ₂.1 z := heq0
        have hcoe : ((τ₂⁻¹ * τ₁ : BSD_FixSubgroup_Q) :
            BSD_galoisGroup_Q) = (τ₂.1)⁻¹ * τ₁.1 := by
          rw [Subgroup.coe_mul, Subgroup.coe_inv]
        rw [hcoe, AlgEquiv.mul_apply, heq]
        exact AlgEquiv.symm_apply_apply τ₂.1 z
      have hker : τ₂⁻¹ * τ₁ ∈ MonoidHom.ker h :=
        BSD_closed_of_cont_Q h hcont hfix
      have hker2 : τ₁⁻¹ * τ₂ ∈ MonoidHom.ker h := by
        have h2 : (τ₂⁻¹ * τ₁)⁻¹ ∈ MonoidHom.ker h := inv_mem hker
        have hid : (τ₂⁻¹ * τ₁)⁻¹ = τ₁⁻¹ * τ₂ := by group
        rwa [hid] at h2
      exact QuotientGroup.eq.mpr hker2
  have hli : LinearIndependent BSD_KbarQ
      (fun γ => (BSD_FhActHom_Q h γ).toLinearMap) :=
    (linearIndependent_algHom_toLinearMap ℚ (BSD_Fh_Q h)
      BSD_KbarQ).comp (BSD_FhActHom_Q h) hAinj
  obtain ⟨x, hx⟩ : ∃ x : BSD_Fh_Q h,
      BSD_dedekindOp_Q h r x ≠ 0 := by
    by_contra hall
    push_neg at hall
    have hT : (∑ γ, (BSD_epsQ_Q h r γ)⁻¹ •
        (BSD_FhActHom_Q h γ).toLinearMap) = 0 := by
      apply LinearMap.ext
      intro y
      rw [LinearMap.sum_apply]
      have hterm : ∀ γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h,
          ((BSD_epsQ_Q h r γ)⁻¹ •
            (BSD_FhActHom_Q h γ).toLinearMap) y
            = (BSD_epsQ_Q h r γ)⁻¹ * BSD_FhActHom_Q h γ y :=
        fun γ => rfl
      rw [Finset.sum_congr rfl (fun γ _ => hterm γ)]
      simpa [BSD_dedekindOp_Q] using hall y
    have hcoeff := (Fintype.linearIndependent_iff.mp hli)
      (fun γ => (BSD_epsQ_Q h r γ)⁻¹) hT (QuotientGroup.mk 1)
    rw [BSD_epsQ_mk_Q, BSD_eps_one_Q, inv_one] at hcoeff
    exact one_ne_zero hcoeff
  have htermFh : ∀ γ : BSD_FixSubgroup_Q ⧸ MonoidHom.ker h,
      (BSD_epsQ_Q h r γ)⁻¹ * BSD_FhActHom_Q h γ x
        ∈ BSD_Fh_Q h := by
    intro γ
    have hsq : (BSD_epsQ_Q h r γ) ^ 2 = 1 := by
      induction γ using Quotient.inductionOn with
      | _ τ =>
        rw [BSD_epsQ_mk_Q]
        exact BSD_eps_sq_Q h r τ
    rcases (sq_eq_one_iff.mp hsq) with hh | hh
    · rw [hh, inv_one, one_mul]
      exact BSD_FhActHom_mem_Q h γ x
    · rw [hh]
      simp only [inv_neg, inv_one, neg_one_mul]
      exact neg_mem (BSD_FhActHom_mem_Q h γ x)
  refine ⟨BSD_dedekindOp_Q h r x, ?_, hx,
    fun τ => BSD_dedekindOp_eigen_Q h r τ x, ?_⟩
  · exact sum_mem (fun γ _ => htermFh γ)
  · rw [BSD_mem_K0_Q]
    intro τ
    have heig := BSD_dedekindOp_eigen_Q h r τ x
    calc τ.1 ((BSD_dedekindOp_Q h r x) ^ 2)
        = (τ.1 (BSD_dedekindOp_Q h r x)) ^ 2 := by
          rw [map_pow]
      _ = (BSD_eps_Q h r τ) ^ 2 *
            (BSD_dedekindOp_Q h r x) ^ 2 := by
          rw [heig, mul_pow]
      _ = (BSD_dedekindOp_Q h r x) ^ 2 := by
          rw [BSD_eps_sq_Q, one_mul]

end Towers.BSD
