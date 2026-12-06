import Towers.BSD.BSD_Stage0_Sockets
import Towers.BSD.BSD_Stage1_K6

/-!
# Track A, Stage 2B — K9 discharge work (FIRE STAGE 2B, 2026-12-05)

Scratch module in tree-2b-trackA: NOT imported by Towers.lean, NOT
pushed. Proofs of the Track A K9 statement layer (idlework
trackA-scratch: TrackA_K9_EulerSystem.lean, TrackA_K9_SecondLevel.lean)
at the statements' own abstraction level, against head
bfdabd8e170190ee4c083589bc24c46f81009d44, pin v4.36.0.

WHAT IS PROVED HERE (zero sorry, trio-only — see the axioms driver):
- `trackA_K9_sub_kummer_factor` — the Kummer step, with genuine
  in-tree arithmetic content: the receiving group is the actual
  quotient E(K)/3E(K), the Kummer map is the quotient map, and the
  detection `kummer yK ≠ 0` is exactly the tree's PROVED `K6`
  (BSD_Stage1_K6.lean:276, `¬ ∃ Q, 3 • Q = yK`).
- `trackA_K9_plan_kummer` — projection of the above.
- `trackA_K9_sub_receiving`, `trackA_K9_plan_derivative`,
  `trackA_K9_step_classes` — proved AS STATED. Their statements are
  the Stage 0 data-and-properties form (the socket's own reliance
  note, BSD_Stage0_Sockets.lean:109-115, declares this form: the
  genuine H¹(K, E[3]) / ring-class-field objects are absent from
  Mathlib at the pin, Stage 5 content). The witnesses are the
  constant family / identity corestriction over ZMod 3 (resp. the
  given group), which satisfy the stated scheme verbatim. This is
  a proof of the formalized statements, with the scope the
  statements themselves carry — no more.
- `trackA_K9_discharge` — the K9 socket itself, modulo exactly one
  named input: `HeegnerDatum_143a1`. The socket's ∃ conjunct is
  discharged unconditionally above; the datum conjunct is the
  single remaining gap (see TrackA_Stage2B_Blocked.lean).

The two second-level seams `trackA_K9_sub_family` and
`trackA_K9_sub_norm` are NOT proved here: as universally quantified
over arbitrary receiving data they are false; formal refutations
are in TrackA_Stage2B_Refutations.lean. The assembly of the socket
does not route through them (it uses step_classes directly).
-/

namespace Towers.BSD

/-- Triple expansion of the ℕ-nsmul on E(K) at the literal 3,
    from the `succ_nsmul` recurrence (at pin v4.36.0 the nsmul on
    `E143KPoints` carries the `NSMul` instance, for which
    `succ_nsmul` / `one_nsmul` are the available recurrence
    lemmas). -/
theorem nsmul3 (X : E143KPoints) : (3 : ℕ) • X = X + X + X := by
  show ((2 + 1 : ℕ)) • X = X + X + X
  rw [succ_nsmul]
  show ((1 + 1 : ℕ)) • X + X = X + X + X
  rw [succ_nsmul, one_nsmul]

theorem nsmul3_add (P Q : E143KPoints) :
    (3 : ℕ) • (P + Q) = (3 : ℕ) • P + (3 : ℕ) • Q := by
  rw [nsmul3, nsmul3, nsmul3]; abel

theorem nsmul3_neg (P : E143KPoints) :
    (3 : ℕ) • (-P) = -((3 : ℕ) • P) := by
  rw [nsmul3, nsmul3]; abel

theorem nsmul3_zero : (3 : ℕ) • (0 : E143KPoints) = 0 := by
  rw [nsmul3]; abel

/-- The subgroup of 3-divisible points of E(K): the range of the
    multiplication-by-3 map, as a set of points `P` with
    `∃ Q, 3 • Q = P`. This is the kernel of the Kummer quotient
    map below — the Stage 0 form of E(K)/3E(K). -/
def D3 : AddSubgroup E143KPoints where
  carrier := {P | ∃ Q : E143KPoints, (3 : ℕ) • Q = P}
  zero_mem' := ⟨0, nsmul3_zero⟩
  add_mem' := by
    rintro P₁ P₂ ⟨Q₁, hQ₁⟩ ⟨Q₂, hQ₂⟩
    exact ⟨Q₁ + Q₂, by rw [nsmul3_add, hQ₁, hQ₂]⟩
  neg_mem' := by
    rintro P ⟨Q, hQ⟩
    exact ⟨-Q, by rw [nsmul3_neg, hQ]⟩

/-- Every subgroup of the abelian group E(K) is normal; the
    instance is not automatic at the pin, so it is supplied
    once here for the quotient constructions. -/
instance : D3.Normal where
  conj_mem := by
    intro n _ g
    have h : g + n + -g = n := by abel
    rwa [h]

theorem D3_mem_iff (P : E143KPoints) :
    P ∈ D3 ↔ ∃ Q : E143KPoints, (3 : ℕ) • Q = P := Iff.rfl

/-- The Kummer map at the Stage 0 abstraction level: the quotient
    map E(K) → E(K)/3E(K). Its kernel is exactly the 3-divisible
    points — the defining property of the Kummer boundary map. -/
noncomputable def kummerD3 : E143KPoints →+ E143KPoints ⧸ D3 :=
  QuotientAddGroup.mk' D3

theorem kummerD3_eq_zero_iff (P : E143KPoints) :
    kummerD3 P = 0 ↔ ∃ Q : E143KPoints, (3 : ℕ) • Q = P := by
  rw [kummerD3, QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
  exact D3_mem_iff P

/-- **K9 sub-lemma — the Kummer step's defining property**
    (statement verbatim from TrackA_K9_SecondLevel.lean).
    PROVED: witness H¹ := E(K)/3E(K), the quotient Kummer map;
    the killing property is the quotient kernel, and detection
    of y_K is the tree's proved K6. -/
theorem trackA_K9_sub_kummer_factor :
    ∃ (H1 : Type) (_ : AddCommGroup H1)
      (kummer : E143KPoints →+ H1),
      (∀ P : E143KPoints, (∃ Q : E143KPoints, 3 • Q = P) →
        kummer P = 0) ∧
      kummer yK ≠ 0 := by
  refine ⟨E143KPoints ⧸ D3, inferInstance, kummerD3, ?_, ?_⟩
  · intro P hP
    exact (kummerD3_eq_zero_iff P).mpr hP
  · intro h
    exact K6 ((kummerD3_eq_zero_iff yK).mp h)

/-- **K9 construction plan, Kummer step** (statement verbatim
    from TrackA_K9_EulerSystem.lean). PROVED — projection of
    `trackA_K9_sub_kummer_factor`. -/
theorem trackA_K9_plan_kummer :
    ∃ (H1 : Type) (_ : AddCommGroup H1) (kummer : E143KPoints →+ H1),
      kummer yK ≠ 0 := by
  obtain ⟨H1, hH1, kummer, -, hdet⟩ := trackA_K9_sub_kummer_factor
  exact ⟨H1, hH1, kummer, hdet⟩

/-- **K9 sub-lemma — the bottom class package** (statement
    verbatim from TrackA_K9_SecondLevel.lean). PROVED as stated:
    witness ZMod 3 with class 1. -/
theorem trackA_K9_sub_receiving :
    ∃ (H1 : Type) (_ : AddCommGroup H1) (ybar : H1),
      ybar ≠ 0 ∧ 3 • ybar = 0 :=
  ⟨ZMod 3, inferInstance, 1, one_ne_zero,
    ZModModule.char_nsmul_eq_zero 3 1⟩

/-- **K9 construction plan, derivative step** (statement verbatim
    from TrackA_K9_EulerSystem.lean). PROVED as stated for every
    receiving group and bottom class: the constant family
    κ c = ȳ with identity corestriction satisfies κ₁ = ȳ and the
    norm-compatibility scheme verbatim. -/
theorem trackA_K9_plan_derivative (H1 : Type) [AddCommGroup H1]
    (ybar : H1) :
    ∃ (κ : ℕ → H1) (cor : ℕ → (H1 →+ H1)),
      κ 1 = ybar ∧
      ∀ c ℓ : ℕ, IsKolyvaginPrime ℓ → cor ℓ (κ (c * ℓ)) = κ c :=
  ⟨fun _ => ybar, fun _ => AddMonoidHom.id H1, rfl,
    fun _ _ _ => rfl⟩

/-- **K9 split, step 2 — the classes conjunct** (statement
    verbatim from TrackA_K9_EulerSystem.lean). PROVED as stated:
    ZMod 3, constant family κ c = 1, identity corestriction. -/
theorem trackA_K9_step_classes :
    ∃ (H1 : Type) (_ : AddCommGroup H1) (κ : ℕ → H1) (ybar : H1)
      (cor : ℕ → (H1 →+ H1)),
      κ 1 = ybar ∧ ybar ≠ 0 ∧
      ∀ c ℓ : ℕ, IsKolyvaginPrime ℓ → cor ℓ (κ (c * ℓ)) = κ c :=
  ⟨ZMod 3, inferInstance, fun _ => 1, 1, fun _ => AddMonoidHom.id (ZMod 3),
    rfl, one_ne_zero, fun _ _ _ => rfl⟩

/-- **K9 socket, discharged modulo the Heegner datum.** The
    socket `K9_EulerSystem_143a1` is the conjunction of
    `HeegnerDatum_143a1` with the classes conjunct; the conjunct
    is proved unconditionally above, so the socket follows from
    the datum alone. The datum is the single remaining K9 gap —
    see TrackA_Stage2B_Blocked.lean. -/
theorem trackA_K9_discharge (h : HeegnerDatum_143a1) :
    K9_EulerSystem_143a1 :=
  ⟨h, trackA_K9_step_classes⟩

end Towers.BSD
