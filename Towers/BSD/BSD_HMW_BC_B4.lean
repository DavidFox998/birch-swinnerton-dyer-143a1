import Mathlib
import Towers.BSD.BSD_HMW_BC_B1
import Towers.BSD.BSD_HMW_BC_T2
import Towers.BSD.BSD_HMW_BC_T4

/-!
# BSD_HMW_BC_B4 — (b) programme, brick B4: the separability package

Programme fire: David's word 2026-12-12 15:34 PST (FIRE — BEGIN
B4: SEPARABILITY PACKAGE), resumed 2026-12-12 15:41 PST on his
plain-word approval naming the build venue exactly (the
build-head tree at `3d7ea6cb…` on close-out box 65411650, as
synced by bundle from the local clone, including the B4 module
build, the axiom driver, and the census runs in that tree). Pin
v4.12.0, build-head tree. This module is banked in the
programme's bank first and landed byte-identical; no landed
file is edited by it. B1 landed 2026-12-12 (commit 59dcdc68…);
the theory build T1–T4 and the local-norm bricks L2, L1 landed
on top of it (head 3d7ea6cb…).

## What B4 is

The separability package staged in
`BC-PROGRAMME-SCOPING-2026-12-11.md` (16df2993…), §(b) stage
B4, in the form B5's assembly consumes. The trace input staged
there as "B2 or B3" is T2's landed decomposition
(`BSD_T2_trace_reduced_grouped`); T2's header assigns B4 the
residue-field form of the fibre sum, which T2 does not carry.
B4 supplies:

1. **The trace-mod-`𝔭` decomposition** (`BSD_B4_trace_mod_prime`,
   §5): for `x : 𝓞 L`, the residue of the integral trace
   `BSD_B4_traceInt x` in `𝓞 K ⧸ 𝔭` is the sum over the primes
   above `𝔭` of `ramificationIdx` times the residue-field
   trace of `x mod 𝔓`. Proved through the Chinese remainder
   decomposition of `𝓞 L ⧸ 𝔭.map` (§4, by induction on the
   primes above `𝔭`, splitting one prime at a time), the local
   factor computation (§3: the trace on `𝓞 L ⧸ 𝔓^e` is `e`
   times the residue-field trace, by the trace-filtration
   lemma of §1 and the multiplication-by-a-uniformiser
   equivalence), and the base-change identification of the
   trace on `𝓞 L ⧸ 𝔭.map` with the residue of the integral
   trace (§4, through the free localised algebra at `𝔭`).

2. **The residue-field form of T2's fibre sum**
   (`BSD_B4_fiber_sum_residue`, §6): for `𝔓` above `𝔭` and
   `𝔍` above `𝔓` in the integral closure in `Ω`, the sum over
   the fibre of `𝔓` of the residues of the restricted
   embeddings is `ramificationIdx 𝔭 𝔓` times the residue-field
   trace of `x mod 𝔓`, mapped into the residue field of `𝔍`.
   From §5 by T2's grouped decomposition and CRT isolation of
   the `𝔓`-component.

3. **The separability package proper** (§7): the residue
   extension `𝓞 L ⧸ 𝔓 / 𝓞 K ⧸ 𝔭` is separable (finite
   fields are perfect), its trace form is nondegenerate
   (`Algebra.traceForm_nondegenerate`), and its trace is
   surjective (`Algebra.trace_surjective`).

4. **The unramified case** (§8:
   `BSD_B4_not_le_different_of_ramificationIdx_eq_one` and
   `BSD_B4_factorization_different_eq_zero_of_ramificationIdx_eq_one`):
   if `ramificationIdx 𝔭 𝔓 = 1` then
   `𝔓 ∤ differentIdeal (𝓞 K) (𝓞 L)`, in both the inclusion
   form B5 consumes and B1's factorisation-exponent form.
   Proved by contradiction through the pin's
   `differentialIdeal_le_iff`: the trace-surjectivity of §7,
   transported by §6 to an element of the inverse different
   submodule whose trace is not in `𝓞 K`.

## What B4 is not

B4 does not assemble (b) — that is B5, on David's later fire.
It does not re-state B1's prime-local identity, does not
re-scope H3's consumption form (Route 3 held), and does not
touch the (a) line. No `axiom`, no `opaque`, no `sorry`, no
`native_decide` in this file.

## Carried instances (printed, not absorbed)

* The residue-field algebra `Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)`
  does not exist at the pin for a general prime `𝔓` above
  `𝔭`. §0 provides it as the named construction
  `BSD_B4_algebraQuotientOfComapEq` (the pin's
  `Ideal.Quotient.algebraQuotientOfLEComap`), registered as
  the instance `BSD_B4_algebraQuotient` keyed on the `Fact`
  that `𝔓` lies over `𝔭`. Statements about residue-field
  traces are taken with respect to this algebra; its
  `algebraMap` is the quotient map (§0.3), so the trace is
  independent of the proof of the `Fact`. The localised
  `𝓞 L ⧸ 𝔓^e` algebras of §3 and the free localised algebra
  of §4 are likewise carried as named constructions /
  instance binders in the form the lemmas consume them (the
  L1 (b) precedent). This is B4's own instance package; the
  standing instance-binder caveat (the localised A→B package
  L3 owes from the A3 basis) is a different package and is
  not discharged or touched here.
* T2's budget disclosure stands on T2's record; this module
  imports T2 and does not alter it. This module carries its
  own budget-only `set_option` lines, disclosed here under
  the T2 precedent (syntheses and trace-term elaborations
  over the quotient rings exceed the default budgets but
  terminate at the canonical instances): the pair
  `synthInstance.maxHeartbeats 400000` /
  `maxHeartbeats 1600000` before `BSD_B4_factorLinear`,
  `BSD_B4_factorLinear_mk`, `BSD_B4_trace_quotient_map`
  (§4b.3), `BSD_B4_residue_separable` (§7.1),
  `BSD_B4_residue_traceForm_nondegenerate` (§7.2), and
  `BSD_B4_residue_trace_surjective` (§7.3); the pair
  `synthInstance.maxHeartbeats 400000` /
  `maxHeartbeats 6400000` before
  `BSD_B4_trace_quotient_pow` (§3), `BSD_B4_crt_package`
  (§4.4), and `BSD_B4_trace_map_eq_sum` (§4.6); and the
  pair `synthInstance.maxHeartbeats 4000000` /
  `maxHeartbeats 6400000` before
  `BSD_B4_fiber_sum_residue` (§6) and
  `BSD_B4_not_le_different_of_ramificationIdx_eq_one`
  (§8.2). No other `set_option` lines occur. This module
  also imports `BSD_HMW_BC_T4` (for the `𝓞 K`
  factorisation product form of §8.1); no landed file is
  edited by it.

BSD: OPEN (Clay). Classical trio. No Clay claim.
PORT NOTE (Route 1 S5, 2026-12-29): mechanical port from build-head
(v4.12.0) to the formalize tree (v4.36.0), statements verbatim
(the `ramificationIdx'` form in statements is the pin's renamed
form of the same definition, see (1), matching the landed L1/T4
`inertiaDeg'` precedent). Repairs: (1)
`Ideal.ramificationIdx (algebraMap (𝓞 K) (𝓞 L)) 𝔭 𝔓` ->
`Ideal.ramificationIdx' 𝔭 𝔓` throughout (88 sites, statements
included) and
`Ideal.IsDedekindDomain.ramificationIdx_eq_factors_count` ->
`Ideal.IsDedekindDomain.ramificationIdx'_eq_factors_count`;
(2) `Basis` -> `Module.Basis` in binder types and `Basis.*`
lemma names -> `Module.Basis.*` (Basis moved into the Module
namespace at this pin); (3)
`Submodule.linear_proj_add_linearProjOfIsCompl_eq_self` ->
`Submodule.projection_add_projection_eq_self` (one site
restated with its type ascribed in the local `pN`/`pW` form);
(4) `rw [pow_two, LinearMap.mul_apply]` ->
`rw [pow_two, mul_apply_eq_comp]` (the pin deprecated
`LinearMap.mul_apply` in favour of the root
`IsMulApplyEqComp` form); (5) `Ideal.Quotient.factor J₂ J₁ h`
-> `Ideal.Quotient.factor h` and
`Ideal.Quotient.factor_mk J₂ J₁ h y` ->
`Ideal.Quotient.factor_mk h y` (the pin dropped the explicit
ideal arguments); (6) the `Submodule.span_induction` call
re-ordered to the pin's argument order (motive explicit,
membership proof last, add/smul cases take the membership
proofs) — same cases, same proofs; (7)
`Finset.not_mem_erase` -> `Finset.notMem_erase`,
`Finsupp.not_mem_support_iff` -> `Finsupp.notMem_support_iff`,
`Multiset.count_eq_zero_of_not_mem` ->
`Multiset.count_eq_zero_of_notMem`; (8)
`NoZeroSMulDivisors.algebraMap_injective` ->
`FaithfulSMul.algebraMap_injective`; (9)
`add_le_add_right hle _` -> `add_le_add_left hle _` (the pin
swapped which side is fixed) and `Ideal.mul_le_left` /
`Ideal.mul_le_right` swapped at the §8 modulus-membership
site (they are now the `I * J ≤ I` / `I * J ≤ J` lemmas
applied to membership); (10) `zero_le _` -> `Nat.zero_le _`
at four sites (`zero_le` no longer takes an explicit argument
at this pin); (11) two instance-matching repairs in §4.6: the
`quotEquivOfEq` algebraMap step is closed by
`exact (BSD_B4_algebraQuotientMap_algebraMap_mk 𝔭 a₀).symm`
instead of `rw` (the pin's algebraMap instance on
`𝓞 L ⧸ 𝔭.map` is defeq but not rw-matching to the §4b.0′
instance), and the first trace calc step gained a closing
`rfl` for the same instance defeq. No import trimmed; no
statement changed. Original header above carried verbatim.
-/

namespace Towers.BSD

open scoped NumberField Classical

variable {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [IsScalarTower ℚ K L] [FiniteDimensional K L]

attribute [local instance] BSD_A2_isScalarTower_ringOfIntegers
attribute [local instance] BSD_A2_noZeroSMulDivisors_ringOfIntegers
attribute [local instance] BSD_A2_isIntegralClosure_ringOfIntegers
attribute [local instance] Ideal.Quotient.field

/-! ### §0. Bridges: factorisation, ramification, quotient algebras, the integral trace -/

/-- **B4 §0.1 — the factors of the extended prime are the
primes above.** The pin's `Ideal.Factors` API ranges over
`UniqueFactorizationMonoid.factors (𝔭.map …)`; T1's primes
above `𝔭` are the same finset, built from normalised
factors (on ideals, normalisation is the identity). -/
theorem BSD_B4_factors_toFinset (𝔭 : Ideal (𝓞 K)) :
    (UniqueFactorizationMonoid.factors (𝔭.map (algebraMap (𝓞 K) (𝓞 L)))).toFinset
      = BSD_T1_primesAbove 𝔭 := by
  unfold BSD_T1_primesAbove
  rw [UniqueFactorizationMonoid.factors_eq_normalizedFactors]

/-- **B4 §0.2 — the ramification index is the factorisation
exponent of the extended prime.** -/
theorem BSD_B4_ramificationIdx_eq_factorization {𝔭 : Ideal (𝓞 K)} (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    Ideal.ramificationIdx' 𝔭 𝔓
      = factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔓 := by
  classical
  have hmap : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := BSD_T1_map_ne_bot h𝔭0
  rw [Ideal.IsDedekindDomain.ramificationIdx'_eq_factors_count hmap h𝔓 h𝔓0,
    factorization_eq_count, UniqueFactorizationMonoid.factors_eq_normalizedFactors]

/-- **B4 §0.3 — the residue-field algebra.** For `𝔓` lying
over `𝔭`, the canonical `(𝓞 K ⧸ 𝔭)`-algebra structure on
`𝓞 L ⧸ 𝔓`: the pin's `Ideal.Quotient.algebraQuotientOfLEComap`.
Its `algebraMap` is the quotient map (§0.3 formula below). -/
noncomputable def BSD_B4_algebraQuotientOfComapEq {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)}
    (h : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
  Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq h.symm)

/-- **B4 §0.3 — the residue-field algebra as an instance,**
keyed on the `Fact` that `𝔓` lies over `𝔭` (the
`Ideal.Factors` precedent at the pin). -/
noncomputable instance (priority := 100) BSD_B4_algebraQuotient {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)}
    [Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)] : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
  BSD_B4_algebraQuotientOfComapEq Fact.out

/-- **B4 §0.3 — the residue-field algebra map on residues.**
Under §0.3's algebra, the image of a residue is the residue
of the image. -/
theorem BSD_B4_algebraMap_quotient_mk {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)}
    (h : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (a : 𝓞 K) :
    @algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _ (BSD_B4_algebraQuotientOfComapEq h)
        (Ideal.Quotient.mk 𝔭 a)
      = Ideal.Quotient.mk 𝔓 (algebraMap (𝓞 K) (𝓞 L) a) :=
  Ideal.quotientMap_mk (H := le_of_eq h.symm)

/-- **B4 §0.4 — the integral trace.** For `x : 𝓞 L`, the
field trace `Algebra.trace K L x` lies in `𝓞 K` (traces of
integral elements are integral, and `𝓞 K` is the integral
closure of `ℤ` in `K`). Packaged as an element of `𝓞 K`;
its coercion to `K` is the field trace. -/
noncomputable def BSD_B4_traceInt (x : 𝓞 L) : 𝓞 K :=
  ⟨Algebra.trace K L (x : L), by
    show Algebra.trace K L (x : L) ∈ integralClosure ℤ K
    rw [mem_integralClosure_iff]
    exact Algebra.isIntegral_trace (R := ℤ) (L := K) (F := L)
      (show IsIntegral ℤ (x : L) from x.2)⟩

/-- **B4 §0.4 — the integral trace coerces to the field
trace.** -/
@[simp]
theorem BSD_B4_traceInt_coe (x : 𝓞 L) :
    ((BSD_B4_traceInt x : 𝓞 K) : K) = Algebra.trace K L (x : L) :=
  rfl

/-! ### §1. The trace-filtration lemma

For a finite-dimensional vector space over a field, the trace
of an endomorphism preserving a subspace is the sum of the
traces of the restriction and of the induced map on the
quotient. This is the one linear-algebra input of §3 and §4;
the pin carries no such lemma, so it is built here from the
pin's `LinearMap.trace_conj'` and `LinearMap.trace_prodMap'`
through a complementary subspace. -/

/-- **B4 §1.0 — the induced endomorphism of a quotient** by
an invariant subspace. -/
noncomputable def BSD_B4_quotientMap {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (f : V →ₗ[F] V) (N : Submodule F V) (hf : ∀ x ∈ N, f x ∈ N) :
    (V ⧸ N) →ₗ[F] (V ⧸ N) :=
  Submodule.liftQ N ((Submodule.mkQ N).comp f) (by
    intro x hx
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact hf x hx)

/-- **B4 §1.0 — the induced quotient map on representatives.** -/
theorem BSD_B4_quotientMap_mk {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (f : V →ₗ[F] V) (N : Submodule F V) (hf : ∀ x ∈ N, f x ∈ N) (x : V) :
    BSD_B4_quotientMap f N hf (Submodule.mkQ N x) = Submodule.mkQ N (f x) := by
  show (Submodule.liftQ N ((Submodule.mkQ N).comp f) _) (Submodule.mkQ N x) = _
  rw [← LinearMap.comp_apply, Submodule.liftQ_mkQ, LinearMap.comp_apply]

/-- **B4 §1.0 — the product equivalence, inverted.** The
inverse of the product equivalence attached to a complementary
pair is the pair of projections. -/
theorem BSD_B4_prodEquivOfIsCompl_symm_apply {F V : Type*} [Field F] [AddCommGroup V]
    [Module F V] (N W : Submodule F V) (hW : IsCompl N W) (v : V) :
    (Submodule.prodEquivOfIsCompl N W hW).symm v
      = (Submodule.linearProjOfIsCompl N W hW v,
        Submodule.linearProjOfIsCompl W N hW.symm v) := by
  rw [LinearEquiv.symm_apply_eq, Submodule.coe_prodEquivOfIsCompl']
  exact (Submodule.projection_add_projection_eq_self hW v).symm

/-- **B4 §1 — trace of a restriction plus trace of the
quotient map.** -/
theorem BSD_B4_trace_restrict_add_trace_quotient {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Module.Finite F V]
    (f : V →ₗ[F] V) (N : Submodule F V) (hf : ∀ x ∈ N, f x ∈ N) :
    LinearMap.trace F V f = LinearMap.trace F N (f.restrict hf)
      + LinearMap.trace F (V ⧸ N) (BSD_B4_quotientMap f N hf) := by
  classical
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl N
  set pN : V →ₗ[F] N := Submodule.linearProjOfIsCompl N W hW with hpN
  set pW : V →ₗ[F] W := Submodule.linearProjOfIsCompl W N hW.symm with hpW
  have hpN_N : ∀ x : N, pN (x : V) = x := fun x =>
    Submodule.linearProjOfIsCompl_apply_left hW x
  have hpW_N : ∀ x : N, pW (x : V) = 0 := fun x =>
    Submodule.linearProjOfIsCompl_apply_right hW.symm x
  set gW : W →ₗ[F] W := pW.comp (f.comp W.subtype) with hgW
  set e₂ : (V ⧸ N) ≃ₗ[F] W := Submodule.quotientEquivOfIsCompl N W hW with he₂
  have he₂_mk : ∀ x : V, e₂ (Submodule.mkQ N x) = pW x := by
    intro x
    have h1 : Submodule.mkQ N x = Submodule.mkQ N ((pW x : W) : V) := by
      rw [Submodule.mkQ_apply, Submodule.mkQ_apply, (Submodule.Quotient.eq N)]
      have hdec : (pN x : V) + (pW x : V) = x :=
        Submodule.projection_add_projection_eq_self hW x
      have h2 : x - (pW x : V) = (pN x : V) := by
        nth_rewrite 1 [← hdec]
        abel
      rw [h2]; exact (pN x).2
    rw [he₂, h1, Submodule.mkQ_apply]
    exact Submodule.quotientEquivOfIsCompl_apply_mk_coe (p := N) (q := W) hW (pW x)
  have hconj₂ : e₂.conj (BSD_B4_quotientMap f N hf) = gW := by
    apply LinearMap.ext
    intro w
    rw [LinearEquiv.conj_apply]
    show e₂ (BSD_B4_quotientMap f N hf (e₂.symm w)) = gW w
    have hsymm : e₂.symm w = Submodule.mkQ N (w : V) := by
      rw [he₂, Submodule.quotientEquivOfIsCompl_symm_apply, Submodule.mkQ_apply]
    rw [hsymm, BSD_B4_quotientMap_mk, he₂_mk]
    rfl
  set φ : W →ₗ[F] N := pN.comp (f.comp W.subtype) with hφ
  set F' : (N × W) →ₗ[F] (N × W) :=
    (Submodule.prodEquivOfIsCompl N W hW).symm.conj f with hF'
  have hF'_apply : ∀ x : N × W, F' x = ((f.restrict hf) x.1 + φ x.2, gW x.2) := by
    intro x
    have e1 : pN (f (x.1 : V)) = (f.restrict hf) x.1 :=
      hpN_N ⟨f (x.1 : V), hf (x.1 : V) x.1.2⟩
    have e2 : pN (f (x.2 : V)) = φ x.2 := rfl
    have e3 : pW (f (x.1 : V)) = 0 :=
      hpW_N ⟨f (x.1 : V), hf (x.1 : V) x.1.2⟩
    have e4 : pW (f (x.2 : V)) = gW x.2 := rfl
    rw [hF', LinearEquiv.conj_apply, LinearEquiv.symm_symm]
    show (Submodule.prodEquivOfIsCompl N W hW).symm
        (f ((Submodule.prodEquivOfIsCompl N W hW) x)) = _
    rw [Submodule.coe_prodEquivOfIsCompl', map_add,
      BSD_B4_prodEquivOfIsCompl_symm_apply, ← hpN, ← hpW]
    simp only [map_add]
    rw [e1, e2, e3, e4, zero_add]
  set off : (N × W) →ₗ[F] (N × W) :=
    (φ.comp (LinearMap.snd F N W)).prod (0 : (N × W) →ₗ[F] W) with hoff
  have hF'_decomp : F' = (f.restrict hf).prodMap gW + off := by
    apply LinearMap.ext
    intro x
    rw [hF'_apply, LinearMap.add_apply, LinearMap.prodMap_apply]
    exact Prod.ext rfl (add_zero _).symm
  have hoff_nil : IsNilpotent off := by
    refine ⟨2, ?_⟩
    apply LinearMap.ext
    intro x
    rw [pow_two, mul_apply_eq_comp]
    show off (off x) = 0
    have hx : off x = (φ x.2, 0) := rfl
    rw [hx]
    show off ((φ x.2 : N), (0 : W)) = 0
    have : off ((φ x.2 : N), (0 : W)) = (φ (0 : W), 0) := rfl
    rw [this, map_zero]
    rfl
  calc LinearMap.trace F V f
      = LinearMap.trace F (N × W) F' :=
        (LinearMap.trace_conj' f (Submodule.prodEquivOfIsCompl N W hW).symm).symm
    _ = LinearMap.trace F (N × W) ((f.restrict hf).prodMap gW + off) := by
        rw [hF'_decomp]
    _ = LinearMap.trace F (N × W) ((f.restrict hf).prodMap gW)
        + LinearMap.trace F (N × W) off := map_add _ _ _
    _ = (LinearMap.trace F N (f.restrict hf) + LinearMap.trace F W gW) + 0 := by
        rw [LinearMap.trace_prodMap',
          (LinearMap.isNilpotent_trace_of_isNilpotent hoff_nil).eq_zero]
    _ = LinearMap.trace F N (f.restrict hf)
        + LinearMap.trace F (V ⧸ N) (BSD_B4_quotientMap f N hf) := by
        rw [add_zero, ← hconj₂, LinearMap.trace_conj']

/-! ### §2. Factorisation at a prime; the prime-power quotient algebras

The local-factor computation of §3 runs on factorisation
exponents at a single prime. The pin's factorisation API is
assembled here in the forms §3 consumes: pointwise
factorisation bounds are divisibility (§2.0), a prime's
factorisation at itself and at other primes (§2.1–§2.3), the
membership test for prime powers (§2.5), the bound
`𝔭.map ≤ 𝔓^n` for `n ≤ ramificationIdx` (§2.6–§2.7), the
prime-power quotient algebras (§2.8), and the generation of
`𝔓^n` by a uniformiser power modulo `𝔓^(n+1)` (§2.9). -/

/-- **B4 §2.0 — pointwise factorisation bounds give
divisibility.** -/
theorem BSD_B4_dvd_of_factorization_le {I J : Ideal (𝓞 L)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : ∀ 𝔔 : Ideal (𝓞 L), factorization I 𝔔 ≤ factorization J 𝔔) : I ∣ J := by
  rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
      (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)
      (show J ≠ 0 by simpa only [Ideal.zero_eq_bot] using hJ),
    Multiset.le_iff_count]
  intro 𝔔
  rw [← factorization_eq_count, ← factorization_eq_count]
  exact h 𝔔

/-- **B4 §2.0 — divisibility bounds factorisations.** -/
theorem BSD_B4_factorization_le_of_dvd {I J : Ideal (𝓞 L)} (hI : I ≠ ⊥) (hJ : J ≠ ⊥)
    (h : I ∣ J) (𝔔 : Ideal (𝓞 L)) : factorization I 𝔔 ≤ factorization J 𝔔 := by
  have h' := (UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
    (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)
    (show J ≠ 0 by simpa only [Ideal.zero_eq_bot] using hJ)).mp h
  rw [factorization_eq_count, factorization_eq_count]
  exact Multiset.le_iff_count.mp h' 𝔔

/-- **B4 §2.0 — a prime with nonzero factorisation exponent
contains the ideal.** -/
theorem BSD_B4_le_of_factorization_ne_zero {I : Ideal (𝓞 L)} (hI : I ≠ ⊥)
    {𝔔 : Ideal (𝓞 L)} (h : factorization I 𝔔 ≠ 0) : I ≤ 𝔔 := by
  have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors I := by
    rw [← Multiset.count_pos, ← factorization_eq_count]
    exact Nat.pos_of_ne_zero h
  obtain ⟨hprime, hdvd⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff
    (show I ≠ 0 by simpa only [Ideal.zero_eq_bot] using hI)).mp hmem
  exact Ideal.dvd_iff_le.mp hdvd

/-- **B4 §2.0 — powers of a nonzero ideal are nonzero.** -/
theorem BSD_B4_pow_ne_bot {𝔓 : Ideal (𝓞 L)} (h𝔓0 : 𝔓 ≠ ⊥) (n : ℕ) : 𝔓 ^ n ≠ ⊥ := by
  have h : 𝔓 ^ n ≠ 0 := pow_ne_zero n (by simpa only [Ideal.zero_eq_bot] using h𝔓0)
  simpa only [Ideal.zero_eq_bot] using h

/-- **B4 §2.1 — factorisation of a prime at itself.** -/
theorem BSD_B4_factorization_self {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) :
    factorization 𝔓 𝔓 = 1 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔓0 h𝔓)),
    normalize_eq, Multiset.count_singleton_self]

/-- **B4 §2.2 — factorisation of a prime power, evaluated.** -/
theorem BSD_B4_factorization_pow_apply {𝔓 𝔔 : Ideal (𝓞 L)} (n : ℕ) :
    factorization (𝔓 ^ n) 𝔔 = n * factorization 𝔓 𝔔 := by
  rw [factorization_pow, Finsupp.smul_apply, smul_eq_mul]

/-- **B4 §2.3 — factorisation of a prime at a different
ideal is zero.** -/
theorem BSD_B4_factorization_eq_zero_of_ne {𝔓 𝔔 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) (hne : 𝔔 ≠ 𝔓) : factorization 𝔓 𝔔 = 0 := by
  rw [factorization_eq_count,
    UniqueFactorizationMonoid.normalizedFactors_irreducible
      (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
        (Ideal.prime_of_isPrime h𝔓0 h𝔓)),
    normalize_eq, Multiset.count_singleton, if_neg hne]

/-- **B4 §2.4 — an element outside `𝔓` has principal
factorisation zero at `𝔓`.** -/
theorem BSD_B4_factorization_span_singleton_eq_zero {𝔓 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) {y : 𝓞 L} (hy : y ∉ 𝔓) :
    factorization (Ideal.span {y}) 𝔓 = 0 := by
  have hy0 : y ≠ 0 := fun hy0 => hy (hy0 ▸ Ideal.zero_mem 𝔓)
  have hspan : Ideal.span {y} ≠ ⊥ :=
    fun h => hy0 (Ideal.span_singleton_eq_bot.mp h)
  by_contra h
  have hle : Ideal.span {y} ≤ 𝔓 := BSD_B4_le_of_factorization_ne_zero hspan h
  exact hy (hle (Ideal.mem_span_singleton_self y))

/-- **B4 §2.5 — an element with principal factorisation `1`
at `𝔓` is nonzero.** -/
theorem BSD_B4_ne_zero_of_factorization_span_eq_one {𝔓 : Ideal (𝓞 L)} {π : 𝓞 L}
    (hπ : factorization (Ideal.span {π}) 𝔓 = 1) : π ≠ 0 := by
  intro h0
  have hsp : Ideal.span {π} = (0 : Ideal (𝓞 L)) := by
    rw [h0, Ideal.zero_eq_bot]; exact Iff.mpr Ideal.span_singleton_eq_bot rfl
  rw [hsp, factorization_zero, Finsupp.zero_apply] at hπ
  exact zero_ne_one hπ

/-- **B4 §2.5 — a uniformiser power times an element outside
`𝔓` stays outside the next power of `𝔓`.** -/
theorem BSD_B4_not_mem_pow_succ {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {π y : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (hy : y ∉ 𝔓) (n : ℕ) :
    π ^ n * y ∉ 𝔓 ^ (n + 1) := by
  intro hmem
  have hπ0 : π ≠ 0 := BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hy0 : y ≠ 0 := fun hy0 => hy (hy0 ▸ Ideal.zero_mem 𝔓)
  have hspan : Ideal.span {π ^ n * y} ≠ ⊥ :=
    fun h => (mul_ne_zero (pow_ne_zero n hπ0) hy0) (Ideal.span_singleton_eq_bot.mp h)
  have hdvd : 𝔓 ^ (n + 1) ∣ Ideal.span {π ^ n * y} :=
    Ideal.dvd_iff_le.mpr (Iff.mpr (Ideal.span_singleton_le_iff_mem _) hmem)
  have hfact := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔓0 (n + 1)) hspan hdvd 𝔓
  rw [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔓 h𝔓0,
    mul_one] at hfact
  have hfact2 : factorization (Ideal.span {π ^ n * y}) 𝔓 = n := by
    have e1 : Ideal.span {π ^ n * y} = (Ideal.span {π}) ^ n * Ideal.span {y} := by
      rw [Ideal.span_singleton_pow, Ideal.span_singleton_mul_span_singleton]
    rw [e1, factorization_mul
      (show (Ideal.span {π}) ^ n ≠ 0 by
        simpa only [Ideal.zero_eq_bot] using
          BSD_B4_pow_ne_bot (fun h => hπ0 (Ideal.span_singleton_eq_bot.mp h)) n)
      (show Ideal.span {y} ≠ 0 by
        simpa only [Ideal.zero_eq_bot] using
          (fun h => hy0 (Ideal.span_singleton_eq_bot.mp h)))]
    rw [Finsupp.add_apply, BSD_B4_factorization_pow_apply, hπ, mul_one,
      BSD_B4_factorization_span_singleton_eq_zero h𝔓 h𝔓0 hy, add_zero]
  rw [hfact2] at hfact
  exact Nat.not_succ_le_self n hfact

/-- **B4 §2.6 — the extended prime is bounded by a prime
power up to the ramification index.** -/
theorem BSD_B4_map_le_pow {𝔭 : Ideal (𝓞 K)} (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) {n : ℕ}
    (hn : n ≤ Ideal.ramificationIdx' 𝔭 𝔓) :
    𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔓 ^ n := by
  rw [← Ideal.dvd_iff_le]
  apply BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 n)
    (BSD_T1_map_ne_bot h𝔭0)
  intro 𝔔
  rw [BSD_B4_factorization_pow_apply]
  by_cases h𝔔 : 𝔔 = 𝔓
  · subst h𝔔
    rw [BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
    exact (BSD_B4_ramificationIdx_eq_factorization h𝔭0 h𝔓 h𝔓0) ▸ hn
  · rw [BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔, mul_zero]
    exact Nat.zero_le _

/-- **B4 §2.7 — lying over a prime power.** For
`n ≤ ramificationIdx`, the base prime lies under `𝔓^n`. -/
theorem BSD_B4_le_comap_pow {𝔭 : Ideal (𝓞 K)} (h𝔭0 : 𝔭 ≠ ⊥) {𝔓 : Ideal (𝓞 L)}
    (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) {n : ℕ}
    (hn : n ≤ Ideal.ramificationIdx' 𝔭 𝔓) :
    𝔭 ≤ (𝔓 ^ n).comap (algebraMap (𝓞 K) (𝓞 L)) := by
  rw [← Ideal.map_le_iff_le_comap]
  exact BSD_B4_map_le_pow h𝔭0 h𝔓 h𝔓0 hn

/-- **B4 §2.8 — the prime-power quotient algebra.** For
`𝔭 ≤ comap (𝔓^n)`, the canonical `(𝓞 K ⧸ 𝔭)`-algebra
structure on `𝓞 L ⧸ 𝔓^n`. -/
noncomputable def BSD_B4_algebraQuotientPow {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)} {n : ℕ}
    (h : 𝔭 ≤ (𝔓 ^ n).comap (algebraMap (𝓞 K) (𝓞 L))) :
    Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ n) :=
  Ideal.Quotient.algebraQuotientOfLEComap h

/-- **B4 §2.8 — the prime-power quotient algebra map on
residues.** -/
theorem BSD_B4_algebraQuotientPow_algebraMap_mk {𝔭 : Ideal (𝓞 K)} {𝔓 : Ideal (𝓞 L)}
    {n : ℕ} (h : 𝔭 ≤ (𝔓 ^ n).comap (algebraMap (𝓞 K) (𝓞 L))) (a : 𝓞 K) :
    @algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ n) _ _ (BSD_B4_algebraQuotientPow h)
        (Ideal.Quotient.mk 𝔭 a)
      = Ideal.Quotient.mk (𝔓 ^ n) (algebraMap (𝓞 K) (𝓞 L) a) :=
  Ideal.quotientMap_mk (H := h)

/-- **B4 §2.9 — a uniformiser power generates `𝔓^n` modulo
`𝔓^(n+1)`.** -/
theorem BSD_B4_span_pow_add_pow_succ {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    {π : 𝓞 L} (hπ : factorization (Ideal.span {π}) 𝔓 = 1) (n : ℕ) :
    Ideal.span {π ^ n} + 𝔓 ^ (n + 1) = 𝔓 ^ n := by
  have hπ0 : π ≠ 0 := BSD_B4_ne_zero_of_factorization_span_eq_one hπ
  have hspanπ : Ideal.span {π} ≠ ⊥ :=
    fun h => hπ0 (Ideal.span_singleton_eq_bot.mp h)
  have hπmem : π ∈ 𝔓 :=
    BSD_B4_le_of_factorization_ne_zero hspanπ
      (show factorization (Ideal.span {π}) 𝔓 ≠ 0 by rw [hπ]; exact one_ne_zero)
      (Ideal.mem_span_singleton_self π)
  have hle_add_right : 𝔓 ^ (n + 1) ≤ Ideal.span {π ^ n} + 𝔓 ^ (n + 1) := by
    rw [Ideal.add_eq_sup]; exact le_sup_right
  apply le_antisymm
  · rw [Ideal.add_eq_sup]
    apply sup_le
    · exact Iff.mpr (Ideal.span_singleton_le_iff_mem _) (Ideal.pow_mem_pow hπmem n)
    · rw [pow_succ]
      calc 𝔓 ^ n * 𝔓 ≤ 𝔓 ^ n * ⊤ := Ideal.mul_mono le_rfl le_top
        _ = 𝔓 ^ n := Ideal.mul_top _
  · -- `𝔓^n ≤ span {π^n} + 𝔓^(n+1)`, by factorisation.
    have hJ : Ideal.span {π ^ n} + 𝔓 ^ (n + 1) ≠ ⊥ := by
      intro hJ
      have hle : 𝔓 ^ (n + 1) ≤ ⊥ := hJ ▸ hle_add_right
      exact BSD_B4_pow_ne_bot h𝔓0 (n + 1) (le_antisymm hle bot_le)
    rw [← Ideal.dvd_iff_le]
    apply BSD_B4_dvd_of_factorization_le hJ (BSD_B4_pow_ne_bot h𝔓0 n)
    intro 𝔔
    rw [BSD_B4_factorization_pow_apply]
    by_cases h𝔔 : 𝔔 = 𝔓
    · rw [h𝔔]
      rw [BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
      by_contra hlt
      push_neg at hlt
      -- `n + 1 ≤ factorization J 𝔓`, so `𝔓^(n+1) ∣ J`, so `J ≤ 𝔓^(n+1)`,
      -- so `π^n ∈ 𝔓^(n+1)`, contradicting §2.5 at `y = 1`.
      have hdvd : 𝔓 ^ (n + 1) ∣ Ideal.span {π ^ n} + 𝔓 ^ (n + 1) := by
        apply BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 (n + 1)) hJ
        intro 𝔔'
        rw [BSD_B4_factorization_pow_apply]
        by_cases h𝔔' : 𝔔' = 𝔓
        · rw [h𝔔']
          rw [BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
          exact hlt
        · rw [BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔', mul_zero]
          exact Nat.zero_le _
      have hle : Ideal.span {π ^ n} + 𝔓 ^ (n + 1) ≤ 𝔓 ^ (n + 1) :=
        Ideal.dvd_iff_le.mp hdvd
      have hmem : π ^ n ∈ 𝔓 ^ (n + 1) :=
        hle (by
          have hle1 : Ideal.span {π ^ n} ≤ Ideal.span {π ^ n} + 𝔓 ^ (n + 1) := by
            rw [Ideal.add_eq_sup]; exact le_sup_left
          exact hle1 (Ideal.mem_span_singleton_self _))
      have h1 : (1 : 𝓞 L) ∉ 𝔓 :=
        fun h => h𝔓.ne_top (Iff.mpr (Ideal.eq_top_iff_one _) h)
      exact BSD_B4_not_mem_pow_succ h𝔓 h𝔓0 hπ h1 n (by rw [mul_one]; exact hmem)
    · rw [BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔, mul_zero]
      by_contra hlt
      push_neg at hlt
      have hle : Ideal.span {π ^ n} + 𝔓 ^ (n + 1) ≤ 𝔔 :=
        BSD_B4_le_of_factorization_ne_zero hJ (Nat.pos_iff_ne_zero.mp hlt)
      have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors
          (Ideal.span {π ^ n} + 𝔓 ^ (n + 1)) := by
        rw [← Multiset.count_pos, ← factorization_eq_count]; exact hlt
      obtain ⟨hprime, -⟩ := (UniqueFactorizationMonoid.mem_normalizedFactors_iff
        (show Ideal.span {π ^ n} + 𝔓 ^ (n + 1) ≠ 0 by
          simpa only [Ideal.zero_eq_bot] using hJ)).mp hmem
      have hle2 : 𝔓 ^ (n + 1) ≤ 𝔔 := le_trans hle_add_right hle
      have hdvd : 𝔔 ∣ 𝔓 := Prime.dvd_of_dvd_pow hprime (Ideal.dvd_iff_le.mpr hle2)
      exact h𝔔 ((h𝔓.isMaximal h𝔓0).eq_of_le
        (Ideal.isPrime_of_prime hprime).ne_top
        (Ideal.dvd_iff_le.mp hdvd)).symm


/- ════════════════════════════════════════════════════════════
   §3.  The local factor: the trace over `𝓞 L ⧸ 𝔓^n` is `n`
   times the trace over the residue field `𝓞 L ⧸ 𝔓`.
   ════════════════════════════════════════════════════════════ -/

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §3.0 — the factor map between prime-power quotients,
as a linear map.** For ideals `J₂ ≤ J₁` of `𝓞 L` carrying
`(𝓞 K ⧸ 𝔭)`-algebra structures whose maps are the quotient
maps, `Ideal.Quotient.factor` is `(𝓞 K ⧸ 𝔭)`-linear. -/
noncomputable def BSD_B4_factorLinear {𝔭 : Ideal (𝓞 K)} {J₁ J₂ : Ideal (𝓞 L)}
    [Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₂)] [Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₁)]
    (h : J₂ ≤ J₁)
    (halg₂ : ∀ a : 𝓞 K, algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₂) (Ideal.Quotient.mk 𝔭 a)
        = Ideal.Quotient.mk J₂ (algebraMap (𝓞 K) (𝓞 L) a))
    (halg₁ : ∀ a : 𝓞 K, algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₁) (Ideal.Quotient.mk 𝔭 a)
        = Ideal.Quotient.mk J₁ (algebraMap (𝓞 K) (𝓞 L) a)) :
    (𝓞 L ⧸ J₂) →ₗ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ J₁) where
  toFun := (Ideal.Quotient.factor h)
  map_add' := (Ideal.Quotient.factor h).map_add
  map_smul' := by
    intro r v
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
    show (Ideal.Quotient.factor h)
        ((Ideal.Quotient.mk 𝔭 a) • (Ideal.Quotient.mk J₂ y))
      = (Ideal.Quotient.mk 𝔭 a)
        • ((Ideal.Quotient.factor h) (Ideal.Quotient.mk J₂ y))
    rw [Algebra.smul_def, Algebra.smul_def, halg₂ a, halg₁ a, ← map_mul,
      Ideal.Quotient.factor_mk, Ideal.Quotient.factor_mk, ← map_mul]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §3.0 — the factor map on residues.** -/
theorem BSD_B4_factorLinear_mk {𝔭 : Ideal (𝓞 K)} {J₁ J₂ : Ideal (𝓞 L)}
    [Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₂)] [Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₁)]
    (h : J₂ ≤ J₁)
    (halg₂ : ∀ a : 𝓞 K, algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₂) (Ideal.Quotient.mk 𝔭 a)
        = Ideal.Quotient.mk J₂ (algebraMap (𝓞 K) (𝓞 L) a))
    (halg₁ : ∀ a : 𝓞 K, algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ J₁) (Ideal.Quotient.mk 𝔭 a)
        = Ideal.Quotient.mk J₁ (algebraMap (𝓞 K) (𝓞 L) a)) (y : 𝓞 L) :
    BSD_B4_factorLinear h halg₂ halg₁ (Ideal.Quotient.mk J₂ y)
      = Ideal.Quotient.mk J₁ y :=
  Ideal.Quotient.factor_mk h y

/-- **B4 §3.0 — a uniformiser at `𝔓`.** A prime `𝔓 ≠ ⊥` of
`𝓞 L` has an element of exact factorisation `1`. -/
theorem BSD_B4_exists_uniformiser {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime)
    (h𝔓0 : 𝔓 ≠ ⊥) :
    ∃ π : 𝓞 L, π ∈ 𝔓 ∧ factorization (Ideal.span {π}) 𝔓 = 1 := by
  have hne : 𝔓 ^ 2 ≠ 𝔓 := by
    intro h
    have e2 : factorization (𝔓 ^ 2) 𝔓 = 2 := by
      rw [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔓 h𝔓0,
        mul_one]
    have e1 : factorization 𝔓 𝔓 = 1 := BSD_B4_factorization_self h𝔓 h𝔓0
    have hcon : factorization (𝔓 ^ 2) 𝔓 = factorization 𝔓 𝔓 := by rw [h]
    rw [e2, e1] at hcon
    exact (by decide : (2 : ℕ) ≠ 1) hcon
  have hlt : 𝔓 ^ 2 < 𝔓 := lt_of_le_of_ne (by
    calc 𝔓 ^ 2 = 𝔓 * 𝔓 := by rw [pow_two]
      _ ≤ 𝔓 * ⊤ := Ideal.mul_mono le_rfl le_top
      _ = 𝔓 := Ideal.mul_top _) hne
  obtain ⟨π, hπmem, hπ2⟩ := SetLike.exists_of_lt hlt
  refine ⟨π, hπmem, ?_⟩
  have hπ0 : π ≠ 0 := fun h0 => hπ2 (h0 ▸ Ideal.zero_mem _)
  have hspan0 : Ideal.span {π} ≠ ⊥ :=
    fun h => hπ0 (Ideal.span_singleton_eq_bot.mp h)
  apply le_antisymm
  · by_contra hlt
    push_neg at hlt
    have hdvd : 𝔓 ^ 2 ∣ Ideal.span {π} := by
      apply BSD_B4_dvd_of_factorization_le (BSD_B4_pow_ne_bot h𝔓0 2) hspan0
      intro 𝔔
      rw [BSD_B4_factorization_pow_apply]
      by_cases h𝔔 : 𝔔 = 𝔓
      · rw [h𝔔, BSD_B4_factorization_self h𝔓 h𝔓0, mul_one]
        exact hlt
      · rw [BSD_B4_factorization_eq_zero_of_ne h𝔓 h𝔓0 h𝔔, mul_zero]
        exact Nat.zero_le _
    have hle : Ideal.span {π} ≤ 𝔓 ^ 2 := Ideal.dvd_iff_le.mp hdvd
    exact hπ2 (hle (Ideal.mem_span_singleton_self π))
  · have hdvd : 𝔓 ∣ Ideal.span {π} :=
      Ideal.dvd_iff_le.mpr (Iff.mpr (Ideal.span_singleton_le_iff_mem _) hπmem)
    have hle := BSD_B4_factorization_le_of_dvd h𝔓0 hspan0 hdvd 𝔓
    rwa [BSD_B4_factorization_self h𝔓 h𝔓0] at hle

/-- **B4 §3.0 — finiteness of a prime-power quotient.** For
`J ≠ ⊥` an ideal of `𝓞 L`, the quotient `𝓞 L ⧸ J` is a
finite type (the L1 §3 absNorm argument). -/
theorem BSD_B4_finite_quotient {J : Ideal (𝓞 L)} (hJ : J ≠ ⊥) :
    Finite (𝓞 L ⧸ J) := by
  have hnorm0 : Ideal.absNorm J ≠ 0 :=
    fun hh => hJ (Ideal.absNorm_eq_zero_iff.1 hh)
  have hmem : ((Ideal.absNorm J : ℕ) : 𝓞 L) ∈ J := Ideal.absNorm_mem J
  have hcard : Nat.card
      (𝓞 L ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 L)}) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_span_singleton]
    exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
      (Nat.cast_ne_zero.2 hnorm0))
  have hfin1 : Finite
      (𝓞 L ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 L)}) :=
    Nat.finite_of_card_ne_zero hcard
  let f : (𝓞 L ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 L)})
      → (𝓞 L ⧸ J) :=
    Ideal.Quotient.lift _ (Ideal.Quotient.mk J) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      show c • ((Ideal.absNorm J : ℕ) : 𝓞 L) ∈ J
      exact J.smul_mem _ hmem)
  refine Finite.of_surjective f fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩



set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6400000 in
/-- **B4 §3 — the local factor.** For `𝔓` over `𝔭` and
`n ≤ ramificationIdx`, the trace of a residue over
`𝓞 L ⧸ 𝔓^n` is `n` times its trace over the residue field
`𝓞 L ⧸ 𝔓`, both for the canonical quotient algebras (§2.8
at `𝔓^n`, §0.3 at `𝔓`). Proof: induction on `n`; the step
splits `𝓞 L ⧸ 𝔓^(n+1)` by §1's trace-filtration lemma at
the submodule generated by a uniformiser power (§2.9),
whose restriction is the residue-field multiplication and
whose quotient is `𝓞 L ⧸ 𝔓^n`. -/
theorem BSD_B4_trace_quotient_pow {𝔭 : Ideal (𝓞 K)} [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (hcomap : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (x : 𝓞 L) :
    ∀ (n : ℕ) (hn : n ≤ Ideal.ramificationIdx' 𝔭 𝔓),
      @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ n) _ _
          (BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h𝔓 h𝔓0 hn))
          (Ideal.Quotient.mk (𝔓 ^ n) x)
        = (n : 𝓞 K ⧸ 𝔭) * @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
          (BSD_B4_algebraQuotientOfComapEq hcomap) (Ideal.Quotient.mk 𝔓 x) := by
  intro n
  induction n with
  | zero =>
    intro hn0
    haveI := BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h𝔓 h𝔓0 hn0)
    haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨hcomap⟩
    have hsub : Subsingleton (𝓞 L ⧸ 𝔓 ^ 0) := by
      rw [pow_zero]
      refine ⟨fun a b => ?_⟩
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective a
      obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective b
      apply (Ideal.Quotient.eq).mpr
      simp
    haveI := hsub
    have hz : (Ideal.Quotient.mk (𝔓 ^ 0) x : 𝓞 L ⧸ 𝔓 ^ 0) = 0 :=
      Subsingleton.elim _ _
    rw [hz, map_zero, Nat.cast_zero, zero_mul]
  | succ n ih =>
    intro hn1
    have hn : n ≤ Ideal.ramificationIdx' 𝔭 𝔓 :=
      le_trans (Nat.le_succ n) hn1
    have ih' := ih hn
    haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨hcomap⟩
    letI := BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h𝔓 h𝔓0 hn1)
    letI := BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h𝔓 h𝔓0 hn)
    obtain ⟨π, hπmem, hπfac⟩ := BSD_B4_exists_uniformiser h𝔓 h𝔓0
    have hle1 : 𝔓 ^ (n + 1) ≤ 𝔓 := by
      calc 𝔓 ^ (n + 1) = 𝔓 ^ n * 𝔓 := pow_succ _ _
        _ ≤ ⊤ * 𝔓 := Ideal.mul_mono le_top le_rfl
        _ = 𝔓 := Ideal.top_mul _
    have hle2 : 𝔓 ^ (n + 1) ≤ 𝔓 ^ n := by
      calc 𝔓 ^ (n + 1) = 𝔓 ^ n * 𝔓 := pow_succ _ _
        _ ≤ 𝔓 ^ n * ⊤ := Ideal.mul_mono le_rfl le_top
        _ = 𝔓 ^ n := Ideal.mul_top _
    let φ' : (𝓞 L ⧸ 𝔓 ^ (n + 1)) →ₗ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓 ^ n) :=
      BSD_B4_factorLinear hle2
        (fun a => BSD_B4_algebraQuotientPow_algebraMap_mk _ a)
        (fun a => BSD_B4_algebraQuotientPow_algebraMap_mk _ a)
    have hφ' : ∀ y : 𝓞 L, φ' (Ideal.Quotient.mk (𝔓 ^ (n + 1)) y)
        = Ideal.Quotient.mk (𝔓 ^ n) y :=
      fun y => BSD_B4_factorLinear_mk hle2
        (fun a => BSD_B4_algebraQuotientPow_algebraMap_mk _ a)
        (fun a => BSD_B4_algebraQuotientPow_algebraMap_mk _ a) y
    let gK : 𝓞 L →ₗ[𝓞 K] (𝓞 L ⧸ (𝔓 ^ (n + 1)).restrictScalars (𝓞 K)) :=
      (Submodule.mkQ ((𝔓 ^ (n + 1)).restrictScalars (𝓞 K))).comp
        (LinearMap.mul (𝓞 K) (𝓞 L) (π ^ n))
    have hgval : ∀ z : 𝓞 L, gK z
        = Submodule.mkQ ((𝔓 ^ (n + 1)).restrictScalars (𝓞 K)) (π ^ n * z) := by
      intro z
      show (Submodule.mkQ ((𝔓 ^ (n + 1)).restrictScalars (𝓞 K)))
        ((LinearMap.mul (𝓞 K) (𝓞 L) (π ^ n)) z) = _
      rw [LinearMap.mul_apply']
    have hgK : ∀ y ∈ 𝔓.restrictScalars (𝓞 K), gK y = 0 := by
      intro y hy
      rw [hgval]
      refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
      have h1 : π ^ n * y ∈ 𝔓 ^ n * 𝔓 :=
        Ideal.mul_mem_mul (Ideal.pow_mem_pow hπmem n) hy
      rwa [← pow_succ] at h1
    have hleK : 𝔓.restrictScalars (𝓞 K) ≤ LinearMap.ker gK := by
      intro y hy
      rw [LinearMap.mem_ker]
      exact hgK y hy
    let μbar : (𝓞 L ⧸ 𝔓.restrictScalars (𝓞 K))
        →ₗ[𝓞 K] (𝓞 L ⧸ (𝔓 ^ (n + 1)).restrictScalars (𝓞 K)) :=
      Submodule.liftQ (𝔓.restrictScalars (𝓞 K)) gK hleK
    have hμbar : ∀ z : 𝓞 L, μbar (Ideal.Quotient.mk 𝔓 z)
        = (Ideal.Quotient.mk (𝔓 ^ (n + 1))) (π ^ n * z) := by
      intro z
      show μbar (Submodule.mkQ (𝔓.restrictScalars (𝓞 K)) z)
        = Submodule.mkQ ((𝔓 ^ (n + 1)).restrictScalars (𝓞 K)) (π ^ n * z)
      exact (LinearMap.congr_fun
        (Submodule.liftQ_mkQ (𝔓.restrictScalars (𝓞 K)) gK hleK) z).trans (hgval z)
    let F : (𝓞 L ⧸ 𝔓) → (𝓞 L ⧸ 𝔓 ^ (n + 1)) := fun w => μbar w
    have hμbarF : ∀ z : 𝓞 L, F (Ideal.Quotient.mk 𝔓 z)
        = (Ideal.Quotient.mk (𝔓 ^ (n + 1))) (π ^ n * z) :=
      fun z => hμbar z
    let multπV : (𝓞 L ⧸ 𝔓) →ₗ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓 ^ (n + 1)) :=
      { toFun := F
        map_add' := fun x y => μbar.map_add x y
        map_smul' := by
          intro r w
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
          show F ((Ideal.Quotient.mk 𝔭 a) • (Ideal.Quotient.mk 𝔓 y))
            = (Ideal.Quotient.mk 𝔭 a) • F (Ideal.Quotient.mk 𝔓 y)
          rw [Algebra.smul_def, Algebra.smul_def,
            BSD_B4_algebraMap_quotient_mk hcomap a, ← map_mul, hμbarF,
            BSD_B4_algebraQuotientPow_algebraMap_mk _ a, hμbarF, ← map_mul]
          congr 1
          ring }
    have hmult : ∀ y : 𝓞 L, multπV (Ideal.Quotient.mk 𝔓 y)
        = Ideal.Quotient.mk (𝔓 ^ (n + 1)) (π ^ n * y) :=
      fun y => hμbarF y
    have key : ∀ w : 𝓞 L ⧸ 𝔓, multπV (Ideal.Quotient.mk 𝔓 x * w)
        = Ideal.Quotient.mk (𝔓 ^ (n + 1)) x * multπV w := by
      intro w
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
      rw [← map_mul, hmult, hmult, ← map_mul]
      congr 1
      ring
    have hN' : ∀ v ∈ (LinearMap.range multπV), Ideal.Quotient.mk (𝔓 ^ (n + 1)) x * v ∈ (LinearMap.range multπV) := by
      intro v hv
      obtain ⟨w, hw⟩ := hv
      rw [← hw]
      exact ⟨Ideal.Quotient.mk 𝔓 x * w, key w⟩
    have hf : ∀ v ∈ (LinearMap.range multπV), (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
        (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) v ∈ (LinearMap.range multπV) := by
      intro v hv
      rw [LinearMap.mul_apply']
      exact hN' v hv
    have hinj : Function.Injective multπV := by
      intro w₁ w₂ hw
      obtain ⟨y₁, rfl⟩ := Ideal.Quotient.mk_surjective w₁
      obtain ⟨y₂, rfl⟩ := Ideal.Quotient.mk_surjective w₂
      rw [hmult, hmult] at hw
      have hmem : π ^ n * (y₁ - y₂) ∈ 𝔓 ^ (n + 1) := by
        have h := (Ideal.Quotient.eq).mp hw
        rwa [← mul_sub] at h
      by_contra hne
      have hnot : y₁ - y₂ ∉ 𝔓 :=
        fun hsub => hne ((Ideal.Quotient.eq).mpr hsub)
      exact BSD_B4_not_mem_pow_succ h𝔓 h𝔓0 hπfac hnot n hmem
    have hbij : Function.Bijective
        (multπV.codRestrict (LinearMap.range multπV) (fun w => LinearMap.mem_range_self multπV w)) := by
      refine ⟨?_, ?_⟩
      · intro a b hab
        exact hinj (congrArg Subtype.val hab)
      · intro ⟨v, hv⟩
        obtain ⟨w, hw⟩ := hv
        exact ⟨w, Subtype.ext hw⟩
    let θ : (𝓞 L ⧸ 𝔓) ≃ₗ[𝓞 K ⧸ 𝔭] ↥(LinearMap.range multπV) :=
      LinearEquiv.ofBijective
        (multπV.codRestrict (LinearMap.range multπV) (fun w => LinearMap.mem_range_self multπV w)) hbij
    have hθ : ∀ w : 𝓞 L ⧸ 𝔓, θ w = ⟨multπV w, ⟨w, rfl⟩⟩ := fun w => rfl
    have hker : LinearMap.ker φ' = (LinearMap.range multπV) := by
      apply le_antisymm
      · intro v hv
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective v
        have hv' : Ideal.Quotient.mk (𝔓 ^ n) y = 0 := by
          have h := LinearMap.mem_ker.mp hv
          rwa [hφ'] at h
        have hy : y ∈ 𝔓 ^ n := (Ideal.Quotient.eq_zero_iff_mem).mp hv'
        have hy' : y ∈ Ideal.span {π ^ n} + 𝔓 ^ (n + 1) := by
          rwa [BSD_B4_span_pow_add_pow_succ h𝔓 h𝔓0 hπfac n]
        rw [Ideal.add_eq_sup] at hy'
        obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hy'
        obtain ⟨u, hu⟩ := Ideal.mem_span_singleton.mp ha
        refine ⟨Ideal.Quotient.mk 𝔓 u, ?_⟩
        rw [hmult]
        apply (Ideal.Quotient.eq).mpr
        have hsub : π ^ n * u - y = -b := by rw [← hab, ← hu]; ring
        rw [hsub]
        exact (Ideal.neg_mem_iff (I := 𝔓 ^ (n + 1)) (a := b)).mpr hb
      · intro v hv
        obtain ⟨w, hw⟩ := hv
        rw [← hw]
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
        rw [LinearMap.mem_ker, hmult, hφ']
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr
          (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hπmem n))
    let Φ₀ : (𝓞 L ⧸ 𝔓 ^ (n + 1)) ⧸ (LinearMap.range multπV) →ₗ[𝓞 K ⧸ 𝔭] (𝓞 L ⧸ 𝔓 ^ n) :=
      Submodule.liftQ (LinearMap.range multπV) φ' (by
        intro v hv
        exact hker.symm ▸ hv)
    have hΦ₀ : ∀ v, Φ₀ (Submodule.mkQ (LinearMap.range multπV) v) = φ' v := by
      intro v
      show (Submodule.liftQ (LinearMap.range multπV) φ' _) (Submodule.mkQ (LinearMap.range multπV) v) = φ' v
      rw [← LinearMap.comp_apply, Submodule.liftQ_mkQ]
    have hΦ₀surj : Function.Surjective Φ₀ := by
      intro z
      obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Submodule.mkQ (LinearMap.range multπV) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) y),
        by rw [hΦ₀, hφ']⟩
    have hΦ₀inj : Function.Injective Φ₀ := by
      rw [← LinearMap.ker_eq_bot]
      apply (Submodule.eq_bot_iff _).2
      intro w hw
      obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective (LinearMap.range multπV) w
      have hw' : φ' v = 0 := by
        have h := LinearMap.mem_ker.mp hw
        rwa [hΦ₀] at h
      have hvN' : v ∈ (LinearMap.range multπV) := hker ▸ (LinearMap.mem_ker.mpr hw')
      rw [Submodule.mkQ_apply]
      exact (Submodule.Quotient.mk_eq_zero (LinearMap.range multπV)).mpr hvN'
    have hΦbij : Function.Bijective Φ₀ := ⟨hΦ₀inj, hΦ₀surj⟩
    let Φ := LinearEquiv.ofBijective Φ₀ hΦbij
    have hΦ : ∀ v, Φ (Submodule.mkQ (LinearMap.range multπV) v) = φ' v := fun v => hΦ₀ v
    have hsymm2 : ∀ y : 𝓞 L, Φ.symm (Ideal.Quotient.mk (𝔓 ^ n) y)
        = Submodule.mkQ (LinearMap.range multπV) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) y) :=
      fun y => (LinearEquiv.symm_apply_eq (e := Φ)).mpr ((hΦ _).trans (hφ' y)).symm
    haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1)) :=
      Module.Finite.of_restrictScalars_finite ℤ (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
    have hTF : LinearMap.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
          (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
            (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x))
        = LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
            ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
              (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)).restrict hf)
          + LinearMap.trace (𝓞 K ⧸ 𝔭)
              ((𝓞 L ⧸ 𝔓 ^ (n + 1)) ⧸ (LinearMap.range multπV))
            (BSD_B4_quotientMap (LinearMap.mul (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ 𝔓 ^ (n + 1)) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x))
              (LinearMap.range multπV) hf) :=
      BSD_B4_trace_restrict_add_trace_quotient _ _ hf
    have htrN' : LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
        ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
          (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)).restrict hf)
        = Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x) := by
      have hA : LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
            ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
              (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)).restrict hf)
          = LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
              (θ.conj (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
                (Ideal.Quotient.mk 𝔓 x))) :=
        congrArg (LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)) (by
          apply LinearMap.ext
          intro ⟨v, hv⟩
          have ⟨w, hw⟩ := hv
          have hsymm : θ.symm ⟨v, hv⟩ = w :=
            (LinearEquiv.symm_apply_eq (e := θ)).mpr (by
              rw [hθ w]
              exact (Subtype.ext hw).symm)
          show ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
                (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)).restrict hf) ⟨v, hv⟩
              = θ ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
                  (Ideal.Quotient.mk 𝔓 x)) (θ.symm ⟨v, hv⟩))
          rw [hsymm]
          apply Subtype.ext
          show (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
              (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) v
            = multπV (Ideal.Quotient.mk 𝔓 x * w)
          rw [LinearMap.mul_apply', key w, hw])
      have hB : LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
            (θ.conj (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
              (Ideal.Quotient.mk 𝔓 x)))
          = LinearMap.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
              (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
                (Ideal.Quotient.mk 𝔓 x)) :=
        LinearMap.trace_conj' _ θ
      have hC : LinearMap.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓)
            (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x))
          = Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x) := by
        rw [Algebra.trace_apply, Algebra.coe_lmul_eq_mul]
      exact hA.trans (hB.trans hC)
    have htrQ : LinearMap.trace (𝓞 K ⧸ 𝔭) ((𝓞 L ⧸ 𝔓 ^ (n + 1)) ⧸ (LinearMap.range multπV))
        (BSD_B4_quotientMap (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
          (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) (LinearMap.range multπV) hf)
        = (n : 𝓞 K ⧸ 𝔭)
          * Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x) := by
      have hmap : Φ.conj (BSD_B4_quotientMap (LinearMap.mul (𝓞 K ⧸ 𝔭)
            (𝓞 L ⧸ 𝔓 ^ (n + 1)) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) (LinearMap.range multπV) hf)
          = LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ n)
            (Ideal.Quotient.mk (𝔓 ^ n) x) := by
        apply LinearMap.ext
        intro z
        obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
        show Φ (BSD_B4_quotientMap (LinearMap.mul (𝓞 K ⧸ 𝔭)
                (𝓞 L ⧸ 𝔓 ^ (n + 1)) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x))
              (LinearMap.range multπV) hf (Φ.symm (Ideal.Quotient.mk (𝔓 ^ n) y)))
            = (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ n)
                (Ideal.Quotient.mk (𝔓 ^ n) x)) (Ideal.Quotient.mk (𝔓 ^ n) y)
        rw [hsymm2 y, BSD_B4_quotientMap_mk, hΦ,
          LinearMap.mul_apply', ← map_mul, hφ', LinearMap.mul_apply',
          ← map_mul]
      have htr := LinearMap.trace_conj' (BSD_B4_quotientMap
        (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
          (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) (LinearMap.range multπV) hf) Φ
      rw [hmap] at htr
      rw [← htr, ← Algebra.coe_lmul_eq_mul, ← Algebra.trace_apply]
      exact ih'
    show Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
        (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)
      = ((n + 1 : ℕ) : 𝓞 K ⧸ 𝔭)
        * Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x)
    calc Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
          (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)
        = LinearMap.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
            (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
              (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)) := by
          rw [Algebra.trace_apply, Algebra.coe_lmul_eq_mul]
      _ = LinearMap.trace (𝓞 K ⧸ 𝔭) ↥(LinearMap.range multπV)
            ((LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓 ^ (n + 1))
              (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x)).restrict hf)
          + LinearMap.trace (𝓞 K ⧸ 𝔭) ((𝓞 L ⧸ 𝔓 ^ (n + 1)) ⧸ (LinearMap.range multπV))
            (BSD_B4_quotientMap (LinearMap.mul (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ 𝔓 ^ (n + 1)) (Ideal.Quotient.mk (𝔓 ^ (n + 1)) x))
              (LinearMap.range multπV) hf) := hTF
      _ = Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x)
          + (n : 𝓞 K ⧸ 𝔭)
            * Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x) := by
          rw [htrN', htrQ]
      _ = ((n + 1 : ℕ) : 𝓞 K ⧸ 𝔭)
          * Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) (Ideal.Quotient.mk 𝔓 x) := by
          rw [Nat.cast_add, Nat.cast_one]; ring

/-! ### §4b. The base-change identification (FT-a): the residue of
the integral trace is the trace over `𝓞 L ⧸ 𝔭.map` -/

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **B4 §4b.0 — the quotient algebra on `𝓞 L ⧸ 𝔭.map`.** The
canonical algebra from the pin's
`Ideal.Quotient.algebraQuotientOfLEComap` at the tautological
bound `𝔭 ≤ (𝔭.map f).comap f`. Carried as a named construction,
in the form §2.8 carries its localised algebras. -/
noncomputable def BSD_B4_algebraQuotientMap (𝔭 : Ideal (𝓞 K)) :
    Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) :=
  Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map

/-- **B4 §4b.0′ — its `algebraMap` is the quotient map.** -/
theorem BSD_B4_algebraQuotientMap_algebraMap_mk (𝔭 : Ideal (𝓞 K)) (a : 𝓞 K) :
    @algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) _ _
        (BSD_B4_algebraQuotientMap 𝔭) (Ideal.Quotient.mk 𝔭 a)
      = Ideal.Quotient.mk _ (algebraMap (𝓞 K) (𝓞 L) a) :=
  Ideal.quotientMap_mk (H := Ideal.le_comap_map)

/-- **B4 §4b.1 — the `(𝓞 K)`-trace is the integral trace.** Both
coerce to `Algebra.trace K L x` in `K`: the integral trace by
§0.5, the `(𝓞 K)`-trace by the matrix computation in the
integral basis against `BSD_A3_repr_map`. -/
theorem BSD_B4_traceInt_eq_trace (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K)) (x : 𝓞 L) :
    Algebra.trace (𝓞 K) (𝓞 L) x = BSD_B4_traceInt x := by
  apply IsFractionRing.injective (𝓞 K) K
  have hRHS : algebraMap (𝓞 K) K (BSD_B4_traceInt x)
      = Algebra.trace K L (algebraMap (𝓞 L) L x) := BSD_B4_traceInt_coe x
  rw [hRHS, Algebra.trace_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.trace_eq_matrix_trace (𝓞 K) (BSD_A3_intBasis c hc hspan)
      (LinearMap.mul (𝓞 K) (𝓞 L) x),
    Algebra.trace_apply, Algebra.coe_lmul_eq_mul,
    LinearMap.trace_eq_matrix_trace K c
      (LinearMap.mul K L (algebraMap (𝓞 L) L x))]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply,
    LinearMap.mul_apply', LinearMap.mul_apply',
    BSD_A3_repr_map (BSD_A3_intBasis c hc hspan) c
      (BSD_A3_intBasis_apply c hc hspan) (x * BSD_A3_intBasis c hc hspan i) i,
    map_mul, BSD_A3_intBasis_apply c hc hspan]

/-- **B4 §4b.2 — coordinates mod `𝔭.map` are the residues of the
coordinates.** The technical heart of the linear-independence
argument: if `z ∈ 𝔭.map f` then every coordinate of `z` in the
integral basis lies in `𝔭`. Proved by induction on the ideal
span: the property holds for `f '' 𝔭` (a generator `f r` is
`r • 1`), is additive, and is preserved under multiplication
by an arbitrary element of `𝓞 L` (expanding the second factor
in the basis, every term of the product's coordinates carries
a coordinate of that factor). -/
theorem BSD_B4_coord_mem_of_mem_map (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) {z : 𝓞 L}
    (hz : z ∈ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (j : κ) :
    (BSD_A3_intBasis c hc hspan).coord j z ∈ 𝔭 := by
  set B := BSD_A3_intBasis c hc hspan with hB
  have hsum : ∀ w : 𝓞 L, w = ∑ i, (B.coord i w) • B i := by
    intro w
    refine (B.sum_repr w).symm.trans ?_
    exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.coord_apply]
  have hgen : ∀ w : 𝓞 L, w ∈ algebraMap (𝓞 K) (𝓞 L) '' ↑𝔭 →
      ∀ j, B.coord j w ∈ 𝔭 := by
    rintro w ⟨r, hr, rfl⟩ j
    rw [Algebra.algebraMap_eq_smul_one, map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ hr
  have hadd : ∀ w₁ w₂ : 𝓞 L, (∀ j, B.coord j w₁ ∈ 𝔭) →
      (∀ j, B.coord j w₂ ∈ 𝔭) → ∀ j, B.coord j (w₁ + w₂) ∈ 𝔭 := by
    intro w₁ w₂ h₁ h₂ j
    rw [map_add]
    exact Ideal.add_mem _ (h₁ j) (h₂ j)
  have hmul : ∀ (a w : 𝓞 L), (∀ j, B.coord j w ∈ 𝔭) →
      ∀ j, B.coord j (a * w) ∈ 𝔭 := by
    intro a w hw j
    have h2 : a * w = ∑ i, (B.coord i w) • (a * B i) := by
      conv_lhs => rw [hsum w]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
    rw [h2, map_sum]
    refine Ideal.sum_mem _ fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (hw i)
  have hz2 : z ∈ Ideal.span (algebraMap (𝓞 K) (𝓞 L) '' ↑𝔭) := by
    rw [← Ideal.map_span, Ideal.span_eq]
    exact hz
  have hall : ∀ j, B.coord j z ∈ 𝔭 :=
    Submodule.span_induction (p := fun w _ => ∀ j, B.coord j w ∈ 𝔭)
      (fun w hw => hgen w hw) (fun j => by simp)
      (fun w₁ w₂ _ _ hw₁ hw₂ => hadd w₁ w₂ hw₁ hw₂)
      (fun a w _ hw j => by
        have hj := hmul a w hw j
        simpa only [smul_eq_mul] using hj) hz2
  exact hall j

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §4b.3 — the quotient basis and its coordinates.** The
integral basis descends to a basis of `𝓞 L ⧸ 𝔭.map` over
`𝓞 K ⧸ 𝔭` (linear independence by §4b.2, spanning because the
integral basis spans), coordinates in it are the residues of
the integral coordinates, and the trace over `𝓞 L ⧸ 𝔭.map` is
therefore the residue of the integral trace (§4b.1). -/
theorem BSD_B4_trace_quotient_map (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (x : 𝓞 L) :
    Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x)
      = @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) _ _
          (BSD_B4_algebraQuotientMap 𝔭)
          (Ideal.Quotient.mk _ x) := by
  set B := BSD_A3_intBasis c hc hspan with hB
  letI : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) :=
    BSD_B4_algebraQuotientMap 𝔭
  have hkey : ∀ (a : 𝓞 K ⧸ 𝔭) (atl : 𝓞 K) (i : κ),
      Ideal.Quotient.mk 𝔭 atl = a →
      a • Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (B i)
        = Ideal.Quotient.mk _ (atl • B i) := by
    intro a atl i hat
    rw [Algebra.smul_def, ← hat, BSD_B4_algebraQuotientMap_algebraMap_mk,
      ← map_mul, Algebra.smul_def]
  have hli : LinearIndependent (𝓞 K ⧸ 𝔭)
      (fun i => Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (B i)) := by
    rw [linearIndependent_iff']
    intro s a ha i hi
    choose atl hat using fun i => Ideal.Quotient.mk_surjective (a i)
    have hsum0 : (∑ i ∈ s, atl i • B i) ∈ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum, ← ha]
      refine Finset.sum_congr rfl fun k _ => ?_
      exact (hkey (a k) (atl k) k (hat k)).symm
    have hcoord : B.coord i (∑ k ∈ s, atl k • B k) = atl i := by
      rw [map_sum]
      refine (Finset.sum_eq_single_of_mem i hi fun k _ hk => ?_).trans ?_
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, if_neg hk, mul_zero]
      · rw [map_smul, smul_eq_mul, Module.Basis.coord_apply, Module.Basis.repr_self,
          Finsupp.single_apply, if_pos rfl, mul_one]
    have hmem : atl i ∈ 𝔭 := hcoord ▸
      BSD_B4_coord_mem_of_mem_map c hc hspan 𝔭 hsum0 i
    rw [← hat i, Ideal.Quotient.eq_zero_iff_mem]
    exact hmem
  have hsp : ⊤ ≤ Submodule.span (𝓞 K ⧸ 𝔭)
      (Set.range (fun i => Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (B i))) := by
    intro w _
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective w
    have hsum : ∀ w : 𝓞 L, w = ∑ i, (B.coord i w) • B i := by
      intro w
      refine (B.sum_repr w).symm.trans ?_
      exact Finset.sum_congr rfl fun i _ => by rw [Module.Basis.coord_apply]
    have hy : Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) y
        = ∑ i, (Ideal.Quotient.mk 𝔭 (B.coord i y)) •
            Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (B i) := by
      trans (∑ i, Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
        ((B.coord i y) • B i))
      · rw [← map_sum]
        congr 1
        exact hsum y
      · exact Finset.sum_congr rfl fun i _ => (hkey _ _ i rfl).symm
    rw [hy]
    refine Submodule.sum_mem _ fun i _ => ?_
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  set Bq : Module.Basis κ (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) :=
    Module.Basis.mk hli hsp with hBq
  have hBq_apply : ∀ i, Bq i = Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) (B i) :=
    fun i => Module.Basis.mk_apply hli hsp i
  have hcoord : ∀ (z : 𝓞 L) (i : κ),
      Bq.coord i (Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) z)
        = Ideal.Quotient.mk 𝔭 (B.coord i z) := by
    intro z i
    have hlc : Finsupp.linearCombination (𝓞 K ⧸ 𝔭) ⇑Bq
        ((B.repr z).mapRange (Ideal.Quotient.mk 𝔭) (map_zero _))
        = Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) z := by
      rw [Finsupp.linearCombination_apply,
        Finsupp.sum_fintype _ _ (fun i => zero_smul (𝓞 K ⧸ 𝔭) (Bq i))]
      trans (∑ k, Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
        ((B.repr z) k • B k))
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finsupp.mapRange_apply, hBq_apply, ← hkey _ _ k rfl]
      · rw [← map_sum, B.sum_repr z]
    have hrepr : Bq.repr (Ideal.Quotient.mk (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) z)
        = (B.repr z).mapRange (Ideal.Quotient.mk 𝔭) (map_zero _) := by
      rw [← hlc, Module.Basis.repr_linearCombination]
    rw [Module.Basis.coord_apply, hrepr, Finsupp.mapRange_apply, Module.Basis.coord_apply]
  have htr1 : @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) _ _
        (BSD_B4_algebraQuotientMap 𝔭) (Ideal.Quotient.mk _ x)
      = ∑ i, Ideal.Quotient.mk 𝔭 (B.coord i (x * B i)) := by
    rw [Algebra.trace_apply, Algebra.coe_lmul_eq_mul,
      LinearMap.trace_eq_matrix_trace (𝓞 K ⧸ 𝔭) Bq
        (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
          (Ideal.Quotient.mk _ x))]
    simp only [Matrix.trace, Matrix.diag_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.mul_apply', hBq_apply, ← map_mul,
      ← Module.Basis.coord_apply]
    exact hcoord (x * B i) i
  have htr2 : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x)
      = ∑ i, Ideal.Quotient.mk 𝔭 (B.coord i (x * B i)) := by
    rw [← BSD_B4_traceInt_eq_trace c hc hspan x, Algebra.trace_apply,
      Algebra.coe_lmul_eq_mul,
      LinearMap.trace_eq_matrix_trace (𝓞 K) B (LinearMap.mul (𝓞 K) (𝓞 L) x)]
    simp only [Matrix.trace, Matrix.diag_apply]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.toMatrix_apply, LinearMap.mul_apply', ← Module.Basis.coord_apply]
  exact htr2.trans htr1.symm


/-! ### §4. The Chinese remainder decomposition of the trace
over `𝓞 L ⧸ 𝔭.map` -/

/-- **B4 §4.0 — the modulus of a finset of primes.** The product
of the prime powers `𝔓 ^ (ramificationIdx 𝔭 𝔓)`. -/
noncomputable def BSD_B4_modulus (𝔭 : Ideal (𝓞 K)) (s : Finset (Ideal (𝓞 L))) :
    Ideal (𝓞 L) :=
  ∏ 𝔓 ∈ s, 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)

/-- **B4 §4.1 — a new prime power is coprime to the modulus.**
Distinct maximal ideals are comaximal; powers and products
preserve coprimality. -/
theorem BSD_B4_isCoprime_modulus (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓₀ : Ideal (𝓞 L)} (h𝔓₀ : 𝔓₀.IsPrime) (h𝔓₀0 : 𝔓₀ ≠ ⊥)
    (s : Finset (Ideal (𝓞 L))) :
    𝔓₀ ∉ s →
    (∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) →
    IsCoprime (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
      (BSD_B4_modulus 𝔭 s) := by
  have hcop : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔.IsPrime → 𝔔 ≠ ⊥ → 𝔔 ≠ 𝔓₀ →
      IsCoprime 𝔓₀ 𝔔 := by
    intro 𝔔 h𝔔 h𝔔0 hne
    rw [Ideal.isCoprime_iff_add]
    have h𝔓₀max : 𝔓₀.IsMaximal := h𝔓₀.isMaximal h𝔓₀0
    have h𝔔max : 𝔔.IsMaximal := h𝔔.isMaximal h𝔔0
    by_contra hne1
    have hne1' : 𝔓₀ + 𝔔 ≠ ⊤ := by
      rw [← Ideal.one_eq_top]; exact hne1
    have h1 : 𝔓₀ = 𝔓₀ + 𝔔 := h𝔓₀max.eq_of_le hne1' le_sup_left
    have h2 : 𝔔 ≤ 𝔓₀ := h1 ▸ le_sup_right
    exact hne (h𝔔max.eq_of_le h𝔓₀.ne_top h2)
  induction s using Finset.induction with
  | empty =>
      intro _ _
      have h1 : BSD_B4_modulus 𝔭 ∅ = 1 :=
        Finset.prod_empty (f := fun 𝔓 : Ideal (𝓞 L) =>
          𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓))
      rw [h1]
      exact isCoprime_one_right
  | @insert 𝔔 s h𝔔 ih =>
      intro h₀ hs
      have h𝔔data := hs 𝔔 (Finset.mem_insert_self 𝔔 s)
      have hs_s : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 :=
        fun 𝔓 h𝔓 => hs 𝔓 (Finset.mem_insert_of_mem h𝔓)
      have h₀s : 𝔓₀ ∉ s := fun h => h₀ (Finset.mem_insert_of_mem h)
      have hne : 𝔔 ≠ 𝔓₀ := fun h => h₀ (h ▸ Finset.mem_insert_self 𝔔 s)
      have hmod : BSD_B4_modulus 𝔭 (insert 𝔔 s)
          = 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
            * BSD_B4_modulus 𝔭 s :=
        Finset.prod_insert h𝔔
      rw [hmod]
      exact IsCoprime.mul_right
        (IsCoprime.pow (hcop h𝔔data.1 h𝔔data.2.1 hne)) (ih h₀s hs_s)

/-- **B4 §4.2 — factorisation of a finite product of nonzero
ideals of `𝓞 L`, applied at a prime.** The `𝓞 L` form of
`BSD_T4_factorization_prod_apply` (which is stated for
`𝓞 K`); same induction. -/
theorem BSD_B4_factorization_prod_apply {ι : Type*} (s : Finset ι)
    (g : ι → Ideal (𝓞 L)) (𝔔 : Ideal (𝓞 L)) :
    (∀ i ∈ s, g i ≠ ⊥) →
    factorization (∏ i ∈ s, g i) 𝔔 = ∑ i ∈ s, factorization (g i) 𝔔 := by
  classical
  induction s using Finset.induction with
  | empty => intro _; simp [← Ideal.one_eq_top, factorization_one]
  | @insert a s ha ih =>
      intro hg
      have hg_a : g a ≠ ⊥ := hg a (Finset.mem_insert_self a s)
      have hg_s : ∀ i ∈ s, g i ≠ ⊥ := fun i hi => hg i (Finset.mem_insert_of_mem hi)
      have hprod_s : (∏ i ∈ s, g i) ≠ ⊥ := by
        have h0 : (∏ i ∈ s, g i) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr (fun i hi => by
            simpa only [Ideal.zero_eq_bot] using hg_s i hi)
        simpa only [Ideal.zero_eq_bot] using h0
      rw [Finset.prod_insert ha,
        factorization_mul (a := g a) (b := ∏ i ∈ s, g i)
          (by simpa only [Ideal.zero_eq_bot] using hg_a)
          (by simpa only [Ideal.zero_eq_bot] using hprod_s),
        Finsupp.add_apply, ih hg_s, Finset.sum_insert ha]

/-- **B4 §4.3 — the local trace factor at a prime power.** For
a prime `𝔓 ≠ ⊥`, the trace over
`𝓞 L ⧸ 𝔓 ^ (ramificationIdx 𝔭 𝔓)` for the §2.8 quotient
algebra; `0` at non-prime ideals, where it is never consumed.
The value at a prime is independent of the proofs used
(proof irrelevance). -/
noncomputable def BSD_B4_localTraceFactor (𝔭 : Ideal (𝓞 K)) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (x : 𝓞 L) : 𝓞 K ⧸ 𝔭 :=
  if h : 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ then
    @Algebra.trace (𝓞 K ⧸ 𝔭)
      (𝓞 L ⧸ 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)) _ _
      (BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h.1 h.2 le_rfl))
      (Ideal.Quotient.mk _ x)
  else 0

/-- **B4 §4.3′ — the local factor at a prime, unfolded.** -/
theorem BSD_B4_localTraceFactor_of_prime (𝔭 : Ideal (𝓞 K)) (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥) (x : 𝓞 L) :
    BSD_B4_localTraceFactor 𝔭 h𝔭0 𝔓 x
      = @Algebra.trace (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)) _ _
          (BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 h𝔓 h𝔓0 le_rfl))
          (Ideal.Quotient.mk _ x) := by
  rw [BSD_B4_localTraceFactor, dif_pos ⟨h𝔓, h𝔓0⟩]

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6400000 in
/-- **B4 §4.4 — the CRT package.** For a finset `s` of primes
above `𝔭`, the quotient by the modulus carries an
`(𝓞 K ⧸ 𝔭)`-algebra whose `algebraMap` is the quotient map
(the characterisation §4.6 consumes), and the trace over it
splits as the sum of the local trace factors. Built by
induction on `s`: the step splits one prime power off with
`Ideal.quotientMulEquivQuotientProd` and reads the trace off
the product. -/
theorem BSD_B4_crt_package (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    (s : Finset (Ideal (𝓞 L)))
    (hs : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧ 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    ∃ alg : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s),
      (∀ a, @algebraMap (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s) _ _ alg
          (Ideal.Quotient.mk 𝔭 a)
        = Ideal.Quotient.mk _ (algebraMap (𝓞 K) (𝓞 L) a)) ∧
      ∀ x : 𝓞 L, @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s) _ _ alg
          (Ideal.Quotient.mk _ x)
        = ∑ 𝔓 ∈ s, BSD_B4_localTraceFactor 𝔭 h𝔭0 𝔓 x := by
  induction s using Finset.induction with
  | empty =>
      have hmod : BSD_B4_modulus 𝔭 ∅ = 1 :=
        Finset.prod_empty (f := fun 𝔓 : Ideal (𝓞 L) =>
          𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓))
      have hle : 𝔭 ≤ ((1 : Ideal (𝓞 L))).comap (algebraMap (𝓞 K) (𝓞 L)) := by
        rw [Ideal.one_eq_top, Ideal.comap_top]; exact le_top
      rw [hmod]
      refine ⟨Ideal.Quotient.algebraQuotientOfLEComap hle, ?_, ?_⟩
      · intro a
        exact Ideal.quotientMap_mk (H := hle)
      · intro x
        have hmk : Ideal.Quotient.mk (1 : Ideal (𝓞 L)) x = 0 := by
          rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.one_eq_top]
          exact trivial
        rw [hmk, map_zero]
        simp
  | @insert 𝔓₀ s h₀ ih =>
      classical
      have hs₀ := hs 𝔓₀ (Finset.mem_insert_self 𝔓₀ s)
      have hs_s : ∀ 𝔓 ∈ s, 𝔓.IsPrime ∧ 𝔓 ≠ ⊥ ∧
          𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 :=
        fun 𝔓 h𝔓 => hs 𝔓 (Finset.mem_insert_of_mem h𝔓)
      obtain ⟨alg_s, hchar_s, htrace_s⟩ := ih hs_s
      have hmod : BSD_B4_modulus 𝔭 (insert 𝔓₀ s)
          = 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
            * BSD_B4_modulus 𝔭 s :=
        Finset.prod_insert h₀
      have hcop : IsCoprime
          (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
          (BSD_B4_modulus 𝔭 s) :=
        BSD_B4_isCoprime_modulus 𝔭 h𝔭0 hs₀.1 hs₀.2.1 s h₀ hs_s
      have hΦmk : ∀ y : 𝓞 L,
          Ideal.quotientMulEquivQuotientProd
              (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
              (BSD_B4_modulus 𝔭 s) hcop (Ideal.Quotient.mk _ y)
            = (Ideal.Quotient.mk _ y, Ideal.Quotient.mk _ y) := by
        intro y
        apply Prod.ext
        · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
        · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]
      letI alg₀ : Algebra (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)) :=
        BSD_B4_algebraQuotientPow (BSD_B4_le_comap_pow h𝔭0 hs₀.1 hs₀.2.1 le_rfl)
      letI : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s) := alg_s
      letI alg_new : Algebra (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
            * BSD_B4_modulus 𝔭 s)) :=
        (((Ideal.quotientMulEquivQuotientProd
            (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
            (BSD_B4_modulus 𝔭 s) hcop).symm.toRingHom).comp
          (algebraMap (𝓞 K ⧸ 𝔭)
            ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
              × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)))).toAlgebra
      have halg_new : ∀ a : 𝓞 K ⧸ 𝔭,
          @algebraMap (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                * BSD_B4_modulus 𝔭 s)) _ _ alg_new a
            = (Ideal.quotientMulEquivQuotientProd
                (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                (BSD_B4_modulus 𝔭 s) hcop).symm
                (algebraMap (𝓞 K ⧸ 𝔭)
                  ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                    × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)) a) := by
        intro a
        rfl
      have hchar_new : ∀ a : 𝓞 K,
          @algebraMap (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                * BSD_B4_modulus 𝔭 s)) _ _ alg_new (Ideal.Quotient.mk 𝔭 a)
            = Ideal.Quotient.mk _ (algebraMap (𝓞 K) (𝓞 L) a) := by
        intro a
        rw [halg_new, Prod.algebraMap_apply,
          BSD_B4_algebraQuotientPow_algebraMap_mk, hchar_s a,
          ← hΦmk (algebraMap (𝓞 K) (𝓞 L) a)]
        exact (Ideal.quotientMulEquivQuotientProd
          (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
          (BSD_B4_modulus 𝔭 s) hcop).symm_apply_apply _
      set Φe : (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
            * BSD_B4_modulus 𝔭 s)) ≃ₐ[𝓞 K ⧸ 𝔭]
          ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
            × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)) :=
        AlgEquiv.ofRingEquiv
          (f := Ideal.quotientMulEquivQuotientProd
            (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
            (BSD_B4_modulus 𝔭 s) hcop)
          (fun a => by
            rw [halg_new, RingEquiv.apply_symm_apply]) with hΦe
      have htransport : ∀ x : 𝓞 L,
          @Algebra.trace (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                * BSD_B4_modulus 𝔭 s)) _ _ alg_new (Ideal.Quotient.mk _ x)
            = @Algebra.trace (𝓞 K ⧸ 𝔭)
                ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)) _ _
                (Prod.algebra (𝓞 K ⧸ 𝔭)
                  (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (𝓞 L ⧸ BSD_B4_modulus 𝔭 s))
                ((Ideal.quotientMulEquivQuotientProd
                  (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ x)) := by
        intro x
        have hconj : Φe.toLinearEquiv.conj
              (LinearMap.mul (𝓞 K ⧸ 𝔭)
                (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                  * BSD_B4_modulus 𝔭 s)) (Ideal.Quotient.mk _ x))
            = LinearMap.mul (𝓞 K ⧸ 𝔭)
                ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s))
                ((Ideal.quotientMulEquivQuotientProd
                  (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ x)) := by
          apply LinearMap.ext
          intro w
          obtain ⟨z, rfl⟩ := (Ideal.quotientMulEquivQuotientProd
            (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
            (BSD_B4_modulus 𝔭 s) hcop).surjective w
          obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
          have hsymm : Φe.toLinearEquiv.symm
                ((Ideal.quotientMulEquivQuotientProd
                  (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ y))
              = Ideal.Quotient.mk _ y :=
            (Ideal.quotientMulEquivQuotientProd
              (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
              (BSD_B4_modulus 𝔭 s) hcop).symm_apply_apply _
          show Φe.toLinearEquiv
              (LinearMap.mul (𝓞 K ⧸ 𝔭)
                (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                  * BSD_B4_modulus 𝔭 s)) (Ideal.Quotient.mk _ x)
                (Φe.toLinearEquiv.symm
                  ((Ideal.quotientMulEquivQuotientProd
                    (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                    (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ y))))
            = (LinearMap.mul (𝓞 K ⧸ 𝔭)
                ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s))
                ((Ideal.quotientMulEquivQuotientProd
                  (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ x)))
                ((Ideal.quotientMulEquivQuotientProd
                  (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ y))
          rw [hsymm, LinearMap.mul_apply', LinearMap.mul_apply']
          exact map_mul Φe _ _
        rw [Algebra.trace_apply, Algebra.coe_lmul_eq_mul,
          ← LinearMap.trace_conj' (LinearMap.mul (𝓞 K ⧸ 𝔭)
              (𝓞 L ⧸ (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)
                * BSD_B4_modulus 𝔭 s)) (Ideal.Quotient.mk _ x))
            Φe.toLinearEquiv, hconj,
          ← Algebra.coe_lmul_eq_mul, ← Algebra.trace_apply]
      have hprod : ∀ x : 𝓞 L,
          @Algebra.trace (𝓞 K ⧸ 𝔭)
              ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)) _ _
              (Prod.algebra (𝓞 K ⧸ 𝔭)
                (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                (𝓞 L ⧸ BSD_B4_modulus 𝔭 s))
              ((Ideal.quotientMulEquivQuotientProd
                (𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                (BSD_B4_modulus 𝔭 s) hcop) (Ideal.Quotient.mk _ x))
            = @Algebra.trace (𝓞 K ⧸ 𝔭)
                (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                _ _ alg₀ (Ideal.Quotient.mk _ x)
              + @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s) _ _ alg_s
                (Ideal.Quotient.mk _ x) := by
        intro x
        haveI : Module.Finite (𝓞 K ⧸ 𝔭)
            (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀)) :=
          Module.Finite.of_restrictScalars_finite ℤ _ _
        haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s) :=
          Module.Finite.of_restrictScalars_finite ℤ _ _
        rw [hΦmk x, Algebra.trace_apply, Algebra.coe_lmul_eq_mul]
        have hmulP : LinearMap.mul (𝓞 K ⧸ 𝔭)
              ((𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                × (𝓞 L ⧸ BSD_B4_modulus 𝔭 s))
              (Ideal.Quotient.mk _ x, Ideal.Quotient.mk _ x)
            = LinearMap.prodMap
                (LinearMap.mul (𝓞 K ⧸ 𝔭)
                  (𝓞 L ⧸ 𝔓₀ ^ (Ideal.ramificationIdx' 𝔭 𝔓₀))
                  (Ideal.Quotient.mk _ x))
                (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 s)
                  (Ideal.Quotient.mk _ x)) := by
          apply LinearMap.ext
          intro w
          exact Prod.ext rfl rfl
        rw [hmulP, LinearMap.trace_prodMap', ← Algebra.coe_lmul_eq_mul,
          ← Algebra.trace_apply, ← Algebra.coe_lmul_eq_mul,
          ← Algebra.trace_apply]
      rw [hmod]
      refine ⟨alg_new, ?_, ?_⟩
      · intro a
        exact hchar_new a
      · intro x
        refine (htransport x).trans ((hprod x).trans ?_)
        rw [htrace_s x, ← BSD_B4_localTraceFactor_of_prime 𝔭 h𝔭0 hs₀.1 hs₀.2.1 x]
        exact (Finset.sum_insert h₀).symm


/-- **B4 §4.5 — the modulus at the primes above `𝔭` is
`𝔭.map`.** Both ideals have the same factorisation at every
prime of `𝓞 L`: at a prime above `𝔭` it is the ramification
index (§0.2), elsewhere zero (a prime with nonzero
factorisation of `𝔭.map` lies over `𝔭`). -/
theorem BSD_B4_modulus_primesAbove (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥) :
    BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)
      = 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := by
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have hmap0 : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ := BSD_T1_map_ne_bot h𝔭0
  have hmod0 : BSD_B4_modulus 𝔭 (BSD_T1_primesAbove (K := K) (L := L) 𝔭) ≠ ⊥ := by
    have h0 : BSD_B4_modulus 𝔭 (BSD_T1_primesAbove (K := K) (L := L) 𝔭) ≠ 0 := by
      show (∏ 𝔓 ∈ BSD_T1_primesAbove (K := K) (L := L) 𝔭,
        𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)) ≠ 0
      refine Finset.prod_ne_zero_iff.mpr fun 𝔓 h𝔓 => ?_
      have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓
      have h := BSD_B4_pow_ne_bot hdata.2.1
        (Ideal.ramificationIdx' 𝔭 𝔓)
      simpa only [Ideal.zero_eq_bot] using h
    simpa only [Ideal.zero_eq_bot] using h0
  have hfac : ∀ 𝔔 : Ideal (𝓞 L),
      factorization (BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)) 𝔔
        = factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔔 := by
    intro 𝔔
    show factorization (∏ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
        𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)) 𝔔
      = factorization (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) 𝔔
    rw [BSD_B4_factorization_prod_apply _ _ _ (fun 𝔓 h𝔓 =>
      BSD_B4_pow_ne_bot ((BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓).2.1 _)]
    by_cases h𝔔 : 𝔔 ∈ BSD_T1_primesAbove 𝔭
    · have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
      rw [Finset.sum_eq_single_of_mem 𝔔 h𝔔 (fun 𝔓 h𝔓mem hne => by
        have hdata𝔓 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓mem
        rw [BSD_B4_factorization_pow_apply
            (Ideal.ramificationIdx' 𝔭 𝔓),
          BSD_B4_factorization_eq_zero_of_ne hdata𝔓.1 hdata𝔓.2.1 hne.symm,
          mul_zero]),
        BSD_B4_factorization_pow_apply
          (Ideal.ramificationIdx' 𝔭 𝔔),
        BSD_B4_factorization_self hdata.1 hdata.2.1,
        mul_one, BSD_B4_ramificationIdx_eq_factorization h𝔭0 hdata.1 hdata.2.1]
    · have hzero : ∀ 𝔓 ∈ BSD_T1_primesAbove 𝔭,
          factorization (𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓)) 𝔔
            = 0 := by
        intro 𝔓 h𝔓
        have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓
        have hne : 𝔔 ≠ 𝔓 := fun h => h𝔔 (h ▸ h𝔓)
        rw [BSD_B4_factorization_pow_apply
            (Ideal.ramificationIdx' 𝔭 𝔓),
          BSD_B4_factorization_eq_zero_of_ne hdata.1 hdata.2.1 hne, mul_zero]
      rw [Finset.sum_eq_zero hzero, eq_comm]
      by_contra hne
      have hle : 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔔 :=
        BSD_B4_le_of_factorization_ne_zero hmap0 hne
      have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors
          (𝔭.map (algebraMap (𝓞 K) (𝓞 L))) := by
        rw [← Multiset.count_pos, ← factorization_eq_count]
        exact Nat.pos_of_ne_zero hne
      have hprime : Prime 𝔔 :=
        (UniqueFactorizationMonoid.mem_normalizedFactors_iff
          (show 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) ≠ 0 by
            simpa only [Ideal.zero_eq_bot] using hmap0)).mp hmem |>.1
      have h𝔔prime : 𝔔.IsPrime := Ideal.isPrime_of_prime hprime
      have h𝔔0 : 𝔔 ≠ ⊥ := by
        intro hbot
        rw [hbot] at hprime
        exact hprime.ne_zero rfl
      have hcomap : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 := by
        have hle2 : 𝔭 ≤ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) :=
          Ideal.le_comap_of_map_le hle
        have hnetop : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊤ := by
          intro htop
          have h1 : (1 : 𝓞 K) ∈ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) := by
            rw [htop]; exact trivial
          rw [Ideal.mem_comap, map_one] at h1
          exact h𝔔prime.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
        exact (h𝔭max.eq_of_le hnetop hle2).symm
      exact h𝔔 ((BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr ⟨h𝔔prime, h𝔔0, hcomap⟩)
  exact le_antisymm
    (Ideal.le_of_dvd (BSD_B4_dvd_of_factorization_le hmap0 hmod0
      (fun 𝔔 => (hfac 𝔔).ge)))
    (Ideal.le_of_dvd (BSD_B4_dvd_of_factorization_le hmod0 hmap0
      (fun 𝔔 => (hfac 𝔔).le)))

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 6400000 in
/-- **B4 §4.6 — the trace over `𝓞 L ⧸ 𝔭.map` splits.** The
CRT package at the primes above `𝔭`, transported along
§4.5 to the canonical quotient algebra of §4b.0: two
algebras on the same quotient with the same `algebraMap`
have the same trace, since the trace factors through
`Algebra.lmul`, whose underlying map is multiplication. -/
theorem BSD_B4_trace_map_eq_sum (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    (x : 𝓞 L) :
    @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) _ _
        (BSD_B4_algebraQuotientMap 𝔭) (Ideal.Quotient.mk _ x)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_localTraceFactor 𝔭 h𝔭0 𝔓 x := by
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  obtain ⟨alg, hchar, htrace⟩ := BSD_B4_crt_package (K := K) (L := L) 𝔭 h𝔭0
    (BSD_T1_primesAbove 𝔭)
    (fun 𝔓 h𝔓 => (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓)
  have hmod : BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)
      = 𝔭.map (algebraMap (𝓞 K) (𝓞 L)) := BSD_B4_modulus_primesAbove 𝔭 h𝔭0
  letI : Algebra (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)) := alg
  set E : (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)) ≃ₐ[𝓞 K ⧸ 𝔭]
      (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) :=
    AlgEquiv.ofRingEquiv (f := Ideal.quotEquivOfEq hmod) (fun a => by
      obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective a
      rw [hchar a₀, Ideal.quotEquivOfEq_mk]
      exact (BSD_B4_algebraQuotientMap_algebraMap_mk 𝔭 a₀).symm) with hE
  have hconj : E.toLinearEquiv.conj
        (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭))
          (Ideal.Quotient.mk _ x))
      = LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
          (Ideal.Quotient.mk _ x) := by
    apply LinearMap.ext
    intro w
    obtain ⟨z, rfl⟩ := E.surjective w
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
    have hsymm : E.toLinearEquiv.symm (E (Ideal.Quotient.mk _ y))
        = Ideal.Quotient.mk _ y := E.symm_apply_apply _
    show E.toLinearEquiv (LinearMap.mul (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)) (Ideal.Quotient.mk _ x)
          (E.toLinearEquiv.symm (E (Ideal.Quotient.mk _ y))))
        = (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
            (Ideal.Quotient.mk _ x)) (E (Ideal.Quotient.mk _ y))
    rw [hsymm, LinearMap.mul_apply', LinearMap.mul_apply']
    exact map_mul E _ _
  calc @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L))) _ _
          (BSD_B4_algebraQuotientMap 𝔭) (Ideal.Quotient.mk _ x)
      = LinearMap.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
          (LinearMap.mul (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔭.map (algebraMap (𝓞 K) (𝓞 L)))
            (Ideal.Quotient.mk _ x)) := by
        rw [Algebra.trace_apply, Algebra.coe_lmul_eq_mul]
        rfl
    _ = LinearMap.trace (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭))
          (LinearMap.mul (𝓞 K ⧸ 𝔭)
            (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭))
            (Ideal.Quotient.mk _ x)) := by
        rw [← LinearMap.trace_conj' (LinearMap.mul (𝓞 K ⧸ 𝔭)
            (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭))
            (Ideal.Quotient.mk _ x)) E.toLinearEquiv, hconj]
    _ = @Algebra.trace (𝓞 K ⧸ 𝔭)
          (𝓞 L ⧸ BSD_B4_modulus 𝔭 (BSD_T1_primesAbove 𝔭)) _ _ alg
          (Ideal.Quotient.mk _ x) := by
        rw [← Algebra.coe_lmul_eq_mul, ← Algebra.trace_apply]
    _ = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_localTraceFactor 𝔭 h𝔭0 𝔓 x :=
        htrace x

/-! ### §5. The headline: the trace mod `𝔭` decomposition -/

/-- **B4 §5.0 — the residue trace factor.** For `𝔓` above
`𝔭`, the ramification index times the residue-field trace
of `x mod 𝔓` for the §0.3 quotient algebra; `0` at ideals
not above `𝔭`, where it is never consumed. -/
noncomputable def BSD_B4_residueTraceFactor (𝔭 : Ideal (𝓞 K)) (h𝔭0 : 𝔭 ≠ ⊥)
    (𝔓 : Ideal (𝓞 L)) (x : 𝓞 L) : 𝓞 K ⧸ 𝔭 :=
  if h : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭 then
    ((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) : 𝓞 K ⧸ 𝔭)
      * @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
          (BSD_B4_algebraQuotientOfComapEq h) (Ideal.Quotient.mk 𝔓 x)
  else 0

/-- **B4 §5.0′ — the residue factor above `𝔭`, unfolded.** -/
theorem BSD_B4_residueTraceFactor_of_above (𝔭 : Ideal (𝓞 K)) (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) (x : 𝓞 L) :
    BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓 x
      = ((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) : 𝓞 K ⧸ 𝔭)
        * @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
            (BSD_B4_algebraQuotientOfComapEq h) (Ideal.Quotient.mk 𝔓 x) := by
  rw [BSD_B4_residueTraceFactor, dif_pos h]

/-- **B4 §5 — the trace-mod-`𝔭` decomposition (the
headline).** The residue of the integral trace of `x` in
`𝓞 K ⧸ 𝔭` is the sum over the primes above `𝔭` of the
residue trace factor: §4b identifies the residue with the
trace over `𝓞 L ⧸ 𝔭.map`, §4.6 splits it into the local
factors at the prime powers, and §3 evaluates each local
factor as the ramification index times the residue-field
trace. The integral-basis package `(c, hc, hspan)` is the
A3 package of §4b. -/
theorem BSD_B4_trace_mod_prime (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥) (x : 𝓞 L) :
    Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x)
      = ∑ 𝔓 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓 x := by
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  rw [BSD_B4_trace_quotient_map c hc hspan 𝔭 x, BSD_B4_trace_map_eq_sum 𝔭 h𝔭0 x]
  refine Finset.sum_congr rfl fun 𝔓 h𝔓 => ?_
  have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓
  rw [BSD_B4_localTraceFactor_of_prime 𝔭 h𝔭0 hdata.1 hdata.2.1 x,
    BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hdata.2.2 x]
  exact BSD_B4_trace_quotient_pow h𝔭0 hdata.1 hdata.2.1 hdata.2.2 x
    (Ideal.ramificationIdx' 𝔭 𝔓) le_rfl


/-! ### §6. The residue-field form of T2's fibre sum -/

/-- **B4 §6.0 — the trace element's residue is the transported
residue of the integral trace.** The quotient map
`ι := quotientMap 𝔍 (algebraMap (𝓞 K) S)` for
`S = ↥(integralClosure (𝓞 K) Ω)` sends the residue of
`BSD_B4_traceInt x` to the residue of T2's trace element:
both are the image of `Algebra.trace K L x` under the
respective maps, by §0.5 and the scalar tower. -/
theorem BSD_B4_traceElem_mk (𝔭 : Ideal (𝓞 K))
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))}
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭) (x : 𝓞 L) :
    (Ideal.Quotient.mk 𝔍) (BSD_T2_traceElem x)
      = Ideal.quotientMap 𝔍 (algebraMap (𝓞 K)
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (le_of_eq h𝔍o.symm)
          (Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x)) := by
  have hval : algebraMap (𝓞 K) ↥(integralClosure (𝓞 K) (AlgebraicClosure L))
        (BSD_B4_traceInt x) = BSD_T2_traceElem x := by
    apply Subtype.ext
    show algebraMap (𝓞 K) (AlgebraicClosure L) (BSD_B4_traceInt x)
      = algebraMap K (AlgebraicClosure L) (Algebra.trace K L (x : L))
    rw [IsScalarTower.algebraMap_apply (𝓞 K) K (AlgebraicClosure L)]
    have hcoe : algebraMap (𝓞 K) K (BSD_B4_traceInt x)
        = Algebra.trace K L (x : L) := BSD_B4_traceInt_coe x
    rw [hcoe]
  rw [Ideal.quotientMap_mk, hval]

set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 6400000 in
/-- **B4 §6 — the residue-field form of the fibre sum.** For
`𝔓` above `𝔭` and `𝔍` above `𝔓` in the integral closure in
`Ω`, the sum over the fibre of `𝔓` of the residues of the
restricted embeddings is the ramification index times the
residue-field trace of `x mod 𝔓`, transported to the residue
field of `𝔍`. Proved by CRT isolation: replace `x` by an
`x'` congruent to `x` mod `𝔓` and lying in every other
prime power above `𝔭`; the other fibres then vanish
(T1's induced-prime relation), the `𝔓`-fibre is unchanged
(T2's residue compatibility), T2's grouped decomposition
collapses to the `𝔓`-fibre, and §6.0 + §5 read it off. -/
theorem BSD_B4_fiber_sum_residue (c : Module.Basis κ K L)
    (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓 ∈ BSD_T1_primesAbove 𝔭)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    {𝔍 : Ideal ↥(integralClosure (𝓞 K) (AlgebraicClosure L))} (h𝔍 : 𝔍.IsPrime)
    (h𝔍o : 𝔍.comap (algebraMap (𝓞 K)
      ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) = 𝔭)
    (x : 𝓞 L) :
    ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x)
      = ((Ideal.ramificationIdx' 𝔭 𝔓 :
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) ⧸ 𝔍))
        • Ideal.quotientMap 𝔍 (algebraMap (𝓞 K)
            ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (le_of_eq h𝔍o.symm)
            (@Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
              (BSD_B4_algebraQuotientOfComapEq h𝔓c) (Ideal.Quotient.mk 𝔓 x)) := by
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have hdata := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔓
  -- the ramification index at a prime above `𝔭` is at least 1
  have he1 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔 ∈ BSD_T1_primesAbove 𝔭 →
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 := by
    intro 𝔔 h𝔔
    have hd := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hd.1 hd.2.1,
      factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    have hmem : 𝔔 ∈ BSD_T1_primesAbove 𝔭 := h𝔔
    unfold BSD_T1_primesAbove at hmem
    rwa [Multiset.mem_toFinset] at hmem
  have hpowle : ∀ {𝔔 : Ideal (𝓞 L)},
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 →
      𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) ≤ 𝔔 := by
    intro 𝔔 he
    conv_lhs => rw [show Ideal.ramificationIdx' 𝔭 𝔔
        = 1 + (Ideal.ramificationIdx' 𝔭 𝔔 - 1) from
      (Nat.add_sub_cancel' he).symm, pow_add]
    rw [pow_one]
    calc 𝔔 * 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔 - 1)
        ≤ 𝔔 * ⊤ := Ideal.mul_mono le_rfl le_top
      _ = 𝔔 := Ideal.mul_top (I := 𝔔)
  -- CRT isolation of `x'`
  have hcop : IsCoprime 𝔓 (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) := by
    have h := BSD_B4_isCoprime_modulus 𝔭 h𝔭0 hdata.1 hdata.2.1
      ((BSD_T1_primesAbove 𝔭).erase 𝔓) (Finset.notMem_erase 𝔓 _)
      (fun 𝔔 h𝔔 => (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp
        (Finset.mem_of_mem_erase h𝔔))
    rw [Ideal.isCoprime_iff_add] at h ⊢
    have hle : 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓) ≤ 𝔓 :=
      hpowle (he1 h𝔓)
    have h1le : (1 : Ideal (𝓞 L)) ≤ 𝔓 + BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      h ▸ add_le_add_left hle _
    apply le_antisymm _ h1le
    rw [Ideal.one_eq_top]
    exact le_top
  obtain ⟨z, hz⟩ := (Ideal.quotientMulEquivQuotientProd 𝔓
    (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) hcop).surjective
    (Ideal.Quotient.mk 𝔓 x, 0)
  obtain ⟨x', rfl⟩ := Ideal.Quotient.mk_surjective z
  have hΦmk : (Ideal.quotientMulEquivQuotientProd 𝔓
        (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) hcop)
        (Ideal.Quotient.mk _ x')
      = (Ideal.Quotient.mk _ x', Ideal.Quotient.mk _ x') := by
    apply Prod.ext
    · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
    · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]
  rw [hΦmk] at hz
  have hx'1 : x' - x ∈ 𝔓 := by
    have h1 : Ideal.Quotient.mk 𝔓 x' = Ideal.Quotient.mk 𝔓 x :=
      congrArg Prod.fst hz
    exact (Ideal.Quotient.eq).mp h1
  have hx'M : x' ∈ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) := by
    have h2 : Ideal.Quotient.mk (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) x'
        = 0 := congrArg Prod.snd hz
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
  have hx'2 : ∀ 𝔔 ∈ BSD_T1_primesAbove 𝔭, 𝔔 ≠ 𝔓 →
      x' ∈ 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) := by
    intro 𝔔 h𝔔 hne
    have hmem : 𝔔 ∈ (BSD_T1_primesAbove 𝔭).erase 𝔓 :=
      Finset.mem_erase.mpr ⟨hne, h𝔔⟩
    have hdvd : 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
        ∣ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      Finset.dvd_prod_of_mem _ hmem
    exact (Ideal.dvd_iff_le).mp hdvd hx'M
  -- the other fibres vanish at `x'`
  have hother : ∀ 𝔔 ∈ BSD_T1_primesAbove 𝔭, 𝔔 ≠ 𝔓 →
      ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔔, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x') = 0 := by
    intro 𝔔 h𝔔 hne
    refine Finset.sum_eq_zero fun σ hσ => ?_
    have hσ' : BSD_T1_inducedPrime σ 𝔍 = 𝔔 := BSD_T1_mem_fiber.mp hσ
    have hx'𝔔 : x' ∈ 𝔔 := hpowle (he1 h𝔔) (hx'2 𝔔 h𝔔 hne)
    have hmem : BSD_T1_embMap σ x' ∈ 𝔍 := by
      rw [← BSD_T1_mem_inducedPrime, hσ']
      exact hx'𝔔
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  -- the `𝔓`-fibre is unchanged
  have hsame : ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x')
      = ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x) :=
    Finset.sum_congr rfl fun σ hσ =>
      BSD_T2_residue_compat hσ x' x hx'1
  -- T2's grouped decomposition collapses to the `𝔓`-fibre
  have hcollapse : (Ideal.Quotient.mk 𝔍) (BSD_T2_traceElem x')
      = ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x') := by
    rw [BSD_T2_trace_reduced_grouped h𝔭max h𝔭0 𝔍 h𝔍 h𝔍o x']
    exact Finset.sum_eq_single_of_mem 𝔓 h𝔓 hother
  -- §5 at `x'`, collapsed to the `𝔓`-term
  have h5 : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x')
      = ((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) : 𝓞 K ⧸ 𝔭)
        * @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
            (BSD_B4_algebraQuotientOfComapEq h𝔓c) (Ideal.Quotient.mk 𝔓 x) := by
    have h5' := BSD_B4_trace_mod_prime c hc hspan 𝔭 h𝔭0 x'
    have hsingle : ∑ 𝔔 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔔 x'
        = BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓 x' := by
      refine Finset.sum_eq_single_of_mem 𝔓 h𝔓 fun 𝔔 h𝔔 hne => ?_
      have hd𝔔 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
      rw [BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hd𝔔.2.2 x']
      have hmk0 : Ideal.Quotient.mk 𝔔 x' = 0 := by
        refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
        exact hpowle (he1 h𝔔) (hx'2 𝔔 h𝔔 hne)
      rw [hmk0, map_zero, mul_zero]
    rw [h5', hsingle, BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hdata.2.2 x',
      (Ideal.Quotient.eq).mpr hx'1]
  calc ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x)
      = ∑ σ ∈ BSD_T1_fiber 𝔭 𝔍 𝔓, (Ideal.Quotient.mk 𝔍) (BSD_T1_embMap σ x') :=
        hsame.symm
    _ = (Ideal.Quotient.mk 𝔍) (BSD_T2_traceElem x') := hcollapse.symm
    _ = Ideal.quotientMap 𝔍 (algebraMap (𝓞 K)
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (le_of_eq h𝔍o.symm)
          (Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt x')) :=
        BSD_B4_traceElem_mk 𝔭 h𝔍o x'
    _ = Ideal.quotientMap 𝔍 (algebraMap (𝓞 K)
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (le_of_eq h𝔍o.symm)
          (((Ideal.ramificationIdx' 𝔭 𝔓 : ℕ) : 𝓞 K ⧸ 𝔭)
            * @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
                (BSD_B4_algebraQuotientOfComapEq h𝔓c)
                (Ideal.Quotient.mk 𝔓 x)) := by
        rw [h5]
    _ = ((Ideal.ramificationIdx' 𝔭 𝔓 :
          ↥(integralClosure (𝓞 K) (AlgebraicClosure L)) ⧸ 𝔍))
          • Ideal.quotientMap 𝔍 (algebraMap (𝓞 K)
              ↥(integralClosure (𝓞 K) (AlgebraicClosure L))) (le_of_eq h𝔍o.symm)
              (@Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
                (BSD_B4_algebraQuotientOfComapEq h𝔓c)
                (Ideal.Quotient.mk 𝔓 x)) := by
        rw [map_mul, map_natCast, smul_eq_mul]


/-! ### §7. The separability package -/

/-- **B4 §7.0 — residue fields of `𝓞 K` are finite.** The
`𝓞 K` form of §3's `BSD_B4_finite_quotient` (same
`absNorm` argument). -/
theorem BSD_B4_finite_quotient_K {J : Ideal (𝓞 K)} (hJ : J ≠ ⊥) :
    Finite (𝓞 K ⧸ J) := by
  have hnorm0 : Ideal.absNorm J ≠ 0 :=
    fun hh => hJ (Ideal.absNorm_eq_zero_iff.1 hh)
  have hmem : ((Ideal.absNorm J : ℕ) : 𝓞 K) ∈ J := Ideal.absNorm_mem J
  have hcard : Nat.card
      (𝓞 K ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 K)}) ≠ 0 := by
    rw [← Submodule.cardQuot_apply, ← Ideal.absNorm_apply,
      Ideal.absNorm_span_singleton]
    exact Int.natAbs_ne_zero.2 (Algebra.norm_ne_zero_iff.2
      (Nat.cast_ne_zero.2 hnorm0))
  have hfin1 : Finite
      (𝓞 K ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 K)}) :=
    Nat.finite_of_card_ne_zero hcard
  let f : (𝓞 K ⧸ Ideal.span {((Ideal.absNorm J : ℕ) : 𝓞 K)})
      → (𝓞 K ⧸ J) :=
    Ideal.Quotient.lift _ (Ideal.Quotient.mk J) (by
      intro a ha
      rw [Ideal.mem_span_singleton] at ha
      obtain ⟨c, rfl⟩ := ha
      rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      show c • ((Ideal.absNorm J : ℕ) : 𝓞 K) ∈ J
      exact J.smul_mem _ hmem)
  refine Finite.of_surjective f fun y => ?_
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective y
  exact ⟨Ideal.Quotient.mk _ r, Ideal.Quotient.lift_mk _ _ _⟩

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §7.1 — the residue extension is separable.** The
residue fields are finite, hence perfect, and a finite
extension of a perfect field is separable. The algebra is
the §0.3 quotient algebra; the `Fact` instance is supplied
from `h𝔓c` in the proof. -/
theorem BSD_B4_residue_separable (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    @Algebra.IsSeparable (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔓c) := by
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓c⟩
  haveI : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Finite (𝓞 K ⧸ 𝔭) := BSD_B4_finite_quotient_K h𝔭0
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  exact inferInstance

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §7.2 — the residue trace form is nondegenerate.**
`Algebra.traceForm_nondegenerate` at the separable residue
extension of §7.1. -/
theorem BSD_B4_residue_traceForm_nondegenerate (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    @LinearMap.BilinForm.Nondegenerate (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
      (@Algebra.toModule (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
        (BSD_B4_algebraQuotientOfComapEq h𝔓c))
      (@Algebra.traceForm (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
        (BSD_B4_algebraQuotientOfComapEq h𝔓c)) := by
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓c⟩
  haveI : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Finite (𝓞 K ⧸ 𝔭) := BSD_B4_finite_quotient_K h𝔭0
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : Algebra.IsSeparable (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    BSD_B4_residue_separable 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c
  exact traceForm_nondegenerate _ _

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1600000 in
/-- **B4 §7.3 — the residue trace is surjective.**
`Algebra.trace_surjective` at the separable residue
extension of §7.1; the trace is taken for the §0.3 quotient
algebra (the instance in scope through the `Fact`). -/
theorem BSD_B4_residue_trace_surjective (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal]
    (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) :
    Function.Surjective (@Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔓c)) := by
  haveI : Fact (𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭) := ⟨h𝔓c⟩
  haveI : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
  haveI : Finite (𝓞 L ⧸ 𝔓) := BSD_B4_finite_quotient h𝔓0
  haveI : Finite (𝓞 K ⧸ 𝔭) := BSD_B4_finite_quotient_K h𝔭0
  haveI : Module.Finite (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    Module.Finite.of_restrictScalars_finite ℤ _ _
  haveI : Algebra.IsSeparable (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) :=
    BSD_B4_residue_separable 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c
  exact Algebra.trace_surjective _ _


open scoped nonZeroDivisors

/-! ### §8. The unramified case -/

/-- **B4 §8.0 — a uniformiser of a prime of `𝓞 K`.** For
`𝔭` prime nonzero in `𝓞 K` there is `a ∈ 𝔭` with
`factorization (span {a}) 𝔭 = 1`: `𝔭 ≠ 𝔭 ^ 2` (their
factorisations at `𝔭` are `1` and `2`), so some
`a ∈ 𝔭 ∖ 𝔭 ^ 2` exists, and its factorisation at `𝔭` is
exactly `1` (at least `1` since `𝔭 ∣ span {a}`, at most
`1` since `𝔭 ^ 2 ∤ span {a}`). The factorisation facts are
the generic UFM ones, as in §2. -/
theorem BSD_B4_exists_uniformiser_K {𝔭 : Ideal (𝓞 K)} (h𝔭 : 𝔭.IsPrime)
    (h𝔭0 : 𝔭 ≠ ⊥) :
    ∃ a : 𝓞 K, a ∈ 𝔭 ∧ factorization (Ideal.span {a}) 𝔭 = 1 := by
  have hfacself : factorization 𝔭 𝔭 = 1 := by
    rw [factorization_eq_count,
      UniqueFactorizationMonoid.normalizedFactors_irreducible
        (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
          (Ideal.prime_of_isPrime h𝔭0 h𝔭)),
      normalize_eq, Multiset.count_singleton_self]
  have h𝔭2 : 𝔭 ^ 2 ≠ 𝔭 := by
    intro h
    have h2 : factorization (𝔭 ^ 2) 𝔭 = 2 := by
      rw [factorization_pow, Finsupp.smul_apply, hfacself, smul_eq_mul, mul_one]
    rw [h, hfacself] at h2
    exact (by decide : (1 : ℕ) ≠ 2) h2
  have hle : 𝔭 ^ 2 ≤ 𝔭 := by
    rw [pow_two]
    calc 𝔭 * 𝔭 ≤ 𝔭 * ⊤ := Ideal.mul_mono le_rfl le_top
      _ = 𝔭 := Ideal.mul_top (I := 𝔭)
  obtain ⟨a, ha𝔭, ha2⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hle h𝔭2)
  refine ⟨a, ha𝔭, ?_⟩
  have ha0 : a ≠ 0 := by
    intro h
    rw [h] at ha2
    exact ha2 (Ideal.zero_mem _)
  have hspan0 : Ideal.span {a} ≠ 0 := by
    have hne : Ideal.span {a} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]
      exact ha0
    simpa only [Ideal.zero_eq_bot] using hne
  have hge : 1 ≤ factorization (Ideal.span {a}) 𝔭 := by
    rw [factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    rw [UniqueFactorizationMonoid.mem_normalizedFactors_iff hspan0]
    exact ⟨Ideal.prime_of_isPrime h𝔭0 h𝔭, by
      rw [Ideal.dvd_iff_le]
      exact (Ideal.span_singleton_le_iff_mem 𝔭).mpr ha𝔭⟩
  have hle1 : factorization (Ideal.span {a}) 𝔭 ≤ 1 := by
    by_contra hgt
    push_neg at hgt
    have hnf𝔭 : UniqueFactorizationMonoid.normalizedFactors 𝔭 = {𝔭} := by
      rw [UniqueFactorizationMonoid.normalizedFactors_irreducible
          (UniqueFactorizationMonoid.irreducible_iff_prime.mpr
            (Ideal.prime_of_isPrime h𝔭0 h𝔭)), normalize_eq]
    have hdvd : 𝔭 ^ 2 ∣ Ideal.span {a} := by
      rw [UniqueFactorizationMonoid.dvd_iff_normalizedFactors_le_normalizedFactors
        (show 𝔭 ^ 2 ≠ 0 from pow_ne_zero 2
          (by simpa only [Ideal.zero_eq_bot] using h𝔭0)) hspan0,
        Multiset.le_iff_count]
      intro b
      by_cases hb : b = 𝔭
      · rw [hb, UniqueFactorizationMonoid.normalizedFactors_pow, hnf𝔭]
        have hcnt : Multiset.count 𝔭 (2 • {𝔭}) = 2 := by simp
        rw [hcnt, ← factorization_eq_count]
        exact hgt
      · have h0 : Multiset.count b
            (UniqueFactorizationMonoid.normalizedFactors (𝔭 ^ 2)) = 0 := by
          rw [UniqueFactorizationMonoid.normalizedFactors_pow, hnf𝔭]
          simp [hb]
        rw [h0]
        exact Nat.zero_le _
    have hmem : a ∈ 𝔭 ^ 2 := by
      have hle2 : Ideal.span {a} ≤ 𝔭 ^ 2 := (Ideal.dvd_iff_le).mp hdvd
      exact hle2 (Ideal.mem_span_singleton_self a)
    exact ha2 hmem
  exact le_antisymm hle1 hge


/-- **B4 §8.1 — factorisation of a principal ideal along
the algebra map.** For `a ≠ 0` in `𝓞 K` and a prime
`𝔔 ≠ ⊥` of `𝓞 L` whose comap is nonzero, the
factorisation of `span {f a}` at `𝔔` is the ramification
index over the comap times the factorisation of
`span {a}` at the comap. Proved by transporting the
factorisation product decomposition of `span {a}` (the
`𝓞 K` product form, `BSD_T4_factorization_prod_K`) along
`f` and collapsing the resulting sum over the support:
only the prime over the comap contributes (§0.2), the
others vanish (a prime ideal mapping into `𝔔` lies over
the comap). -/
theorem BSD_B4_factorization_map_span_singleton {a : 𝓞 K} (ha : a ≠ 0)
    {𝔔 : Ideal (𝓞 L)} (h𝔔 : 𝔔.IsPrime) (h𝔔0 : 𝔔 ≠ ⊥)
    (h𝔔c0 : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥) :
    factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a}) 𝔔
      = Ideal.ramificationIdx'
          (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) 𝔔
        * factorization (Ideal.span {a}) (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) := by
  have hspan0 : Ideal.span {a} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact ha
  have hspan0' : Ideal.span {a} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hspan0
  have hspan : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a}
      = (Ideal.span {a}).map (algebraMap (𝓞 K) (𝓞 L)) := by
    rw [Ideal.map_span, Set.image_singleton]
  have hprod : (factorization (Ideal.span {a})).prod (fun 𝔭₀ n => 𝔭₀ ^ n)
      = Ideal.span {a} :=
    BSD_T4_factorization_prod_K (Ideal.span {a}) hspan0
  have hmapprod : ∀ (s : Finset (Ideal (𝓞 K))) (g : Ideal (𝓞 K) → Ideal (𝓞 K)),
      (∏ 𝔭₀ ∈ s, g 𝔭₀).map (algebraMap (𝓞 K) (𝓞 L))
        = ∏ 𝔭₀ ∈ s, (g 𝔭₀).map (algebraMap (𝓞 K) (𝓞 L)) := by
    intro s g
    induction s using Finset.induction with
    | empty =>
        rw [Finset.prod_empty, Finset.prod_empty, Ideal.one_eq_top,
          Ideal.map_top, Ideal.one_eq_top]
    | @insert b s hb ih =>
        rw [Finset.prod_insert hb, Ideal.map_mul, ih, Finset.prod_insert hb]
  have hfactor : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a}) 𝔔
      = ∑ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
          factorization (Ideal.span {a}) 𝔭₀
            * factorization (𝔭₀.map (algebraMap (𝓞 K) (𝓞 L))) 𝔔 := by
    have e1 : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a}
        = ∏ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
            (𝔭₀ ^ (factorization (Ideal.span {a}) 𝔭₀)).map
              (algebraMap (𝓞 K) (𝓞 L)) := by
      conv_lhs => rw [hspan, ← hprod]
      show ((factorization (Ideal.span {a})).prod (fun 𝔭₀ n => 𝔭₀ ^ n)).map
          (algebraMap (𝓞 K) (𝓞 L))
        = ∏ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
            (𝔭₀ ^ (factorization (Ideal.span {a}) 𝔭₀)).map
              (algebraMap (𝓞 K) (𝓞 L))
      rw [show ((factorization (Ideal.span {a})).prod (fun 𝔭₀ n => 𝔭₀ ^ n))
          = ∏ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
              𝔭₀ ^ (factorization (Ideal.span {a}) 𝔭₀) from by
            unfold Finsupp.prod
            rfl,
        hmapprod]
    rw [e1, BSD_B4_factorization_prod_apply _ _ _ (fun 𝔭₀ h𝔭₀ => by
      have h𝔭₀0 : 𝔭₀ ≠ ⊥ := by
        have hmem : 𝔭₀ ∈ UniqueFactorizationMonoid.normalizedFactors
            (Ideal.span {a}) := by
          rw [← Multiset.count_pos, ← factorization_eq_count]
          exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔭₀)
        have hprime : Prime 𝔭₀ :=
          (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspan0').mp hmem |>.1
        intro hbot
        rw [hbot] at hprime
        exact hprime.ne_zero rfl
      rw [Ideal.map_pow]
      exact BSD_B4_pow_ne_bot (BSD_T1_map_ne_bot h𝔭₀0) _)]
    refine Finset.sum_congr rfl fun 𝔭₀ _ => ?_
    rw [Ideal.map_pow, BSD_B4_factorization_pow_apply]
  rw [hfactor]
  have hprime_of_mem : ∀ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
      𝔭₀.IsPrime ∧ 𝔭₀ ≠ ⊥ := by
    intro 𝔭₀ h𝔭₀
    have hmem : 𝔭₀ ∈ UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {a}) := by
      rw [← Multiset.count_pos, ← factorization_eq_count]
      exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp h𝔭₀)
    have hprime : Prime 𝔭₀ :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspan0').mp hmem |>.1
    refine ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
      rw [hbot] at hprime
      exact hprime.ne_zero rfl⟩
  have hvanish : ∀ 𝔭₀ ∈ (factorization (Ideal.span {a})).support,
      𝔭₀ ≠ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) →
      factorization (𝔭₀.map (algebraMap (𝓞 K) (𝓞 L))) 𝔔 = 0 := by
    intro 𝔭₀ h𝔭₀ hne
    have hdata := hprime_of_mem 𝔭₀ h𝔭₀
    by_contra hne0
    have hle : 𝔭₀.map (algebraMap (𝓞 K) (𝓞 L)) ≤ 𝔔 :=
      BSD_B4_le_of_factorization_ne_zero (BSD_T1_map_ne_bot hdata.2) hne0
    have hle2 : 𝔭₀ ≤ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) :=
      Ideal.le_comap_of_map_le hle
    have hnetop : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊤ := by
      intro htop
      have h1 : (1 : 𝓞 K) ∈ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) := by
        rw [htop]; exact trivial
      rw [Ideal.mem_comap, map_one] at h1
      exact h𝔔.ne_top (Ideal.eq_top_of_isUnit_mem _ h1 isUnit_one)
    exact hne ((hdata.1.isMaximal hdata.2).eq_of_le hnetop hle2)
  by_cases hmem : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L))
      ∈ (factorization (Ideal.span {a})).support
  · rw [Finset.sum_eq_single_of_mem _ hmem (fun 𝔭₀ h𝔭₀ hne => by
      rw [hvanish 𝔭₀ h𝔭₀ hne, mul_zero])]
    rw [mul_comm, BSD_B4_ramificationIdx_eq_factorization h𝔔c0 h𝔔 h𝔔0]
  · rw [Finset.sum_eq_zero (fun 𝔭₀ h𝔭₀ => by
      rw [hvanish 𝔭₀ h𝔭₀ (fun h => hmem (h ▸ h𝔭₀)), mul_zero]),
      Finsupp.notMem_support_iff.mp hmem, mul_zero]


set_option synthInstance.maxHeartbeats 4000000 in
set_option maxHeartbeats 6400000 in
/-- **B4 §8.2 — the unramified case.** If
`ramificationIdx 𝔭 𝔓 = 1`, then
`𝔓 ∤ differentIdeal (𝓞 K) (𝓞 L)`: the different is not
contained in `𝔓`. By contradiction through
`differentialIdeal_le_iff`: if the different were
contained in `𝔓`, the trace would send the inverse
different submodule at `𝔓` into the integers. The
element `x = y / f a₀` lies in that submodule but its
trace does not: `a₀` is a uniformiser of `𝔭` (§8.0),
`y` is CRT-chosen (§6's pattern) with `y ≡ y₀ (mod 𝔓)`
for a lift `y₀` of a residue class of trace `1` (§7.3),
`y ∈ 𝔓' ^ (ramificationIdx 𝔭 𝔓')` at every other prime
above `𝔭`, and `y ∈ 𝔔 ^ (v_𝔔 (f a₀))` at every prime
divisor `𝔔` of `f a₀` away from `𝔭`; the membership
`x ∈ 𝔓 ⁻¹` is the pointwise factorisation check of
§8.1, and `trace x ∉ 1` reads off §5 at `y`: the residue
of `traceInt y` is `1`, while `trace x ∈ 1` would force
`traceInt y ∈ a₀ 𝓞 K ⊆ 𝔭`. -/
theorem BSD_B4_not_le_different_of_ramificationIdx_eq_one
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (he : Ideal.ramificationIdx' 𝔭 𝔓 = 1) :
    ¬ differentIdeal (𝓞 K) (𝓞 L) ≤ 𝔓 := by
  classical
  intro hdle
  have h𝔭max : 𝔭.IsMaximal := inferInstance
  have h𝔭prime : 𝔭.IsPrime := h𝔭max.isPrime
  have h𝔓mem : 𝔓 ∈ BSD_T1_primesAbove 𝔭 :=
    (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr ⟨h𝔓, h𝔓0, h𝔓c⟩
  have h01 : (0 : 𝓞 K ⧸ 𝔭) ≠ 1 := by
    intro h01
    have e1 : Ideal.Quotient.mk 𝔭 (0 : 𝓞 K) = Ideal.Quotient.mk 𝔭 (1 : 𝓞 K) := by
      rw [map_zero, map_one]; exact h01
    have h1 : (1 : 𝓞 K) ∈ 𝔭 := by
      have h2 := (Ideal.Quotient.eq).mp e1
      rw [zero_sub] at h2
      have h4 : (- -1 : 𝓞 K) ∈ 𝔭 :=
        (Ideal.neg_mem_iff (I := 𝔭) (a := (-1 : 𝓞 K))).mpr h2
      rwa [neg_neg] at h4
    exact h𝔭max.ne_top ((Ideal.eq_top_iff_one 𝔭).mpr h1)
  -- (1) the uniformiser of `𝔭` and its factorisation data
  obtain ⟨a₀, ha₀mem, ha₀fac⟩ := BSD_B4_exists_uniformiser_K h𝔭prime h𝔭0
  have ha₀0 : a₀ ≠ 0 := by
    intro h
    rw [h] at ha₀fac
    have h1 : Ideal.span {(0 : 𝓞 K)} = ⊥ :=
      (Ideal.span_singleton_eq_bot).mpr rfl
    rw [h1] at ha₀fac
    have h2 : factorization (⊥ : Ideal (𝓞 K)) 𝔭 = 0 := by
      have h3 : (⊥ : Ideal (𝓞 K)) = 0 := Ideal.zero_eq_bot.symm
      rw [h3, factorization_zero, Finsupp.zero_apply]
    rw [h2] at ha₀fac
    exact (by decide : (0 : ℕ) ≠ 1) ha₀fac
  have hfa₀ : algebraMap (𝓞 K) (𝓞 L) a₀ ≠ 0 :=
    fun h => ha₀0 ((FaithfulSMul.algebraMap_injective (𝓞 K) (𝓞 L))
      (h.trans (map_zero _).symm))
  have hspanfa0 : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact hfa₀
  have hspanfa0' : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≠ 0 := by
    simpa only [Ideal.zero_eq_bot] using hspanfa0
  -- the ramification index at a prime above `𝔭` is at least 1, and `𝔔 ^ e ≤ 𝔔`
  have he1 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔 ∈ BSD_T1_primesAbove 𝔭 →
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 := by
    intro 𝔔 h𝔔
    have hd := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
    rw [BSD_B4_ramificationIdx_eq_factorization h𝔭0 hd.1 hd.2.1,
      factorization_eq_count]
    refine Multiset.count_pos.mpr ?_
    have hmem : 𝔔 ∈ BSD_T1_primesAbove 𝔭 := h𝔔
    unfold BSD_T1_primesAbove at hmem
    rwa [Multiset.mem_toFinset] at hmem
  have hpowle : ∀ {𝔔 : Ideal (𝓞 L)},
      1 ≤ Ideal.ramificationIdx' 𝔭 𝔔 →
      𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) ≤ 𝔔 := by
    intro 𝔔 he𝔔
    conv_lhs => rw [show Ideal.ramificationIdx' 𝔭 𝔔
        = 1 + (Ideal.ramificationIdx' 𝔭 𝔔 - 1) from
      (Nat.add_sub_cancel' he𝔔).symm, pow_add]
    rw [pow_one]
    calc 𝔔 * 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔 - 1)
        ≤ 𝔔 * ⊤ := Ideal.mul_mono le_rfl le_top
      _ = 𝔔 := Ideal.mul_top (I := 𝔔)
  -- (2) a residue class of trace `1` and a lift
  obtain ⟨w, hw⟩ := BSD_B4_residue_trace_surjective 𝔭 h𝔭0 h𝔓 h𝔓0 h𝔓c 1
  obtain ⟨y₀, hy₀⟩ := Ideal.Quotient.mk_surjective w
  rw [← hy₀] at hw
  -- (3) the bad primes, the two moduli, and the CRT choice of `y`
  set Bad := (UniqueFactorizationMonoid.normalizedFactors
    (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀})).toFinset.filter
    (fun 𝔔 => 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ 𝔭) with hBad
  set M₂ := ∏ 𝔔 ∈ Bad,
    𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔) with hM₂
  have hBadprime : ∀ 𝔔 ∈ Bad, 𝔔.IsPrime ∧ 𝔔 ≠ ⊥ ∧
      𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ 𝔭 := by
    intro 𝔔 h𝔔
    rw [hBad, Finset.mem_filter] at h𝔔
    have hmem : 𝔔 ∈ UniqueFactorizationMonoid.normalizedFactors
        (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) := by
      have h1 := h𝔔.1
      rwa [Multiset.mem_toFinset] at h1
    have hprime : Prime 𝔔 :=
      (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
    exact ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
      rw [hbot] at hprime
      exact hprime.ne_zero rfl, h𝔔.2⟩
  have hcopDistinct : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔.IsPrime → 𝔔 ≠ ⊥ → 𝔔 ≠ 𝔓 →
      IsCoprime 𝔓 𝔔 := by
    intro 𝔔 h𝔔 h𝔔0 hne
    rw [Ideal.isCoprime_iff_add]
    have h𝔓max : 𝔓.IsMaximal := h𝔓.isMaximal h𝔓0
    have h𝔔max : 𝔔.IsMaximal := h𝔔.isMaximal h𝔔0
    by_contra hne1
    have hne1' : 𝔓 + 𝔔 ≠ ⊤ := by
      rw [← Ideal.one_eq_top]; exact hne1
    have h1 : 𝔓 = 𝔓 + 𝔔 := h𝔓max.eq_of_le hne1' le_sup_left
    have h2 : 𝔔 ≤ 𝔓 := h1 ▸ le_sup_right
    exact hne (h𝔔max.eq_of_le h𝔓.ne_top h2)
  have hcopM₁ : IsCoprime 𝔓 (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)) := by
    have h := BSD_B4_isCoprime_modulus 𝔭 h𝔭0 h𝔓 h𝔓0
      ((BSD_T1_primesAbove 𝔭).erase 𝔓) (Finset.notMem_erase 𝔓 _)
      (fun 𝔔 h𝔔 => (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp
        (Finset.mem_of_mem_erase h𝔔))
    rw [Ideal.isCoprime_iff_add] at h ⊢
    have hle : 𝔓 ^ (Ideal.ramificationIdx' 𝔭 𝔓) ≤ 𝔓 :=
      hpowle (he1 h𝔓mem)
    have h1le : (1 : Ideal (𝓞 L))
        ≤ 𝔓 + BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      h ▸ add_le_add_left hle _
    apply le_antisymm _ h1le
    rw [Ideal.one_eq_top]
    exact le_top
  have hcopM₂ : IsCoprime 𝔓 M₂ := by
    have key : ∀ s : Finset (Ideal (𝓞 L)), s ⊆ Bad →
        IsCoprime 𝔓 (∏ 𝔔 ∈ s,
          𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
          intro _
          rw [Finset.prod_empty]
          exact isCoprime_one_right
      | @insert 𝔔 s h𝔔 ih =>
          intro hs
          have h𝔔Bad : 𝔔 ∈ Bad := hs (Finset.mem_insert_self 𝔔 s)
          have hs' : s ⊆ Bad := fun 𝔓' h𝔓' => hs (Finset.mem_insert_of_mem h𝔓')
          have hdata := hBadprime 𝔔 h𝔔Bad
          have hne : 𝔔 ≠ 𝔓 := by
            intro h
            rw [h, h𝔓c] at hdata
            exact hdata.2.2 rfl
          rw [Finset.prod_insert h𝔔]
          exact IsCoprime.mul_right
            (IsCoprime.pow_right (hcopDistinct hdata.1 hdata.2.1 hne)) (ih hs')
    exact key Bad (fun 𝔔 h𝔔 => h𝔔)
  have hcopN : IsCoprime 𝔓
      (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂) :=
    IsCoprime.mul_right hcopM₁ hcopM₂
  obtain ⟨z, hz⟩ := (Ideal.quotientMulEquivQuotientProd 𝔓
    (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂)
    hcopN).surjective (Ideal.Quotient.mk 𝔓 y₀, 0)
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective z
  have hΦmk : (Ideal.quotientMulEquivQuotientProd 𝔓
        (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂)
        hcopN) (Ideal.Quotient.mk _ y)
      = (Ideal.Quotient.mk _ y, Ideal.Quotient.mk _ y) := by
    apply Prod.ext
    · rw [Ideal.quotientMulEquivQuotientProd_fst, Ideal.Quotient.factor_mk]
    · rw [Ideal.quotientMulEquivQuotientProd_snd, Ideal.Quotient.factor_mk]
  rw [hΦmk] at hz
  have hmk𝔓 : Ideal.Quotient.mk 𝔓 y = Ideal.Quotient.mk 𝔓 y₀ := congrArg Prod.fst hz
  have hyN : y ∈ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) * M₂ := by
    have h2 : Ideal.Quotient.mk (BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓)
        * M₂) y
        = 0 := congrArg Prod.snd hz
    exact (Ideal.Quotient.eq_zero_iff_mem).mp h2
  have hyM₁ : y ∈ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
    Ideal.mul_le_left hyN
  have hyM₂ : y ∈ M₂ :=
    Ideal.mul_le_right hyN
  have hy𝔓' : ∀ 𝔔 ∈ BSD_T1_primesAbove 𝔭, 𝔔 ≠ 𝔓 →
      y ∈ 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔) := by
    intro 𝔔 h𝔔 hne
    have hmem : 𝔔 ∈ (BSD_T1_primesAbove 𝔭).erase 𝔓 :=
      Finset.mem_erase.mpr ⟨hne, h𝔔⟩
    have hdvd : 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
        ∣ BSD_B4_modulus 𝔭 ((BSD_T1_primesAbove 𝔭).erase 𝔓) :=
      Finset.dvd_prod_of_mem _ hmem
    exact (Ideal.dvd_iff_le).mp hdvd hyM₁
  have hyBad : ∀ 𝔔 ∈ Bad,
      y ∈ 𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔) := by
    intro 𝔔 h𝔔
    have hdvd : 𝔔 ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)
        ∣ ∏ 𝔔' ∈ Bad,
          𝔔' ^ (factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔') :=
      Finset.dvd_prod_of_mem _ h𝔔
    exact (Ideal.dvd_iff_le).mp hdvd hyM₂
  -- (4) trace facts about `y`, and §5 at `y` collapsed
  have htr𝔓y : @Algebra.trace (𝓞 K ⧸ 𝔭) (𝓞 L ⧸ 𝔓) _ _
      (BSD_B4_algebraQuotientOfComapEq h𝔓c) (Ideal.Quotient.mk 𝔓 y) = 1 := by
    rw [hmk𝔓]; exact hw
  have hymk0 : Ideal.Quotient.mk 𝔓 y ≠ 0 := by
    intro h
    have h' := htr𝔓y
    rw [h, map_zero] at h'
    exact h01 h'
  have hyne : y ≠ 0 := fun h => hymk0 (by rw [h]; exact map_zero _)
  have h5y : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt y) = 1 := by
    have h5' := BSD_B4_trace_mod_prime c hc hspan 𝔭 h𝔭0 y
    have hsingle : ∑ 𝔔 ∈ BSD_T1_primesAbove 𝔭, BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔔 y
        = BSD_B4_residueTraceFactor 𝔭 h𝔭0 𝔓 y := by
      refine Finset.sum_eq_single_of_mem 𝔓 h𝔓mem fun 𝔔 h𝔔 hne => ?_
      have hd𝔔 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔
      rw [BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 hd𝔔.2.2 y]
      have hmk0 : Ideal.Quotient.mk 𝔔 y = 0 := by
        refine (Ideal.Quotient.eq_zero_iff_mem).mpr ?_
        exact hpowle (he1 h𝔔) (hy𝔓' 𝔔 h𝔔 hne)
      rw [hmk0, map_zero, mul_zero]
    rw [h5', hsingle, BSD_B4_residueTraceFactor_of_above 𝔭 h𝔭0 h𝔓c y, he,
      Nat.cast_one, htr𝔓y, one_mul]
  -- (5) the divisibility checks: `f a₀ ∣ y * z₀` for `z₀ ∈ 𝔓`
  have hfacfa0 : ∀ {𝔔 : Ideal (𝓞 L)}, 𝔔.IsPrime → 𝔔 ≠ ⊥ →
      𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) ≠ ⊥ →
      factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
        = Ideal.ramificationIdx'
            (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) 𝔔
          * factorization (Ideal.span {a₀}) (𝔔.comap (algebraMap (𝓞 K) (𝓞 L))) :=
    fun h1 h2 h3 => BSD_B4_factorization_map_span_singleton ha₀0 h1 h2 h3
  have hdiv : ∀ z₀ ∈ 𝔓, algebraMap (𝓞 K) (𝓞 L) a₀ ∣ y * z₀ := by
    intro z₀ hz₀
    by_cases hz₀0 : z₀ = 0
    · rw [hz₀0, mul_zero]; exact dvd_zero _
    have hspanyz : Ideal.span {y * z₀} ≠ ⊥ := by
      rw [Ne, Ideal.span_singleton_eq_bot]; exact mul_ne_zero hyne hz₀0
    have hsdvd : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ∣ Ideal.span {y * z₀} := by
      refine BSD_B4_dvd_of_factorization_le hspanfa0 hspanyz fun 𝔔 => ?_
      by_cases h𝔔p : 𝔔.IsPrime ∧ 𝔔 ≠ ⊥
      · obtain ⟨h𝔔, h𝔔0⟩ := h𝔔p
        by_cases h𝔔c : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) = ⊥
        · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
              = 0 := by
            rw [factorization_eq_count]
            refine Multiset.count_eq_zero_of_notMem ?_
            intro hmem
            have hprime : Prime 𝔔 :=
              (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
            have hdvd : 𝔔 ∣ Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} :=
              (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.2
            have hle : Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} ≤ 𝔔 :=
              (Ideal.dvd_iff_le).mp hdvd
            have hmem2 : algebraMap (𝓞 K) (𝓞 L) a₀ ∈ 𝔔 :=
              hle (Ideal.mem_span_singleton_self _)
            have hmem3 : a₀ ∈ 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) := hmem2
            rw [h𝔔c] at hmem3
            exact ha₀0 ((Ideal.mem_bot).mp hmem3)
          rw [hzero]; exact Nat.zero_le _
        · have hval := hfacfa0 h𝔔 h𝔔0 h𝔔c
          have hsplit : factorization (Ideal.span {y * z₀}) 𝔔
              = factorization (Ideal.span {y}) 𝔔
                + factorization (Ideal.span {z₀}) 𝔔 := by
            rw [← Ideal.span_singleton_mul_span_singleton,
              factorization_mul (show Ideal.span {y} ≠ 0 by
                simpa only [Ideal.zero_eq_bot] using
                  (show Ideal.span {y} ≠ ⊥ from by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne))
              (show Ideal.span {z₀} ≠ 0 by
                simpa only [Ideal.zero_eq_bot] using
                  (show Ideal.span {z₀} ≠ ⊥ from by
                    rw [Ne, Ideal.span_singleton_eq_bot]; exact hz₀0)),
              Finsupp.add_apply]
          rw [hsplit]
          by_cases h𝔔𝔓 : 𝔔 = 𝔓
          · subst h𝔔𝔓
            rw [hval, h𝔓c, he, ha₀fac, mul_one]
            have hz1 : 1 ≤ factorization (Ideal.span {z₀}) 𝔔 := by
              have hdvd : 𝔔 ∣ Ideal.span {z₀} := by
                rw [Ideal.dvd_iff_le]
                exact (Ideal.span_singleton_le_iff_mem 𝔔).mpr hz₀
              have h := BSD_B4_factorization_le_of_dvd h𝔓0
                (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hz₀0) hdvd 𝔔
              rwa [BSD_B4_factorization_self h𝔓 h𝔓0] at h
            omega
          · by_cases h𝔔mem : 𝔔 ∈ BSD_T1_primesAbove 𝔭
            · have hd𝔔 := (BSD_T1_mem_primesAbove h𝔭max h𝔭0).mp h𝔔mem
              rw [hval, hd𝔔.2.2, ha₀fac, mul_one]
              have hy1 : Ideal.ramificationIdx' 𝔭 𝔔
                  ≤ factorization (Ideal.span {y}) 𝔔 := by
                have hdvd : 𝔔 ^ (Ideal.ramificationIdx' 𝔭 𝔔)
                    ∣ Ideal.span {y} := by
                  rw [Ideal.dvd_iff_le]
                  exact (Ideal.span_singleton_le_iff_mem _).mpr (hy𝔓' 𝔔 h𝔔mem h𝔔𝔓)
                have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔔0 _)
                  (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne) hdvd 𝔔
                rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔔 h𝔔0,
                  mul_one] at h
              omega
            · by_cases h𝔔Bad : 𝔔 ∈ Bad
              · have hy1 : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
                    ≤ factorization (Ideal.span {y}) 𝔔 := by
                  have hdvd : 𝔔 ^ (factorization
                        (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔)
                      ∣ Ideal.span {y} := by
                    rw [Ideal.dvd_iff_le]
                    exact (Ideal.span_singleton_le_iff_mem _).mpr (hyBad 𝔔 h𝔔Bad)
                  have h := BSD_B4_factorization_le_of_dvd (BSD_B4_pow_ne_bot h𝔔0 _)
                    (by rw [Ne, Ideal.span_singleton_eq_bot]; exact hyne) hdvd 𝔔
                  rwa [BSD_B4_factorization_pow_apply, BSD_B4_factorization_self h𝔔 h𝔔0,
                    mul_one] at h
                omega
              · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
                    = 0 := by
                  rw [factorization_eq_count]
                  refine Multiset.count_eq_zero_of_notMem ?_
                  intro hmem
                  have hmem' : 𝔔 ∈ (UniqueFactorizationMonoid.normalizedFactors
                      (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀})).toFinset := by
                    rwa [Multiset.mem_toFinset]
                  by_cases hcc : 𝔔.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭
                  · exact h𝔔mem ((BSD_T1_mem_primesAbove h𝔭max h𝔭0).mpr
                      ⟨h𝔔, h𝔔0, hcc⟩)
                  · exact h𝔔Bad (Finset.mem_filter.mpr ⟨hmem', hcc⟩)
                rw [hzero]; exact Nat.zero_le _
      · have hzero : factorization (Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀}) 𝔔
            = 0 := by
          rw [factorization_eq_count]
          refine Multiset.count_eq_zero_of_notMem ?_
          intro hmem
          have hprime : Prime 𝔔 :=
            (UniqueFactorizationMonoid.mem_normalizedFactors_iff hspanfa0').mp hmem |>.1
          exact h𝔔p ⟨Ideal.isPrime_of_prime hprime, fun hbot => by
            rw [hbot] at hprime; exact hprime.ne_zero rfl⟩
        rw [hzero]; exact Nat.zero_le _
    have hle : Ideal.span {y * z₀} ≤ Ideal.span {algebraMap (𝓞 K) (𝓞 L) a₀} :=
      (Ideal.dvd_iff_le).mp hsdvd
    exact (Ideal.mem_span_singleton).mp (hle (Ideal.mem_span_singleton_self _))
  -- (6) `x ∈ 𝔓 ⁻¹`
  set x : L := (algebraMap (𝓞 K) L a₀)⁻¹ * algebraMap (𝓞 L) L y with hx
  have ha₀L : algebraMap (𝓞 K) L a₀ ≠ 0 := by
    intro h
    have h1 : algebraMap K L (algebraMap (𝓞 K) K a₀) = 0 := by
      rw [← IsScalarTower.algebraMap_apply (𝓞 K) K L]; exact h
    have h2 : algebraMap (𝓞 K) K a₀ = 0 :=
      (RingHom.injective (algebraMap K L)) (h1.trans (map_zero _).symm)
    exact ha₀0 ((IsFractionRing.injective (𝓞 K) K) (h2.trans (map_zero _).symm))
  have h𝔓frac0 : (𝔓 : FractionalIdeal (𝓞 L)⁰ L) ≠ 0 :=
    (FractionalIdeal.coeIdeal_ne_zero' le_rfl).mpr h𝔓0
  have hxmem : x ∈ ((𝔓 : FractionalIdeal (𝓞 L)⁰ L))⁻¹ := by
    rw [FractionalIdeal.mem_inv_iff h𝔓frac0]
    intro z hz
    obtain ⟨z₀, hz₀, rfl⟩ := (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mp hz
    by_cases hz₀0 : z₀ = 0
    · rw [hz₀0, map_zero, mul_zero]
      exact (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mpr ⟨0, trivial, map_zero _⟩
    obtain ⟨w₀, hw₀⟩ := hdiv z₀ hz₀
    refine (FractionalIdeal.mem_coeIdeal (𝓞 L)⁰).mpr ⟨w₀, trivial, ?_⟩
    have h1 : algebraMap (𝓞 L) L (y * z₀)
        = algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀ := by
      rw [hw₀]
      calc algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a₀ * w₀)
          = algebraMap (𝓞 L) L (algebraMap (𝓞 K) (𝓞 L) a₀)
              * algebraMap (𝓞 L) L w₀ :=
            map_mul _ _ _
        _ = algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀ := by
            rw [IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L, mul_comm]
    calc algebraMap (𝓞 L) L w₀
        = (algebraMap (𝓞 K) L a₀)⁻¹
            * (algebraMap (𝓞 L) L w₀ * algebraMap (𝓞 K) L a₀) := by
          rw [mul_comm (algebraMap (𝓞 L) L w₀) (algebraMap (𝓞 K) L a₀), ← mul_assoc,
            inv_mul_cancel₀ ha₀L, one_mul]
      _ = x * algebraMap (𝓞 L) L z₀ := by
          rw [hx, ← h1, map_mul, mul_assoc]
  -- (7) the trace of `x` lies in `1`, forcing `traceInt y ∈ 𝔭`: contradiction
  have htrace1 : (Algebra.trace K L) x ∈ (1 : Submodule (𝓞 K) K) := by
    have hmap := (differentialIdeal_le_iff (A := 𝓞 K) (K := K) (L := L)
      (B := 𝓞 L) (I := 𝔓) h𝔓0).mp hdle
    have hxmem' : x ∈ (Submodule.restrictScalars (𝓞 K)
        (((𝔓 : FractionalIdeal (𝓞 L)⁰ L)⁻¹ : FractionalIdeal (𝓞 L)⁰ L) :
          Submodule (𝓞 L) L)) := hxmem
    have h2 := hmap (Submodule.mem_map_of_mem hxmem')
    exact h2
  obtain ⟨t, ht⟩ := by
    have h := htrace1
    rw [Submodule.one_eq_range] at h
    exact h
  have htracey : (Algebra.trace K L) (algebraMap (𝓞 L) L y)
      = algebraMap (𝓞 K) K (BSD_B4_traceInt y) := (BSD_B4_traceInt_coe y).symm
  have htracex : (Algebra.trace K L) x
      = (algebraMap (𝓞 K) K a₀)⁻¹ * algebraMap (𝓞 K) K (BSD_B4_traceInt y) := by
    have e1 : x = (algebraMap (𝓞 K) K a₀)⁻¹ • algebraMap (𝓞 L) L y := by
      rw [hx, Algebra.smul_def, map_inv₀,
        ← IsScalarTower.algebraMap_apply (𝓞 K) K L]
    rw [e1, map_smul, smul_eq_mul, htracey]
  have ht' : algebraMap (𝓞 K) K t = (Algebra.trace K L) x := ht
  rw [htracex] at ht'
  have hti : BSD_B4_traceInt y = a₀ * t := by
    apply (IsFractionRing.injective (𝓞 K) K)
    rw [map_mul (algebraMap (𝓞 K) K) a₀ t]
    calc algebraMap (𝓞 K) K (BSD_B4_traceInt y)
        = algebraMap (𝓞 K) K a₀ * ((algebraMap (𝓞 K) K a₀)⁻¹
            * algebraMap (𝓞 K) K (BSD_B4_traceInt y)) := by
          rw [← mul_assoc, mul_inv_cancel₀ (fun hh => ha₀0
            ((IsFractionRing.injective (𝓞 K) K) (hh.trans (map_zero _).symm))), one_mul]
      _ = algebraMap (𝓞 K) K a₀ * algebraMap (𝓞 K) K t := by rw [← ht']
  have hmem𝔭 : BSD_B4_traceInt y ∈ 𝔭 :=
    hti ▸ Ideal.mul_mem_right t 𝔭 ha₀mem
  have hmk0 : Ideal.Quotient.mk 𝔭 (BSD_B4_traceInt y) = 0 :=
    (Ideal.Quotient.eq_zero_iff_mem).mpr hmem𝔭
  exact h01 (hmk0.symm.trans h5y)

/-- **B4 §8.3 — the unramified case, factorisation form
(B5's consumption form).** If `ramificationIdx 𝔭 𝔓 = 1`
then the factorisation exponent of the different at
`𝔓` is `0`: a nonzero exponent would put the different
inside `𝔓` (§2's `BSD_B4_le_of_factorization_ne_zero`),
against §8.2. -/
theorem BSD_B4_factorization_different_eq_zero_of_ramificationIdx_eq_one
    (c : Module.Basis κ K L) (hc : ∀ i, IsIntegral (𝓞 K) (c i))
    (hspan : Submodule.span (𝓞 K) (Set.range ⇑c) =
      (1 : Submodule (𝓞 L) L).restrictScalars (𝓞 K))
    (𝔭 : Ideal (𝓞 K)) [𝔭.IsMaximal] (h𝔭0 : 𝔭 ≠ ⊥)
    {𝔓 : Ideal (𝓞 L)} (h𝔓 : 𝔓.IsPrime) (h𝔓0 : 𝔓 ≠ ⊥)
    (h𝔓c : 𝔓.comap (algebraMap (𝓞 K) (𝓞 L)) = 𝔭)
    (he : Ideal.ramificationIdx' 𝔭 𝔓 = 1) :
    factorization (differentIdeal (𝓞 K) (𝓞 L)) 𝔓 = 0 := by
  by_contra hne
  have hdiff0 : differentIdeal (𝓞 K) (𝓞 L) ≠ ⊥ := by
    intro h
    rw [h, ← Ideal.zero_eq_bot, factorization_zero] at hne
    exact hne (Finsupp.zero_apply)
  exact BSD_B4_not_le_different_of_ramificationIdx_eq_one c hc hspan 𝔭 h𝔭0
    h𝔓 h𝔓0 h𝔓c he (BSD_B4_le_of_factorization_ne_zero hdiff0 hne)


end Towers.BSD
