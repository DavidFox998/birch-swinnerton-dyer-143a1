/-
# Stage 3, pipe part W4 — the local condition at good `v ∤ 3` is unramified

The attack on wall **W4 = W-S3-6-4** (S3-6's finiteness reduction for
`SelPlaces`): at a prime `𝔭` of `↥AbarSub` above a prime of `𝓞 K43`
of good reduction for `143a1` with residue characteristic `≠ 3`, a
class whose localization at the decomposition field lies in the local
Kummer image `H¹_f` has vanishing restriction to the inertia subgroup.

Layers (see `PART-REPORT.md` in `pipe/w4/` for the full record):

* §1 **Statement-shaping.** The inertia subgroup `inertiaSubgroupGen 𝔭`
  (S3-6) is the fixing data of a maximal unramified-at-`𝔭` subextension:
  `unramField 𝔭 := fixedField (inertiaSubgroupGen 𝔭)`, with the basic
  Galois-insertion lemmas.

* §2 **The formal half.** The local-to-general-subgroup restriction
  transport (`resSubGenSub`) generalizing S3-5's `resSub` pattern,
  its composition law with `resSub` (the pin's
  `ContinuousCohomology.map_comp`), and the vanishing of a restricted
  Kummer class whose preimage is fixed by the subgroup. Conclusion:
  W4 holds under the single named hypothesis `DivisionInUnram 𝔭` —
  every `E(decompField 𝔭)`-point's `3`-division can be performed
  inside `E(unramField 𝔭)` (wall **W-S3-6-4B**, the étale/Néron
  input): the descended preimage is then fixed by inertia, so the
  restricted cocycle is identically zero.

* §3 **The arithmetic core.** Inertia at a good prime `𝔭 ∤ 3·11·13`
  acts trivially on `E[3]`: `inertiaSubgroupGen 𝔭 ≤ E3ActionKernel`,
  hence `E3Field ≤ unramField 𝔭`. Proof by the `3`-division
  polynomial: `u_T = 3·x_T` is a root of the monic
  `U(u) = u⁴ − 4u³ − 18u² − 189u + 162 ∈ ℤ[u]` (that is `27·Ψ₃(u/3)`);
  if inertia moved `u_T` or flipped `y_T`, the derivative value
  `U′(u_T)` would lie in `𝔭`, and the Bézout identity
  `A₁·U + B₁·U′ = 150579 = 3⁴·11·13²` (kernel-checked below as an
  evaluated identity) contradicts `3, 11, 13 ∉ 𝔭`.

* §4 **Assembly.** Modulo `DivisionInUnram` at the good primes,
  `SelPlaces ≤ H1Restricted badPrimes` with
  `badPrimes = normalizedFactors (span {429})`, `429 = 3·11·13`; with W5's
  finiteness of the restricted-ramification group this is exactly the
  input S3-6's `finite_SelPlaces_of` consumes.

House standard: kernel-checked only (no `native_decide`), trio-only
axioms, zero sorry. Scratch only — no push.
-/

import Towers.BSD.BSD_Stage3_S3_8

namespace Towers.BSD

open WeierstrassCurve CategoryTheory Limits Polynomial

noncomputable section

/-! ## §1 Statement-shaping: the unramified field at `𝔭` -/

/-- The maximal unramified-at-`𝔭` subextension of `Kbar/K43`, in tree
vocabulary: the fixed field of S3-6's inertia subgroup. A point of
`E(unramField 𝔭)` is a point whose coordinates are fixed by every
element acting trivially modulo `𝔭` on integral elements. -/
def unramField (𝔭 : Ideal ↥AbarSub) : IntermediateField K43 Kbar :=
  IntermediateField.fixedField (inertiaSubgroupGen 𝔭)

theorem mem_unramField {𝔭 : Ideal ↥AbarSub} {x : Kbar} :
    x ∈ unramField 𝔭 ↔ ∀ σ ∈ inertiaSubgroupGen 𝔭, galEquiv σ x = x :=
  IntermediateField.mem_fixedField_iff (inertiaSubgroupGen 𝔭) x

/-- The decomposition field sits inside the unramified field:
inertia is contained in the decomposition subgroup. -/
theorem decompField_le_unramField (𝔭 : Ideal ↥AbarSub) :
    decompField 𝔭 ≤ unramField 𝔭 := by
  intro z hz
  rw [mem_decompField] at hz
  rw [mem_unramField]
  intro σ hσ
  exact hz σ (inertiaSubgroupGen_le_decompSubgroup 𝔭 hσ)

/-- The Galois-insertion for the unramified field: inertia is
contained in the fixing subgroup of its own fixed field (the closure
statement `galSubgroup (unramField 𝔭) = inertiaSubgroupGen 𝔭` is the
usual closure caveat and is not needed here). -/
theorem inertiaSubgroupGen_le_galSubgroup_unramField (𝔭 : Ideal ↥AbarSub) :
    inertiaSubgroupGen 𝔭 ≤ galSubgroup (unramField 𝔭) := by
  intro σ hσ
  show galEquiv σ ∈ (unramField 𝔭).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  exact (mem_unramField.mp hz) σ hσ

/-- The fixing subgroup of the unramified field is contained in the
fixing subgroup of the decomposition field (antitonicity along
`decompField 𝔭 ≤ unramField 𝔭`). -/
theorem galSubgroup_unramField_le_galSubgroup_decompField (𝔭 : Ideal ↥AbarSub) :
    galSubgroup (unramField 𝔭) ≤ galSubgroup (decompField 𝔭) := by
  intro σ hσ
  show galEquiv σ ∈ (decompField 𝔭).fixingSubgroup
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have hz2 : z ∈ unramField 𝔭 := decompField_le_unramField 𝔭 hz
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ z hz2

/-! ## §2 The formal half: subgroup transports and the reduction to
`DivisionInUnram`

S3-5 built restriction along `G_K → Gal(Kbar/M)` (`resSub`) and its
Kummer compatibility. W4 needs restriction from a local group
`Gal(Kbar/M)` to a general subgroup `H ≤ Gal(Kbar/M)` (inertia inside
the decomposition group). This section generalizes S3-5's pattern
verbatim: the same `natIsoSc'` naturality, the same `τ₂` value
computation (definitional, since the Kummer cochain's values depend
only on the coercions to `G_K`). -/

/-- The inclusion of a general subgroup `H ≤ G_K` into a fixing
subgroup, as a continuous monoid homomorphism (S3-6's `inclGen`
factored through a field). -/
def inclSubGen (H : Subgroup (Field.absoluteGaloisGroup K43))
    (M : IntermediateField K43 Kbar) (h : H ≤ galSubgroup M) :
    ↥H →ₜ* ↥(galSubgroup M) where
  toFun σ := ⟨σ.1, h σ.2⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  continuous_toFun := continuous_subtype_val.subtype_mk _

/-- The `sc' 0 1 2` morphism induced by restriction along
`inclSubGen` (S3-5's `psiM`, with a general subgroup in place of the
ambient group). -/
noncomputable def psiGen (M : IntermediateField K43 Kbar)
    (H : Subgroup (Field.absoluteGaloisGroup K43)) (hH : H ≤ galSubgroup M) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2) ⟶
      ((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc' 0 1 2) :=
  (HomologicalComplex.shortComplexFunctor' (TopModuleCat ℤ) (ComplexShape.up ℕ)
    0 1 2).map
    (ContinuousCohomology.cochainsMap (inclSubGen H M hH) (𝟙 (E3TopRepSubGen H)))

/-- The `sc 1` morphism induced by restriction along `inclSubGen`. -/
noncomputable def thetaGen (M : IntermediateField K43 Kbar)
    (H : Subgroup (Field.absoluteGaloisGroup K43)) (hH : H ≤ galSubgroup M) :
    ((TopRep.homogeneousCochains (E3TopRepSub M)).sc 1) ⟶
      ((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc 1) :=
  (HomologicalComplex.shortComplexFunctor (TopModuleCat ℤ) (ComplexShape.up ℕ)
    1).map
    (ContinuousCohomology.cochainsMap (inclSubGen H M hH) (𝟙 (E3TopRepSubGen H)))

/-- The `sc`-to-`sc'` transport for the general-subgroup
representation (S3-5's `kummerIsoSc_sub'`, generic in the
representation). -/
noncomputable def kummerIsoSc_subGen' (H : Subgroup (Field.absoluteGaloisGroup K43)) :
    ((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc 1) ≅
      ((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc' 0 1 2) :=
  (TopRep.homogeneousCochains (E3TopRepSubGen H)).isoSc' 0 1 2
    (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
    (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))

/-- The transport of a general-subgroup `sc' 0 1 2` homology class
to continuous cohomology (S3-5's `kummerTransportSub`, generic in the
representation). -/
noncomputable def kummerTransportSubGen (H : Subgroup (Field.absoluteGaloisGroup K43)) :
    ↥(((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc' 0 1 2).homology) →+
      ↥(continuousCohomology 1 (E3TopRepSubGen H)) where
  toFun := (ShortComplex.homologyMap (kummerIsoSc_subGen' H).inv)
  map_zero' := map_zero _
  map_add' := fun x y => map_add _ x y

/-- The restriction map from a local cohomology group to a general
subgroup's cohomology group. -/
noncomputable def resSubGenSub (H : Subgroup (Field.absoluteGaloisGroup K43))
    (M : IntermediateField K43 Kbar) (h : H ≤ galSubgroup M) :
    ↥(continuousCohomology 1 (E3TopRepSub M)) →+
      ↥(continuousCohomology 1 (E3TopRepSubGen H)) :=
  (ContinuousCohomology.map (inclSubGen H M h) (𝟙 _) 1).hom.toAddMonoidHom

/-- Restriction to a general subgroup commutes with the `sc`/`sc'`
transports (naturality of the pin's `natIsoSc'` at the subgroup
restriction cochain map). The `cochainsMap` application below pins
its implicit representations `(X := E3TopRepSub M)`,
`(Y := E3TopRepSubGen H)`: unpinned, the elaborator must solve
`res (inclSubGen H M hH) ?X ≡ E3TopRepSubGen H` for a metavariable
under a projection, and the `isDefEq` check explodes (probes
`probe12`/`probe15` in `pipe/w4/` time out; pinned, `probe17`
elaborates in seconds). -/
theorem resSubGenSub_kummerTransport (M : IntermediateField K43 Kbar)
    (H : Subgroup (Field.absoluteGaloisGroup K43)) (hH : H ≤ galSubgroup M)
    (x : ↥(((TopRep.homogeneousCochains (E3TopRepSub M)).sc' 0 1 2).homology)) :
    resSubGenSub H M hH (kummerTransportSub M x) =
      kummerTransportSubGen H (ShortComplex.homologyMap (psiGen M H hH) x) := by
  have hnat : (thetaGen M H hH) ≫ (kummerIsoSc_subGen' H).hom =
      (kummerIsoSc_sub' M).hom ≫ (psiGen M H hH) :=
    (HomologicalComplex.natIsoSc' (TopModuleCat ℤ) (ComplexShape.up ℕ) 0 1 2
      (ComplexShape.prev_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 0 1 rfl))
      (ComplexShape.next_eq' (ComplexShape.up ℕ) (ComplexShape.up_mk 1 2 rfl))).hom.naturality
        (ContinuousCohomology.cochainsMap (X := E3TopRepSub M) (Y := E3TopRepSubGen H)
          (inclSubGen H M hH) (𝟙 (E3TopRepSubGen H)))
  have key : (kummerIsoSc_sub' M).inv ≫ (thetaGen M H hH) =
      (psiGen M H hH) ≫ (kummerIsoSc_subGen' H).inv := by
    rw [Iso.inv_comp_eq, ← CategoryTheory.Category.assoc, ← hnat,
      CategoryTheory.Category.assoc, Iso.hom_inv_id, CategoryTheory.Category.comp_id]
  have e1 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (kummerIsoSc_sub' M).inv (thetaGen M H hH)) x
  have e2 := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyMap_comp (psiGen M H hH) (kummerIsoSc_subGen' H).inv) x
  rw [key] at e1
  rw [CategoryTheory.ConcreteCategory.comp_apply] at e1 e2
  show (ShortComplex.homologyMap (thetaGen M H hH))
      ((ShortComplex.homologyMap (kummerIsoSc_sub' M).inv) x) =
    (ShortComplex.homologyMap (kummerIsoSc_subGen' H).inv)
      ((ShortComplex.homologyMap (psiGen M H hH)) x)
  exact e1.symm.trans e2

/-- The `τ₂`-component of the subgroup restriction morphism sends
the local Kummer cocycle to the cocycle with the same formula over
the subgroup: the value computation is definitional. -/
theorem psiGen_tau₂_kummerCochain_apply (M : IntermediateField K43 Kbar)
    (H : Subgroup (Field.absoluteGaloisGroup K43)) (hH : H ≤ galSubgroup M)
    (P : E143MPoints M) (Q : E143KbarPoints) (hQ : 3 • Q = iotaM M P)
    (x y : ↥H) :
    (((psiGen M H hH).τ₂ (kummerCochain_sub M P Q hQ)).1 x y : ↥E3) =
      kummerCochainFun_sub M P Q hQ ⟨x.1, hH x.2⟩ ⟨y.1, hH y.2⟩ := rfl

/-- **Vanishing of a restricted Kummer class at a fixing subgroup**:
if the chosen `3`-division preimage `Q` of `P` is fixed by every
element of `H`, the local Kummer class of `P` restricts to `0` in
`H¹(H, E[3])` — the restricted cocycle is identically zero. -/
theorem resSubGenSub_kummerDeltaSub_eq_zero_of_fixed
    (M : IntermediateField K43 Kbar)
    (H : Subgroup (Field.absoluteGaloisGroup K43)) (hH : H ≤ galSubgroup M)
    (P : E143MPoints M) (Q : E143KbarPoints) (hQ : 3 • Q = iotaM M P)
    (hfix : ∀ σ : ↥H, σ.1 • Q = Q) :
    resSubGenSub H M hH (kummerDeltaSub M P) = 0 := by
  rw [kummerDeltaSub_eq M P Q hQ, resSubGenSub_kummerTransport]
  have hcyc : ShortComplex.cyclesMap (psiGen M H hH)
      (kummerCycle_sub' M P Q hQ) = 0 := by
    apply cycles_ext
    have h1 := CategoryTheory.ConcreteCategory.congr_hom
      (ShortComplex.cyclesMap_i (psiGen M H hH)) (kummerCycle_sub' M P Q hQ)
    rw [CategoryTheory.ConcreteCategory.comp_apply,
      CategoryTheory.ConcreteCategory.comp_apply, kummerCycle_sub'_iCycles] at h1
    rw [h1]
    show (psiGen M H hH).τ₂ (kummerCochain_sub M P Q hQ) =
      ((TopRep.homogeneousCochains (E3TopRepSubGen H)).sc' 0 1 2).iCycles 0
    rw [map_zero]
    apply Subtype.ext
    ext x y
    show (((psiGen M H hH).τ₂ (kummerCochain_sub M P Q hQ)).1 x y : ↥E3) = 0
    rw [psiGen_tau₂_kummerCochain_apply]
    apply Subtype.ext
    rw [kummerCochainFun_sub_apply]
    show y.1 • Q - x.1 • Q = 0
    rw [hfix y, hfix x, sub_self]
  have hn := CategoryTheory.ConcreteCategory.congr_hom
    (ShortComplex.homologyπ_naturality (psiGen M H hH)) (kummerCycle_sub' M P Q hQ)
  rw [CategoryTheory.ConcreteCategory.comp_apply] at hn
  rw [hn, CategoryTheory.ConcreteCategory.comp_apply, hcyc, map_zero, map_zero]

/-- **Composition law, global → local → subgroup**: S3-6's
`resSubGen` factors through S3-5's `resSub`. This is the pin's
`ContinuousCohomology.map_comp` at the tree's inclusions, applied to
an element. It is proved concretely, not through a generic
composition lemma: the generic statement (abstract groups and
representations, the two sides living in different
`continuousCohomology` types) makes the elaborator unfold
`continuousCohomology` in an `isDefEq` check and explode (probes
`probe18` in `pipe/w4/`); here every type is syntactically fixed and
the bridges between the composite-inclusion form and `inclGen` are
`rfl` (probes `probe21`, `probe24`). -/
theorem resSubGen_eq_resSubGenSub_resSub
    (H : Subgroup (Field.absoluteGaloisGroup K43))
    (M : IntermediateField K43 Kbar) (h : H ≤ galSubgroup M)
    (c : ↥(continuousCohomology 1 E3TopRep)) :
    resSubGen H c = resSubGenSub H M h (resSub M c) := by
  have hcat := ContinuousCohomology.map_comp (X := E3TopRep) (Y := E3TopRepSub M)
    (Z := E3TopRepSubGen H) (subIncl M) (inclSubGen H M h) (𝟙 (E3TopRepSub M))
    (𝟙 (E3TopRepSubGen H)) 1
  have happ := CategoryTheory.ConcreteCategory.congr_hom hcat c
  rw [CategoryTheory.ConcreteCategory.comp_apply] at happ
  have happ' : (ContinuousCohomology.map ((subIncl M).comp (inclSubGen H M h))
        ((TopRep.resFunctor (inclSubGen H M h : ↥H →* ↥(galSubgroup M))).map
            (𝟙 (E3TopRepSub M)) ≫ 𝟙 (E3TopRepSubGen H)) 1).hom.toAddMonoidHom c
      = (ContinuousCohomology.map (inclSubGen H M h) (𝟙 (E3TopRepSubGen H)) 1).hom.toAddMonoidHom
          ((ContinuousCohomology.map (subIncl M) (𝟙 (E3TopRepSub M)) 1).hom.toAddMonoidHom c) :=
    happ
  calc resSubGen H c
      = (ContinuousCohomology.map ((subIncl M).comp (inclSubGen H M h))
          ((TopRep.resFunctor (inclSubGen H M h : ↥H →* ↥(galSubgroup M))).map
              (𝟙 (E3TopRepSub M)) ≫ 𝟙 (E3TopRepSubGen H)) 1).hom.toAddMonoidHom c := rfl
    _ = (ContinuousCohomology.map (inclSubGen H M h) (𝟙 (E3TopRepSubGen H)) 1).hom.toAddMonoidHom
          ((ContinuousCohomology.map (subIncl M) (𝟙 (E3TopRepSub M)) 1).hom.toAddMonoidHom c) :=
        happ'
    _ = resSubGenSub H M h (resSub M c) := rfl

/-- **The wall, at statement precision (W-S3-6-4B)**: `3`-division
inside the unramified closure. Every `E(decompField 𝔭)`-point has a
`3`-division point already in `E(unramField 𝔭)` (the descended point
is `3 • R` for an unramified-field point `R`). Classically this is
the étale-`[3]`/Néron-model input: `[3]` is étale on the Néron model
in residue characteristic `≠ 3`, so division points over the
decomposition field can be chosen unramified. The elementary
x-coordinate form of this statement is *false* as a polynomial
argument exactly at the points reducing into `Ẽ[2] ∪ {O}` (the
x-projection of `[3]` ramifies there); see `PART-REPORT.md`. -/
def DivisionInUnram (𝔭 : Ideal ↥AbarSub) : Prop :=
  ∀ P : E143MPoints (decompField 𝔭),
    ∃ R : E143MPoints (unramField 𝔭),
      iotaM (unramField 𝔭) (3 • R) = iotaM (decompField 𝔭) P

/-- **W4, conditional form (the formal half)**: if `3`-division at
`𝔭` can be performed inside the unramified closure, then every
global class whose localization at `𝔭` satisfies the local condition
is unramified at `𝔭` — its restriction to inertia vanishes. -/
theorem w4_of_divisionInUnram (𝔭 : Ideal ↥AbarSub) (hB : DivisionInUnram 𝔭)
    (c : ↥(continuousCohomology 1 E3TopRep))
    (hc : resSub (decompField 𝔭) c ∈ H1fSub (decompField 𝔭)) :
    resSubGen (inertiaSubgroupGen 𝔭) c = 0 := by
  obtain ⟨P, hP⟩ := (mem_H1fSub (decompField 𝔭)).mp hc
  obtain ⟨R, hR⟩ := hB P
  have step1 : resSubGen (inertiaSubgroupGen 𝔭) c =
      resSubGenSub (inertiaSubgroupGen 𝔭) (decompField 𝔭)
        (le_trans (inertiaSubgroupGen_le_decompSubgroup 𝔭)
          (decompSubgroup_le_galSubgroup_decompField 𝔭)) (resSub (decompField 𝔭) c) :=
    resSubGen_eq_resSubGenSub_resSub _ _ _ _
  rw [step1, ← hP]
  apply resSubGenSub_kummerDeltaSub_eq_zero_of_fixed (decompField 𝔭)
    (inertiaSubgroupGen 𝔭) _ P (iotaM (unramField 𝔭) R)
  · rw [← hR, map_nsmul]
  · intro σ
    have hσmem : σ.1 ∈ galSubgroup (unramField 𝔭) :=
      inertiaSubgroupGen_le_galSubgroup_unramField 𝔭 σ.2
    rw [galAct_smul]
    exact galAct_iotaM (unramField 𝔭) ⟨σ.1, hσmem⟩ R

/-! ## §3 The arithmetic core: inertia at good `𝔭 ∤ 3` acts trivially
on `E[3]`

The `3`-division polynomial of the model `[0,−1,1,−1,−2]` is
`Ψ₃(x) = 3x⁴ − 4x³ − 6x² − 21x + 6` (S3-1's `psi3_eval`), not monic.
Substituting `u = 3x` gives the monic polynomial
`U(u) = 27·Ψ₃(u/3) = u⁴ − 4u³ − 18u² − 189u + 162 ∈ ℤ[u]`, so
`u_T = 3·x_T` is integral for every `3`-torsion point `T`. Its
derivative is `U′(u) = 4u³ − 12u² − 36u − 189`, and the Bézout
identity `A₁·U + B₁·U′ = 150579 = 3⁴·11·13²` (computed with sympy,
banked in `pipe/w4/w4_compute.py`; consumed here only as a
kernel-checked evaluated identity) says: at an integral root `u_T`,
`U′(u_T) ∈ 𝔭` forces `3 ∈ 𝔭`, `11 ∈ 𝔭` or `13 ∈ 𝔭`.

So it suffices to show `U′(u_T) ∈ 𝔭` whenever `σ ∈ inertia` moves
`T`. Two cases. If `σ(u_T) ≠ u_T`, then `σ(u_T)` is another integral
root of `U`, the factor `u_T − σ(u_T)` of `U′(u_T) = ∏_{s ≠ u_T}(u_T − s)`
(the root-factorization over `↥AbarSub`) lies in `𝔭` by the very
definition of the inertia subgroup, and hence so does the product.
If `σ(u_T) = u_T` but `σ(y_T) ≠ y_T`, then `σ(y_T) = −y_T − 1` (the
two roots of `Y² + Y = x_T³ − x_T² − x_T − 2`), and with
`s_T = 9·y_T` (integral: it satisfies `s² + 9s = 3·H(u_T)` for
`H(u) = u³ − 3u² − 9u − 54`, and integrality is transitive) the
identity `(2s_T + 9)² = 3·U′(u_T)` — using `4H + 27 = U′` — gives
`3·U′(u_T) ∈ 𝔭` from `σ(s_T) − s_T = −2s_T − 9 ∈ 𝔭`, and `3 ∉ 𝔭`
finishes. -/

/-- `U(u) = u⁴ − 4u³ − 18u² − 189u + 162 = 27·Ψ₃(u/3)`, monic over
`ℤ`: the integrality polynomial for `u_T = 3·x_T`. -/
def UPolyZ : ℤ[X] := X ^ 4 - C 4 * X ^ 3 - C 18 * X ^ 2 - C 189 * X + C 162

/-- `U′(u) = 4u³ − 12u² − 36u − 189`. -/
def DPolyZ : ℤ[X] := C 4 * X ^ 3 - C 12 * X ^ 2 - C 36 * X - C 189

/-- The Bézout cofactor `A₁(u) = −16u² + 32u + 240`. -/
def APolyZ : ℤ[X] := - C 16 * X ^ 2 + C 32 * X + C 240

/-- The Bézout cofactor `B₁(u) = 4u³ − 12u² − 100u − 591`. -/
def BPolyZ : ℤ[X] := C 4 * X ^ 3 - C 12 * X ^ 2 - C 100 * X - C 591

/-- `H(u) = u³ − 3u² − 9u − 54`, characterized by
`(9y)² + 9(9y) = 3·H(3x)` on the curve and by `4·H(u) + 27 = U′(u)`. -/
def HPolyZ : ℤ[X] := X ^ 3 - C 3 * X ^ 2 - C 9 * X - C 54

theorem UPolyZ_eval {S : Type*} [CommRing S] (z : S) :
    (UPolyZ.map (algebraMap ℤ S)).eval z =
      z ^ 4 - 4 * z ^ 3 - 18 * z ^ 2 - 189 * z + 162 := by
  simp [UPolyZ]

theorem DPolyZ_eval {S : Type*} [CommRing S] (z : S) :
    (DPolyZ.map (algebraMap ℤ S)).eval z =
      4 * z ^ 3 - 12 * z ^ 2 - 36 * z - 189 := by
  simp [DPolyZ]

theorem APolyZ_eval {S : Type*} [CommRing S] (z : S) :
    (APolyZ.map (algebraMap ℤ S)).eval z = -16 * z ^ 2 + 32 * z + 240 := by
  simp [APolyZ]

theorem BPolyZ_eval {S : Type*} [CommRing S] (z : S) :
    (BPolyZ.map (algebraMap ℤ S)).eval z =
      4 * z ^ 3 - 12 * z ^ 2 - 100 * z - 591 := by
  simp [BPolyZ]

theorem HPolyZ_eval {S : Type*} [CommRing S] (z : S) :
    (HPolyZ.map (algebraMap ℤ S)).eval z = z ^ 3 - 3 * z ^ 2 - 9 * z - 54 := by
  simp [HPolyZ]

/-- The derivative of `U`, as a polynomial identity over `ℤ`
(coefficient computation; `ring` does not combine `C`-numerals in
`ℤ[X]` at this pin). -/
theorem UPolyZ_derivative : UPolyZ.derivative = DPolyZ := by
  have hdegU : UPolyZ.natDegree ≤ 4 := by unfold UPolyZ; compute_degree!
  have hdegD : DPolyZ.natDegree ≤ 3 := by unfold DPolyZ; compute_degree!
  ext n
  rw [coeff_derivative]
  by_cases hn : n < 4
  · interval_cases n <;> simp [UPolyZ, DPolyZ, coeff_X, coeff_X_pow]
  · have h1 : UPolyZ.coeff (n + 1) = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegU (by omega))
    have h2 : DPolyZ.coeff n = 0 :=
      coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegD (by omega))
    rw [h1, h2, zero_mul]

theorem UDeriv_eval {S : Type*} [CommRing S] (z : S) :
    ((UPolyZ.derivative).map (algebraMap ℤ S)).eval z =
      4 * z ^ 3 - 12 * z ^ 2 - 36 * z - 189 := by
  rw [UPolyZ_derivative]
  exact DPolyZ_eval z

/-- **The Bézout identity, evaluated**: `A₁(z)·U(z) + B₁(z)·U′(z)
= 150579 = 3⁴·11·13²` in every commutative ring. This is the only
form in which the sympy computation is consumed. -/
theorem bezout_eval_U {S : Type*} [CommRing S] (z : S) :
    (APolyZ.map (algebraMap ℤ S)).eval z * (UPolyZ.map (algebraMap ℤ S)).eval z
      + (BPolyZ.map (algebraMap ℤ S)).eval z
        * ((UPolyZ.derivative).map (algebraMap ℤ S)).eval z = 150579 := by
  rw [APolyZ_eval, UPolyZ_eval, BPolyZ_eval, UDeriv_eval]
  ring

/-- The `U` evaluation identity at `Kbar` (concrete form, for
rewriting: the generic form's `algebraMap ℤ Kbar` instance does not
match the goal's at rewrite transparency). -/
theorem UPolyZ_eval_Kbar (z : Kbar) :
    (UPolyZ.map (algebraMap ℤ Kbar)).eval z =
      z ^ 4 - 4 * z ^ 3 - 18 * z ^ 2 - 189 * z + 162 :=
  UPolyZ_eval z

/-- The derivative evaluation identity at `Kbar` (concrete form). -/
theorem UDeriv_eval_Kbar (z : Kbar) :
    ((UPolyZ.derivative).map (algebraMap ℤ Kbar)).eval z =
      4 * z ^ 3 - 12 * z ^ 2 - 36 * z - 189 :=
  UDeriv_eval z

/-- The `H` evaluation identity at `Kbar` (concrete form). -/
theorem HPolyZ_eval_Kbar (z : Kbar) :
    (HPolyZ.map (algebraMap ℤ Kbar)).eval z =
      z ^ 3 - 3 * z ^ 2 - 9 * z - 54 :=
  HPolyZ_eval z

/-- The Bézout identity at `↥AbarSub` (concrete form). -/
theorem bezout_eval_AbarSub (z : ↥AbarSub) :
    (APolyZ.map (algebraMap ℤ ↥AbarSub)).eval z
      * (UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval z
      + (BPolyZ.map (algebraMap ℤ ↥AbarSub)).eval z
        * ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval z = 150579 :=
  bezout_eval_U z

theorem UPolyZ_monic : UPolyZ.Monic := by
  have h1 : UPolyZ = X ^ 4 + (-(C 4 * X ^ 3) - C 18 * X ^ 2 - C 189 * X + C 162) := by
    rw [UPolyZ]; ring
  rw [h1]
  apply Monic.add_of_left (monic_X_pow 4)
  compute_degree!

/-- Evaluation of a `ℤ`-polynomial at an integral element commutes
with the coercion `↥AbarSub → Kbar`. -/
theorem eval_AbarSub_coe (p : ℤ[X]) (a : ↥AbarSub) :
    (((p.map (algebraMap ℤ ↥AbarSub)).eval a : ↥AbarSub) : Kbar) =
      (p.map (algebraMap ℤ Kbar)).eval (a : Kbar) := by
  have hcoe : ∀ b : ↥AbarSub, (algebraMap ↥AbarSub Kbar) b
      = ((b : ↥AbarSub) : Kbar) := fun b => rfl
  have hcompA : (algebraMap ↥AbarSub Kbar).comp (algebraMap ℤ ↥AbarSub)
      = algebraMap ℤ Kbar := by
    ext n
    simp
  have step1 : (p.map (algebraMap ℤ Kbar)).eval (a : Kbar)
      = eval₂ (algebraMap ℤ Kbar) (a : Kbar) p := by
    rw [Polynomial.eval_map]
  rw [step1, ← hcompA, ← eval₂_map, ← hcoe a,
    ← hcoe ((p.map (algebraMap ℤ ↥AbarSub)).eval a)]
  exact (eval₂_at_apply _ _).symm

/-- Integrality over `ℤ` implies integrality over `𝓞 K43` (the
polynomial maps along `ℤ → 𝓞 K43`). -/
theorem isIntegral_OK43_of_isIntegral_int {z : Kbar} (h : IsIntegral ℤ z) :
    IsIntegral OK43 z := by
  obtain ⟨p, hpmonic, hp0⟩ := h
  have hcomp : (algebraMap OK43 Kbar).comp (algebraMap ℤ OK43)
      = algebraMap ℤ Kbar := by
    ext n
    simp
  refine ⟨p.map (algebraMap ℤ OK43), hpmonic.map _, ?_⟩
  rw [eval₂_map, hcomp]
  exact hp0

theorem mem_AbarSub_of_isIntegral_int {z : Kbar} (h : IsIntegral ℤ z) :
    z ∈ AbarSub :=
  (mem_AbarSub).mpr (isIntegral_OK43_of_isIntegral_int h)

/-- The coercion `↥AbarSub → Kbar` is the algebra map (definitional). -/
theorem algebraMap_AbarSub_apply (a : ↥AbarSub) :
    (algebraMap ↥AbarSub Kbar) a = ((a : ↥AbarSub) : Kbar) := rfl

theorem coe_AbarSub_ofNat_two : ((2 : ↥AbarSub) : Kbar) = 2 := rfl

theorem coe_AbarSub_ofNat_three : ((3 : ↥AbarSub) : Kbar) = 3 := rfl

theorem coe_AbarSub_ofNat_nine : ((9 : ↥AbarSub) : Kbar) = 9 := rfl

/-- Galois conjugation commutes with evaluation of a
`ℤ`-polynomial. -/
theorem eval_map_galEquiv (p : ℤ[X]) (τ : Field.absoluteGaloisGroup K43)
    (z : Kbar) :
    (p.map (algebraMap ℤ Kbar)).eval (galEquiv τ z) =
      galEquiv τ ((p.map (algebraMap ℤ Kbar)).eval z) := by
  rw [Polynomial.eval_map, ← aeval_def, Polynomial.eval_map, ← aeval_def]
  exact Polynomial.aeval_algHom_apply ((galEquiv τ).toAlgHom.restrictScalars ℤ) z p

/-- The integral `u`-coordinate of a `3`-torsion point: for
`T = (x, y)` with `3 • T = 0`, the element `u_T = 3x` is integral,
packaged as an element `uA : ↥AbarSub` annihilated by `U`. -/
theorem exists_uA (x y : Kbar) (h : E143KbarCurve.Nonsingular x y)
    (h3 : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y h :
      E143KbarPoints) = 0) :
    ∃ uA : ↥AbarSub, ((uA : ↥AbarSub) : Kbar) = 3 * x ∧
      (UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval uA = 0 := by
  have hpsi : E143KbarCurve.Ψ₃.eval x = 0 :=
    psi3_isRoot_of_zsmul_eq_zero h h3
  rw [psi3_eval] at hpsi
  have hroot : (UPolyZ.map (algebraMap ℤ Kbar)).eval (3 * x) = 0 := by
    rw [UPolyZ_eval_Kbar]
    have hid : (3 * x) ^ 4 - 4 * (3 * x) ^ 3 - 18 * (3 * x) ^ 2
        - 189 * (3 * x) + 162
        = 27 * (3 * x ^ 4 - 4 * x ^ 3 - 6 * x ^ 2 - 21 * x + 6) := by ring
    rw [hid, hpsi, mul_zero]
  have hint : _root_.IsIntegral ℤ (3 * x) :=
    ⟨UPolyZ, UPolyZ_monic, by rwa [eval₂_eq_eval_map]⟩
  refine ⟨⟨3 * x, mem_AbarSub_of_isIntegral_int hint⟩, rfl, ?_⟩
  apply Subtype.ext
  show (((UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval
      ⟨3 * x, mem_AbarSub_of_isIntegral_int hint⟩ : ↥AbarSub) : Kbar) = 0
  rw [eval_AbarSub_coe]
  exact hroot

/-- Every root of `U` in `Kbar` is integral over `ℤ`. -/
theorem isIntegral_int_of_isRoot {s : Kbar}
    (hs : (UPolyZ.map (algebraMap ℤ Kbar)).IsRoot s) : IsIntegral ℤ s :=
  ⟨UPolyZ, UPolyZ_monic, by rwa [eval₂_eq_eval_map]⟩

/-- A chosen integral lift of every root of `U` (junk value `0` off
the root set). -/
noncomputable def liftRoot (s : Kbar) : ↥AbarSub :=
  if h : s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots then
    ⟨s, mem_AbarSub_of_isIntegral_int
      (isIntegral_int_of_isRoot ((mem_roots
        (UPolyZ_monic.map _).ne_zero).mp h))⟩
  else 0

theorem liftRoot_spec {s : Kbar}
    (hs : s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots) :
    ((liftRoot s : ↥AbarSub) : Kbar) = s := by
  rw [liftRoot, dif_pos hs]

/-- The root multiset of `U` over `↥AbarSub`, lifted from `Kbar`. -/
noncomputable def rootsA : Multiset ↥AbarSub :=
  (UPolyZ.map (algebraMap ℤ Kbar)).roots.map liftRoot

theorem map_coe_rootsA :
    rootsA.map (algebraMap ↥AbarSub Kbar) =
      (UPolyZ.map (algebraMap ℤ Kbar)).roots := by
  rw [rootsA, Multiset.map_map]
  have hfun : (algebraMap ↥AbarSub Kbar) ∘ liftRoot =
      fun s => if s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots then s else 0 := by
    funext s
    by_cases hs : s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots
    · rw [Function.comp_apply, if_pos hs, algebraMap_AbarSub_apply, liftRoot_spec hs]
    · have h0 : liftRoot s = 0 := by
        unfold liftRoot
        rw [dif_neg hs]
      rw [Function.comp_apply, if_neg hs, h0, map_zero]
  rw [hfun]
  have hcongr : ∀ s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots,
      (if s ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots then s else 0) = s :=
    fun s hs => if_pos hs
  rw [Multiset.map_congr rfl hcongr, Multiset.map_id']

theorem mem_rootsA_of_coe_mem {a : ↥AbarSub}
    (h : ((a : ↥AbarSub) : Kbar) ∈ (UPolyZ.map (algebraMap ℤ Kbar)).roots) :
    a ∈ rootsA := by
  have h2 : (algebraMap ↥AbarSub Kbar) a ∈ rootsA.map (algebraMap ↥AbarSub Kbar) := by
    rw [map_coe_rootsA]
    exact h
  obtain ⟨a', ha', hfa'⟩ := (Multiset.mem_map).mp h2
  have : a' = a := Subtype.ext hfa'
  rwa [this] at ha'

/-- `U` over `↥AbarSub` is the product of its linear factors over
the lifted root multiset (it splits there because every `Kbar`-root
is integral). -/
theorem UAbar_eq_prod_rootsA :
    (UPolyZ.map (algebraMap ℤ ↥AbarSub)) =
      (rootsA.map (fun t => X - C t)).prod := by
  apply Polynomial.map_injective (algebraMap ↥AbarSub Kbar)
    (fun a b hab => Subtype.ext hab)
  have hLHS : ((UPolyZ.map (algebraMap ℤ ↥AbarSub))).map
        (algebraMap ↥AbarSub Kbar) = UPolyZ.map (algebraMap ℤ Kbar) := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq ℤ ↥AbarSub Kbar]
  rw [hLHS, Polynomial.map_multiset_prod, Multiset.map_map]
  have hfun : (Polynomial.map (algebraMap ↥AbarSub Kbar)) ∘ (fun t => X - C t)
      = (fun a => X - C a) ∘ (algebraMap ↥AbarSub Kbar) := by
    funext t
    simp [Function.comp_apply, map_sub, map_X, map_C]
  rw [hfun, ← Multiset.map_map, map_coe_rootsA]
  exact Splits.eq_prod_roots_of_monic (IsAlgClosed.splits _) (UPolyZ_monic.map _)

/-- The derivative-membership closer: if `U′(uA) ∈ 𝔭` at an integral
root `uA` of `U`, the Bézout identity forces `150579 ∈ 𝔭`, whose
prime factorization `3⁴·11·13²` contradicts `3, 11, 13 ∉ 𝔭`. -/
theorem not_mem_prime_of_bezout (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime)
    (h3 : (3 : ↥AbarSub) ∉ 𝔭) (h11 : (11 : ↥AbarSub) ∉ 𝔭)
    (h13 : (13 : ↥AbarSub) ∉ 𝔭) (uA : ↥AbarSub)
    (huA : (UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval uA = 0)
    (hU' : ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA ∈ 𝔭) :
    False := by
  have hbez := bezout_eval_AbarSub uA
  rw [huA, mul_zero, zero_add] at hbez
  have h150579 : (150579 : ↥AbarSub) ∈ 𝔭 := by
    rw [← hbez]
    exact 𝔭.mul_mem_left _ hU'
  have hfact : (150579 : ↥AbarSub) = 3 ^ 4 * 11 * 13 ^ 2 := by norm_num
  rw [hfact] at h150579
  have h1 : (3 : ↥AbarSub) ^ 4 * (11 * 13 ^ 2) ∈ 𝔭 := by
    rwa [mul_assoc] at h150579
  rcases h𝔭.mem_or_mem h1 with h34 | h11'
  · exact h3 (h𝔭.mem_of_pow_mem 4 h34)
  · rcases h𝔭.mem_or_mem h11' with h11'' | h132
    · exact h11 h11''
    · exact h13 (h𝔭.mem_of_pow_mem 2 h132)

/-- **Derivative membership, moved-root case**: if `σ ∈ inertia`
moves the integral root `uA` of `U`, then `U′(uA) ∈ 𝔭` — the factor
`uA − σ(uA)` of the root-factorization of `U′(uA)` lies in `𝔭` by
the definition of inertia. -/
theorem UDeriv_eval_mem_prime_of_ne (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime)
    (σ : Field.absoluteGaloisGroup K43) (hσ : σ ∈ inertiaSubgroupGen 𝔭)
    (uA : ↥AbarSub) (huA : (UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval uA = 0)
    (hne : galAbarEquiv σ uA ≠ uA) :
    ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA ∈ 𝔭 := by
  have hUK : (UPolyZ.map (algebraMap ℤ Kbar)) ≠ 0 := (UPolyZ_monic.map _).ne_zero
  have hrootK : (UPolyZ.map (algebraMap ℤ Kbar)).eval ((uA : ↥AbarSub) : Kbar) = 0 := by
    rw [← eval_AbarSub_coe, huA]
    rfl
  have huAmem : uA ∈ rootsA :=
    mem_rootsA_of_coe_mem ((mem_roots hUK).mpr hrootK)
  have hσmem : galAbarEquiv σ uA ∈ rootsA := by
    apply mem_rootsA_of_coe_mem
    rw [galAbarEquiv_apply, mem_roots hUK]
    show (UPolyZ.map (algebraMap ℤ Kbar)).eval
      (galEquiv σ ((uA : ↥AbarSub) : Kbar)) = 0
    rw [eval_map_galEquiv, hrootK, map_zero]
  have hdvd : (X - C uA) ∣ (UPolyZ.map (algebraMap ℤ ↥AbarSub)) := by
    rw [dvd_iff_isRoot]
    exact huA
  obtain ⟨V, hfactor⟩ := hdvd
  have ginj : Function.Injective
      (fun t : ↥AbarSub => (X - C t : Polynomial ↥AbarSub)) := by
    intro a b hab
    have h0 := congrArg (fun p : Polynomial ↥AbarSub => p.eval 0) hab
    simp only [eval_sub, eval_X, eval_C, zero_sub, neg_inj] at h0
    exact h0
  have hVprod : V = ((rootsA.erase uA).map (fun t => X - C t)).prod := by
    have hprod : (X - C uA) * V
        = (X - C uA) * ((rootsA.erase uA).map (fun t => X - C t)).prod := by
      rw [← hfactor, UAbar_eq_prod_rootsA]
      have h := Multiset.prod_erase (s := rootsA.map (fun t => X - C t))
        (a := X - C uA) ((Multiset.mem_map).mpr ⟨uA, huAmem, rfl⟩)
      rw [← Multiset.map_erase _ ginj uA rootsA] at h
      exact h.symm
    exact mul_left_cancel₀ (X_sub_C_ne_zero uA) hprod
  have hderiv : ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA
      = V.eval uA := by
    have hder : (UPolyZ.map (algebraMap ℤ ↥AbarSub)).derivative
        = V + (X - C uA) * V.derivative := by
      conv_lhs => rw [hfactor]
      rw [derivative_mul]
      have h1 : (X - C uA : Polynomial ↥AbarSub).derivative = 1 := by
        simp [derivative_sub, derivative_X, derivative_C]
      rw [h1, one_mul]
    rw [← derivative_map, hder]
    simp [eval_add, eval_mul]
  have hmem : galAbarEquiv σ uA ∈ rootsA.erase uA :=
    (Multiset.mem_erase_of_ne hne).mpr hσmem
  have hfacmem : (uA - galAbarEquiv σ uA) ∈ 𝔭 := by
    have h := ((mem_inertiaSubgroupGen).mp hσ) uA
    have he : uA - galAbarEquiv σ uA = -(galAbarEquiv σ uA - uA) := by ring
    rw [he]
    exact neg_mem h
  have hfac : (X - C (galAbarEquiv σ uA)).eval uA = uA - galAbarEquiv σ uA := by
    simp [eval_sub, eval_X, eval_C]
  have hVdvd : (X - C (galAbarEquiv σ uA)) ∣ V := by
    rw [hVprod]
    have h := Multiset.prod_erase (s := (rootsA.erase uA).map (fun t => X - C t))
      (a := X - C (galAbarEquiv σ uA))
      ((Multiset.mem_map).mpr ⟨galAbarEquiv σ uA, hmem, rfl⟩)
    exact ⟨((rootsA.erase uA).map (fun t => X - C t)).erase
      (X - C (galAbarEquiv σ uA)) |>.prod, h.symm⟩
  obtain ⟨V', hV'⟩ := hVdvd
  rw [hderiv, hV', eval_mul, hfac]
  exact Ideal.mul_mem_right _ _ hfacmem

/-- The integral `s`-coordinate of a `3`-torsion point: `s_T = 9·y_T`
is integral over `𝓞 K43`. It satisfies the monic equation
`s² + 9s = 3·H(u_T)` over `↥AbarSub`, and integrality is transitive
(the pin's `isIntegral_trans`). -/
theorem exists_sA (x y : Kbar) (h : E143KbarCurve.Nonsingular x y)
    (uA : ↥AbarSub) (huAcoe : ((uA : ↥AbarSub) : Kbar) = 3 * x) :
    ∃ sA : ↥AbarSub, ((sA : ↥AbarSub) : Kbar) = 9 * y := by
  have hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := (curve_equation x y).mp h.1
  set HA : ↥AbarSub := (HPolyZ.map (algebraMap ℤ ↥AbarSub)).eval uA with hHAdef
  have hHAcoe : ((HA : ↥AbarSub) : Kbar)
      = (3 * x) ^ 3 - 3 * (3 * x) ^ 2 - 9 * (3 * x) - 54 := by
    rw [hHAdef, eval_AbarSub_coe, huAcoe]
    exact HPolyZ_eval_Kbar _
  -- The monic quadratic over `↥AbarSub` annihilating `9y`.
  set pA : Polynomial ↥AbarSub := X ^ 2 + C 9 * X - C (3 * HA) with hpAdef
  have hpAmonic : pA.Monic := by
    rw [hpAdef]
    have h1 : (X ^ 2 + C 9 * X - C (3 * HA) : Polynomial ↥AbarSub)
        = X ^ 2 + (C 9 * X + (- C (3 * HA))) := by ring
    rw [h1]
    apply Monic.add_of_left (monic_X_pow 2)
    compute_degree!
  have hinteval : pA.eval₂ (algebraMap ↥AbarSub Kbar) (9 * y) = 0 := by
    have hid : (9 * y) ^ 2 + 9 * (9 * y)
        - 3 * ((3 * x) ^ 3 - 3 * (3 * x) ^ 2 - 9 * (3 * x) - 54)
        = 81 * ((y ^ 2 + y) - (x ^ 3 - x ^ 2 - x - 2)) := by ring
    have hval : (9 * y) ^ 2 + 9 * (9 * y)
        - 3 * ((3 * x) ^ 3 - 3 * (3 * x) ^ 2 - 9 * (3 * x) - 54) = 0 := by
      rw [hid, hcurve, sub_self, mul_zero]
    rw [hpAdef]
    simp only [eval₂_add, eval₂_sub, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C,
      algebraMap_AbarSub_apply, coe_AbarSub_ofNat_nine, coe_AbarSub_ofNat_three,
      Subalgebra.coe_mul, hHAcoe]
    exact hval
  have hintA : _root_.IsIntegral ↥AbarSub (9 * y) := ⟨pA, hpAmonic, hinteval⟩
  haveI : Algebra.IsIntegral OK43 ↥AbarSub := integralClosure.algebraIsIntegral
  exact ⟨⟨9 * y, (mem_AbarSub).mpr (isIntegral_trans (9 * y) hintA)⟩, rfl⟩

/-- **Derivative membership, flipped-`y` case**: if `σ ∈ inertia`
fixes `x_T` but flips `y_T` (so `σ(y_T) = −y_T − 1`), then
`U′(u_T) ∈ 𝔭`: the identity `(2s_T + 9)² = 3·U′(u_T)` and
`σ(s_T) − s_T = −2s_T − 9 ∈ 𝔭` give `3·U′(u_T) ∈ 𝔭`, and
`3 ∉ 𝔭`. -/
theorem UDeriv_eval_mem_prime_of_yflip (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime)
    (h3 : (3 : ↥AbarSub) ∉ 𝔭)
    (σ : Field.absoluteGaloisGroup K43) (hσ : σ ∈ inertiaSubgroupGen 𝔭)
    (x y : Kbar) (h : E143KbarCurve.Nonsingular x y)
    (hxfix : galEquiv σ x = x) (hflip : galEquiv σ y = -y - 1)
    (uA : ↥AbarSub) (huAcoe : ((uA : ↥AbarSub) : Kbar) = 3 * x)
    (huA : (UPolyZ.map (algebraMap ℤ ↥AbarSub)).eval uA = 0) :
    ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA ∈ 𝔭 := by
  obtain ⟨sA, hsAcoe⟩ := exists_sA x y h uA huAcoe
  have hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 := (curve_equation x y).mp h.1
  -- `σ(s_T) − s_T = −(2·s_T + 9)` in `↥AbarSub`, by coercion.
  have hσs : galAbarEquiv σ sA - sA = -((2 : ↥AbarSub) * sA + 9) := by
    apply Subtype.ext
    have e1 : ((galAbarEquiv σ sA - sA : ↥AbarSub) : Kbar)
        = galEquiv σ (9 * y) - 9 * y := by
      simp only [Subalgebra.coe_sub, galAbarEquiv_apply, hsAcoe]
    have e2 : ((-((2 : ↥AbarSub) * sA + 9) : ↥AbarSub) : Kbar)
        = -(2 * (9 * y) + 9) := by
      simp only [Subalgebra.coe_neg, Subalgebra.coe_add, Subalgebra.coe_mul,
        coe_AbarSub_ofNat_two, coe_AbarSub_ofNat_nine, hsAcoe]
    rw [e1, e2]
    have h9 : galEquiv σ (9 : Kbar) = 9 := by
      have e9 : (9 : Kbar) = algebraMap K43 Kbar (9 : K43) := (map_ofNat _ _).symm
      rw [e9, AlgEquiv.commutes, map_ofNat]
    rw [map_mul, h9, hflip]
    ring
  have hmem : (2 : ↥AbarSub) * sA + 9 ∈ 𝔭 := by
    have h := ((mem_inertiaSubgroupGen).mp hσ) sA
    rw [hσs] at h
    rw [← neg_neg (2 * sA + 9)]
    exact neg_mem h
  -- The key identity `(2s_T + 9)² = 3·U′(u_T)` in `↥AbarSub`, by coercion.
  have hid : ((2 : ↥AbarSub) * sA + 9) ^ 2
      = (3 : ↥AbarSub) * ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA := by
    apply Subtype.ext
    have e1 : (((2 : ↥AbarSub) * sA + 9) ^ 2 : Kbar)
        = (2 * (9 * y) + 9) ^ 2 := by
      simp only [Subalgebra.coe_pow, Subalgebra.coe_add, Subalgebra.coe_mul,
        coe_AbarSub_ofNat_two, coe_AbarSub_ofNat_nine, hsAcoe]
    have e2 : (((3 : ↥AbarSub)
        * ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA : ↥AbarSub) : Kbar)
        = 3 * (4 * (3 * x) ^ 3 - 12 * (3 * x) ^ 2 - 36 * (3 * x) - 189) := by
      rw [Subalgebra.coe_mul, coe_AbarSub_ofNat_three, eval_AbarSub_coe, huAcoe,
        UDeriv_eval_Kbar]
    rw [e2]
    refine (show (((2 : ↥AbarSub) * sA + 9) ^ 2 : Kbar)
      = (2 * (9 * y) + 9) ^ 2 from e1).trans ?_
    linear_combination 324 * hcurve
  have h3U : (3 : ↥AbarSub)
      * ((UPolyZ.derivative).map (algebraMap ℤ ↥AbarSub)).eval uA ∈ 𝔭 := by
    have h2mem : ((2 : ↥AbarSub) * sA + 9) ^ 2 ∈ 𝔭 := by
      rw [pow_two ((2 : ↥AbarSub) * sA + 9)]
      exact Ideal.mul_mem_right _ _ hmem
    convert h2mem using 1
    exact hid.symm
  rcases h𝔭.mem_or_mem h3U with h3' | hU'
  · exact absurd h3' h3
  · exact hU'

/-- **The arithmetic core (W4 layer 3)**: at a prime `𝔭` of
`↥AbarSub` with `3, 11, 13 ∉ 𝔭` (good reduction, residue
characteristic `≠ 3` — the exact hypothesis set consumed), inertia
acts trivially on `E[3]`. -/
theorem inertiaSubgroupGen_le_E3ActionKernel (𝔭 : Ideal ↥AbarSub)
    (h𝔭 : 𝔭.IsPrime) (h3 : (3 : ↥AbarSub) ∉ 𝔭) (h11 : (11 : ↥AbarSub) ∉ 𝔭)
    (h13 : (13 : ↥AbarSub) ∉ 𝔭) :
    inertiaSubgroupGen 𝔭 ≤ E3ActionKernel := by
  intro σ hσ T
  obtain ⟨P, hP⟩ := T
  apply Subtype.ext
  show galAct σ P = P
  cases P with
  | zero =>
    exact map_zero _
  | some x y hh =>
    have h3pt : (3 : ℤ) • (WeierstrassCurve.Affine.Point.some x y hh :
        E143KbarPoints) = 0 := (mem_E3).mp hP
    obtain ⟨uA, huAcoe, huAeval⟩ := exists_uA x y hh h3pt
    -- `σ` fixes `x`: otherwise the moved-root case closes by Bézout.
    have hxfix : galEquiv σ x = x := by
      by_contra hne
      have hune : galAbarEquiv σ uA ≠ uA := by
        intro he
        apply hne
        have hcoe := congrArg (fun a : ↥AbarSub => (a : Kbar)) he
        rw [galAbarEquiv_apply, huAcoe] at hcoe
        have h3fix : galEquiv σ (3 : Kbar) = 3 := by
          have e3 : (3 : Kbar) = algebraMap K43 Kbar (3 : K43) :=
            (map_ofNat _ _).symm
          rw [e3, AlgEquiv.commutes, map_ofNat]
        rw [map_mul, h3fix] at hcoe
        exact mul_left_cancel₀ (show (3 : Kbar) ≠ 0 by norm_num) hcoe
      exact (not_mem_prime_of_bezout 𝔭 h𝔭 h3 h11 h13 uA huAeval
        (UDeriv_eval_mem_prime_of_ne 𝔭 h𝔭 σ hσ uA huAeval hune)).elim
    -- `σ` fixes `y`: otherwise `σ(y) = −y − 1` and the flipped-`y`
    -- case closes by Bézout.
    have hyfix : galEquiv σ y = y := by
      by_contra hne
      have hflip : galEquiv σ y = -y - 1 := by
        have hcurve : y ^ 2 + y = x ^ 3 - x ^ 2 - x - 2 :=
          (curve_equation x y).mp hh.1
        have heq : (galEquiv σ y) ^ 2 + galEquiv σ y = y ^ 2 + y := by
          have e1 : (galEquiv σ y) ^ 2 + galEquiv σ y = galEquiv σ (y ^ 2 + y) := by
            rw [← map_pow, ← map_add]
          rw [e1, hcurve]
          have h2fix : galEquiv σ (2 : Kbar) = 2 := by
            have e2 : (2 : Kbar) = algebraMap K43 Kbar (2 : K43) :=
              (map_ofNat _ _).symm
            rw [e2, AlgEquiv.commutes, map_ofNat]
          have hσx : galEquiv σ (x ^ 3 - x ^ 2 - x - 2) = x ^ 3 - x ^ 2 - x - 2 := by
            rw [map_sub, map_sub, map_sub, map_pow, map_pow, hxfix, h2fix]
          rw [hσx]
        have hfact : (galEquiv σ y - y) * (galEquiv σ y + y + 1) = 0 := by
          have e : (galEquiv σ y - y) * (galEquiv σ y + y + 1)
              = ((galEquiv σ y) ^ 2 + galEquiv σ y) - (y ^ 2 + y) := by ring
          rw [e, heq, sub_self]
        rcases (mul_eq_zero).mp hfact with h1 | h2
        · exact (hne ((sub_eq_zero).mp h1)).elim
        · linear_combination h2
      exact (not_mem_prime_of_bezout 𝔭 h𝔭 h3 h11 h13 uA huAeval
        (UDeriv_eval_mem_prime_of_yflip 𝔭 h𝔭 h3 σ hσ x y hh hxfix hflip
          uA huAcoe huAeval)).elim
    apply galAct_eq_of_coord_fixed σ _ _ _
    · rw [coordX_some, toAlgHom_apply]
      exact hxfix
    · rw [coordY_some, toAlgHom_apply]
      exact hyfix

/-- **Corollary (the form Stage 5 cites)**: at a good prime
`𝔭 ∤ 3·11·13`, the `3`-division field is unramified at `𝔭`:
`E3Field ≤ unramField 𝔭`. -/
theorem E3Field_le_unramField_of_good (𝔭 : Ideal ↥AbarSub) (h𝔭 : 𝔭.IsPrime)
    (h3 : (3 : ↥AbarSub) ∉ 𝔭) (h11 : (11 : ↥AbarSub) ∉ 𝔭)
    (h13 : (13 : ↥AbarSub) ∉ 𝔭) :
    E3Field ≤ unramField 𝔭 := by
  intro z hz
  rw [mem_unramField]
  intro σ hσ
  have hσ' : σ ∈ galSubgroup E3Field :=
    galSubgroup_E3Field_eq ▸
      inertiaSubgroupGen_le_E3ActionKernel 𝔭 h𝔭 h3 h11 h13 hσ
  exact (IntermediateField.mem_fixingSubgroup_iff _ _).mp hσ' z hz

/-! ## §4 Assembly: S3-6's consumption of W4

The exceptional set is the finite set of prime ideals of `𝓞 K43`
dividing `429 = 3·11·13`, as the normalized-factor set of
`span {429}` in the ideal UFM of the Dedekind domain `𝓞 K43`.
Outside it, every prime
`𝔭` of `↥AbarSub` satisfies the hypothesis set of the arithmetic
core, so — modulo `DivisionInUnram` (W-S3-6-4B) — every Selmer class
is unramified there. -/

/-- The exceptional primes of `𝓞 K43`: the prime ideals dividing
`429 = 3·11·13`, as the normalized-factor set of `span {429}` in
the ideal UFM of the Dedekind domain `𝓞 K43` (for ideals, UFM
membership is read through `normalizedFactors`: the unit group of
the ideal monoid is a subsingleton, so the prime characterization
`mem_normalizedFactors_iff` applies). -/
def badPrimes : Finset (Ideal OK43) :=
  (UniqueFactorizationMonoid.normalizedFactors (Ideal.span {429} : Ideal OK43)).toFinset

theorem ne_zero_429_OK43 : (429 : OK43) ≠ 0 := by
  intro h
  have h2 := congrArg (algebraMap OK43 K43) h
  simp only [map_ofNat, map_zero] at h2
  norm_num at h2

theorem mem_badPrimes_of_mem {v : Ideal OK43} (hv : v.IsPrime) (hv0 : v ≠ ⊥)
    (h429 : (429 : OK43) ∈ v) : v ∈ badPrimes := by
  haveI : Subsingleton (Ideal OK43)ˣ :=
    ⟨fun u w => Units.ext (by
      rw [Ideal.isUnit_iff.mp u.isUnit, Ideal.isUnit_iff.mp w.isUnit])⟩
  have hne : (Ideal.span {429} : Ideal OK43) ≠ ⊥ := by
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact ne_zero_429_OK43
  rw [badPrimes, Multiset.mem_toFinset,
    UniqueFactorizationMonoid.mem_normalizedFactors_iff hne]
  refine ⟨Ideal.prime_of_isPrime hv0 hv, ?_⟩
  rw [Ideal.dvd_iff_le]
  exact (Ideal.span_singleton_le_iff_mem _).mpr h429

/-- Membership transfer across `Ideal.under`: `(q : 𝓞 K43)` lies in
`𝔭.under 𝓞 K43` iff its image in `↥AbarSub` lies in `𝔭`. -/
theorem mem_under_iff {𝔭 : Ideal ↥AbarSub} {q : OK43} :
    q ∈ 𝔭.under OK43 ↔ (algebraMap OK43 ↥AbarSub) q ∈ 𝔭 :=
  Ideal.mem_comap

/-- **Assembly (conditional on W-S3-6-4B)**: if `3`-division at
every good prime can be performed inside the unramified closure,
then `SelPlaces ≤ H1Restricted badPrimes` — the exact input of
S3-6's `finite_SelPlaces_of`. -/
theorem selPlaces_le_H1Restricted_badPrimes
    (hB : ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ → (3 : ↥AbarSub) ∉ 𝔭 →
      (11 : ↥AbarSub) ∉ 𝔭 → (13 : ↥AbarSub) ∉ 𝔭 → DivisionInUnram 𝔭) :
    SelPlaces ≤ H1Restricted badPrimes := by
  intro c hc
  rw [mem_SelPlaces] at hc
  rw [mem_H1Restricted]
  intro 𝔭 h𝔭 h𝔭0 hunder
  have h429 : (429 : OK43) ∉ 𝔭.under OK43 := by
    intro hmem
    apply hunder
    haveI := h𝔭
    apply mem_badPrimes_of_mem _ _ hmem
    · -- `𝔭.under 𝓞 K43` is prime (contraction of a prime).
      exact Ideal.comap_isPrime (algebraMap OK43 ↥AbarSub) 𝔭
    · intro hbot
      rw [hbot] at hmem
      exact ne_zero_429_OK43 ((Ideal.mem_bot).mp hmem)
  have h3O : (3 : OK43) ∉ 𝔭.under OK43 := by
    intro h
    apply h429
    have e : (429 : OK43) = 3 * 143 := by norm_num
    rw [e]
    exact Ideal.mul_mem_right _ _ h
  have h11O : (11 : OK43) ∉ 𝔭.under OK43 := by
    intro h
    apply h429
    have e : (429 : OK43) = 11 * 39 := by norm_num
    rw [e]
    exact Ideal.mul_mem_right _ _ h
  have h13O : (13 : OK43) ∉ 𝔭.under OK43 := by
    intro h
    apply h429
    have e : (429 : OK43) = 13 * 33 := by norm_num
    rw [e]
    exact Ideal.mul_mem_right _ _ h
  have h3A : (3 : ↥AbarSub) ∉ 𝔭 := by
    intro h
    apply h3O
    rw [mem_under_iff]
    have e : (algebraMap OK43 ↥AbarSub) (3 : OK43) = (3 : ↥AbarSub) :=
      map_ofNat _ _
    rw [e]
    exact h
  have h11A : (11 : ↥AbarSub) ∉ 𝔭 := by
    intro h
    apply h11O
    rw [mem_under_iff]
    have e : (algebraMap OK43 ↥AbarSub) (11 : OK43) = (11 : ↥AbarSub) :=
      map_ofNat _ _
    rw [e]
    exact h
  have h13A : (13 : ↥AbarSub) ∉ 𝔭 := by
    intro h
    apply h13O
    rw [mem_under_iff]
    have e : (algebraMap OK43 ↥AbarSub) (13 : OK43) = (13 : ↥AbarSub) :=
      map_ofNat _ _
    rw [e]
    exact h
  exact w4_of_divisionInUnram 𝔭 (hB 𝔭 h𝔭 h𝔭0 h3A h11A h13A) c (hc 𝔭 h𝔭 h𝔭0)

/-- **The W4+W5 consumption point**: modulo `DivisionInUnram`
(W-S3-6-4B) at the good primes and W5's finiteness of the
restricted-ramification group at `badPrimes`, the place-wise Selmer
group is finite — S3-6's `finite_SelPlaces_of`, ready to fire. -/
theorem finite_SelPlaces_of_W4_W5
    (hB : ∀ 𝔭 : Ideal ↥AbarSub, 𝔭.IsPrime → 𝔭 ≠ ⊥ → (3 : ↥AbarSub) ∉ 𝔭 →
      (11 : ↥AbarSub) ∉ 𝔭 → (13 : ↥AbarSub) ∉ 𝔭 → DivisionInUnram 𝔭)
    (hW5 : Finite ↥(H1Restricted badPrimes)) :
    Finite ↥SelPlaces := by
  haveI := hW5
  exact finite_SelPlaces_of badPrimes (selPlaces_le_H1Restricted_badPrimes hB)

end

end Towers.BSD
