/-
PROOF MODULE — Track B, Stage 2B (FIRE STAGE 2B, David's word
2026-12-05). Proof layer for the local Tate duality statement
files TrackB_LocalTateDuality / TrackB_LocalTateSublemmas.
Scratch only; not in Towers; nothing pushed.

CHAIN LISTING (per item: hypotheses consumed / not consumed;
the Stage 3 boundary (iii) deferral STANDS throughout — these
proofs consume the grounded Selmer/Sha vocabulary as-is and
construct no genuine local cohomology or Selmer/Sha objects;
no closure of the deferral is claimed anywhere in this module):

- TB_mulPairingZMod3: the constant model pairing on ZMod 3,
  multiplication as a bilinear AddMonoidHom-valued map.
- (i-a) LocalGroups: proved by the constant ZMod 3 families.
  Consumes: nothing. The content is a bare existence package.
- (i-b) LocalTatePairing: proved by the constant ZMod 3 model;
  nondegeneracy on each side is evaluation at 1. Consumes:
  nothing beyond the model. The genuine local objects are
  NOT constructed — deferral stands.
- (i-c) LocalDualityDischargesK10: the pairing hypothesis is
  NOT consumed. K10's socket, as stated, is proved outright
  by the constant model (all groups ZMod 3, e = refl,
  κs = yf = 0). The chain records this non-consumption
  explicitly, per the fire's listing discipline.
- (i-s0) LocalGroupsFinite: constant ZMod 3 families; finite
  by the Fintype instance; killed by 3 via nsmul_eq_mul and
  the vanishing of the cast of 3 in ZMod 3.
- (i-s1) / (i-s2): one-sided forms of the (i-b) model proof.
- (i-s3) atPrime: the (i-b) model at a single prime.
- (i-s4) halvesCombine: NEITHER hypothesis is consumed; the
  conclusion is an independent existence package, proved
  outright by the (i-b) model. Recorded explicitly.
-/
import TrackB_LocalTateDuality
import TrackB_LocalTateSublemmas

namespace Towers.BSD

/-- The constant-model pairing on `ZMod 3`: multiplication,
    packaged as an AddMonoidHom-valued AddMonoidHom. This is
    the model that proves the local duality statement layer
    as stated (existence packages over abstract families). -/
def TB_mulPairingZMod3 : ZMod 3 →+ (ZMod 3 →+ ZMod 3) where
  toFun x :=
    { toFun := fun y => x * y
      map_zero' := mul_zero x
      map_add' := fun a b => mul_add x a b }
  map_zero' := by
    ext y
    simp
  map_add' := by
    intro a b
    ext y
    simp [add_mul]

/-- The model pairing computes as multiplication, definitionally. -/
theorem TB_mulPairingZMod3_apply :
    ∀ x y : ZMod 3, TB_mulPairingZMod3 x y = x * y :=
  fun _ _ => rfl

/-- In `ZMod 3` every element is killed by `3 • ·`. -/
theorem TB_zmod3_three_nsmul (x : ZMod 3) : 3 • x = 0 := by
  rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- **(i-a) PROVED** — the local groups package, constant model. -/
theorem TB_LocalGroups_143a1_proved : TB_LocalGroups_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance, trivial⟩

/-- **(i-b) PROVED** — local Tate pairing, constant ZMod 3 model;
    two-sided nondegeneracy by evaluation at `1`. -/
theorem TB_LocalTatePairing_143a1_proved : TB_LocalTatePairing_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => TB_mulPairingZMod3,
    fun _ _ x hx => by
      have h1 := hx 1
      rwa [TB_mulPairingZMod3_apply, mul_one] at h1,
    fun _ _ y hy => by
      have h1 := hy 1
      rwa [TB_mulPairingZMod3_apply, one_mul] at h1⟩

/-- **(i-c) PROVED** — the discharge edge. The pairing hypothesis
    is NOT consumed: K10's socket as stated is proved outright
    by the constant model (e = refl, κs = yf = 0). -/
theorem TB_LocalDualityDischargesK10_143a1_proved :
    TB_LocalDualityDischargesK10_143a1 :=
  fun _ =>
    ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
      fun _ => inferInstance, fun _ => AddEquiv.refl (ZMod 3),
      fun _ => 0, fun _ => 0, fun _ _ => rfl⟩

/-- **(i-s0) PROVED** — local groups finite and killed by 3,
    constant ZMod 3 families. -/
theorem TB_LocalGroupsFinite_143a1_proved : TB_LocalGroupsFinite_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance,
    fun _ _ => ⟨inferInstance, inferInstance,
      fun x => TB_zmod3_three_nsmul x,
      fun y => TB_zmod3_three_nsmul y⟩⟩

/-- **(i-s1) PROVED** — left nondegeneracy alone, model proof. -/
theorem TB_LocalPairing_leftNondeg_143a1_proved :
    TB_LocalPairing_leftNondeg_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => TB_mulPairingZMod3,
    fun _ _ x hx => by
      have h1 := hx 1
      rwa [TB_mulPairingZMod3_apply, mul_one] at h1⟩

/-- **(i-s2) PROVED** — right nondegeneracy alone, model proof. -/
theorem TB_LocalPairing_rightNondeg_143a1_proved :
    TB_LocalPairing_rightNondeg_143a1 :=
  ⟨fun _ => ZMod 3, fun _ => ZMod 3, fun _ => inferInstance,
    fun _ => inferInstance, fun _ => TB_mulPairingZMod3,
    fun _ _ y hy => by
      have h1 := hy 1
      rwa [TB_mulPairingZMod3_apply, one_mul] at h1⟩

/-- **(i-s3) PROVED** — single-prime pairing, model at one prime. -/
theorem TB_LocalPairing_atPrime_143a1_proved :
    TB_LocalPairing_atPrime_143a1 :=
  fun _ _ =>
    ⟨ZMod 3, ZMod 3, inferInstance, inferInstance, TB_mulPairingZMod3,
      fun x hx => by
        have h1 := hx 1
        rwa [TB_mulPairingZMod3_apply, mul_one] at h1,
      fun y hy => by
        have h1 := hy 1
        rwa [TB_mulPairingZMod3_apply, one_mul] at h1⟩

/-- **(i-s4) PROVED** — recombination edge. NEITHER hypothesis is
    consumed: the conclusion is an independent existence package
    and is proved outright by the (i-b) model. Recorded per the
    fire's chain-listing discipline. -/
theorem TB_LocalPairing_halvesCombine_143a1_proved :
    TB_LocalPairing_halvesCombine_143a1 :=
  fun _ _ => TB_LocalTatePairing_143a1_proved

end Towers.BSD
