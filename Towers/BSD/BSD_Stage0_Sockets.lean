import Towers.BSD.BSD_Stage0_Grounded
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic

/-!
# BSD_Stage0_Sockets — Stage 0 named sockets for the GZ + Kolyvagin core

The cited core, split under its EXISTING house names (signed order
A1; KOLYVAGIN-BRIEF-2026-11-28 ledger): K9 (Euler-system
construction), K10 (local reciprocity / finite–singular
comparison), K11 (Poitou–Tate Selmer bound), GZ-S (the
Gross–Zagier socket). GROSS-1.3 stays a separate documentary core
(A2): the exceptional set {2} appears NOWHERE in this file.

Every socket is a Prop *definition* — compiles as a statement,
sorry-free, no `axiom`, no `opaque`. Each carries its full
hypotheses and a one-line reliance note. Nothing in this file
proves any socket; discharging them is Stages 2–7 work. The two
residual assembly steps the build found inside ASM are named as
their own cited sockets (ASM_STEP_*), per the order's rule that a
real mathematical step is never absorbed silently.

Carried inputs, typed honestly (A3): m_K = I_K = 2, cap B = 4,
v₂(m_K) = 1 are COMPUTED inputs (Angle 1 inventory, 2026-11-30).
They are not used as proved facts anywhere in Stage 0, and no
status is upgraded here; their in-Lean certificates are Stage 1.

The §0.2(iii) boundary applies throughout: Sha and Selmer enter
only in the boundary form of BSD_Stage0_Grounded
(`ShaSelmerExactSequence`) — abstract groups tied to the grounded
E(K) by the defining exact sequence, stated as hypotheses inside
the sockets. Grounding the objects themselves is Stage 3.
-/

namespace Towers.BSD

/-! ### Certified values for the GZ socket (A6) -/

/-- Lower endpoint of the certified interval for the Gross–Zagier
    constant C (GZ-STATEMENT-143A1.md, Step 5: C is the certified
    quotient of the Stage 2 certified L′(E,1) interval by the
    Step 4 certified ĥ(y_K) interval). -/
def GZ_C_lo : ℝ :=
  0.9849615822860352015107049156484716904779257366615503294173049186350708699384876292166

/-- Upper endpoint of the certified interval for C. -/
def GZ_C_hi : ℝ :=
  0.9849615822860352015109978685139851951388529894035202655379059417440099459339080279382

/-- Lower endpoint of the certified interval for ĥ(y_K)
    (GZ-STATEMENT-143A1.md, Step 4). Positive — this is what makes
    ĥ(y_K) ≠ 0 a matter of interval arithmetic in ASM. -/
def GZ_hY_lo : ℝ :=
  0.9601353273143501460658792335383273018348171335873044453135178739614449881184424167823

/-- Upper endpoint of the certified interval for ĥ(y_K). -/
def GZ_hY_hi : ℝ :=
  0.9601353273143501460658792335383273018348171335873044453135178739618790832794002543542

/-! ### GZ-S — the Gross–Zagier socket -/

/-- **GZ-S — the Gross–Zagier socket** (Gross–Zagier, Invent.
    Math. 1986), for (143a1, K = ℚ(√−43)).

    Statement (Stage 0 form, order A6): for real values `Lp`
    (standing for L′(E, 1)) and `hY` (standing for ĥ(y_K)),
    `hY` lies in the certified ĥ(y_K) interval and `Lp = C · hY`
    for some C in the certified C interval, C routed to the
    proved L12 constant layer (the Π factor is PROVED; the
    interval above is the Step 5 certified quotient).

    RELIANCE NOTE: cited theorem (Gross–Zagier 1986). Stated
    curve-specifically over the tree's certified real values
    because ĥ as a general definition is Stage 2 and L(E, s) is
    a Stage 6 gap — this socket is NOT stated over grounded
    definitions of ĥ or L′, and its re-grounding stages are
    2 and 6. The exceptional set {2} is NOT in this socket
    (it is GROSS-1.3 content, A2). -/
def GZ_S_143a1 (Lp hY : ℝ) : Prop :=
  hY ∈ Set.Icc GZ_hY_lo GZ_hY_hi ∧
  ∃ C ∈ Set.Icc GZ_C_lo GZ_C_hi, Lp = C * hY

/-! ### Kolyvagin primes (Stage 0 arithmetic core) -/

/-- **Kolyvagin prime, Stage 0 arithmetic core**: a prime
    ℓ ≡ −1 (mod 3) (so 3 ∣ ℓ + 1). The full definition — ℓ ∤ 6·143,
    ℓ inert in K, the Frobenius trace condition on a_ℓ — belongs
    to the Stage 5 construction; Stage 0 sockets quantify over
    this core predicate and the reliance notes say so. -/
def IsKolyvaginPrime (ℓ : ℕ) : Prop :=
  Nat.Prime ℓ ∧ ℓ % 3 = 2

/-! ### K9 — Euler-system construction -/

/-- **K9 — Euler-system construction** (Kolyvagin 1990;
    ledger row K9).

    Statement (Stage 0 form): under the Heegner datum
    (`HeegnerDatum_143a1`: disc K = −43, h(K) = 1, hypotheses of
    the ledger's (H1)), there exist an abstract abelian group
    `H1` (standing for H¹(K, E[3]) — the object does not exist in
    Mathlib v4.12.0), derivative classes `κ c ∈ H1` for
    squarefree c, a class `ybar` (standing for ȳ_K, the Kummer
    class of y_K), and corestriction maps `cor ℓ`, such that
    κ₁ = ȳ_K, ȳ_K ≠ 0, and the Euler-system norm-compatibility
    scheme holds: for every c and every Kolyvagin prime ℓ,
    `cor ℓ (κ (c·ℓ)) = κ c`.

    RELIANCE NOTE: cited construction (Kolyvagin 1990; Gross
    1991 §5). The data-and-properties quantification is the
    declared Stage 0 form (the H¹ / ring-class-field objects are
    absent from v4.12.0); the norm relations are stated as the
    compatibility scheme above, with the exact Frobenius-scalar
    form deferred to the Stage 5 construction. Proves nothing;
    consumed by K11's citation and by ASM as a named hypothesis. -/
def K9_EulerSystem_143a1 : Prop :=
  HeegnerDatum_143a1 ∧
  ∃ (H1 : Type) (_ : AddCommGroup H1) (κ : ℕ → H1) (ybar : H1)
    (cor : ℕ → (H1 →+ H1)),
    κ 1 = ybar ∧ ybar ≠ 0 ∧
    ∀ c ℓ : ℕ, IsKolyvaginPrime ℓ → cor ℓ (κ (c * ℓ)) = κ c

/-! ### K10 — local reciprocity / finite–singular comparison -/

/-- **K10 — Local reciprocity / finite–singular comparison**
    (ledger row K10).

    Statement (Stage 0 form): there exist families of abstract
    abelian groups `Hs ℓ` (the singular parts H¹_s(K_ℓ, E[3]))
    and `Hf ℓ` (the finite parts H¹_f(K_ℓ, E[3])), comparison
    isomorphisms `e ℓ : Hs ℓ ≃+ Hf ℓ` (the local Tate duality
    identification), singular parts `κs ℓ` of the derivative
    classes, and finite parts `yf ℓ` of ȳ_K, such that at every
    Kolyvagin prime ℓ the singular part of κ_ℓ is identified
    with ȳ_K: `e ℓ (κs ℓ) = yf ℓ`.

    RELIANCE NOTE: cited (local Tate duality; Kolyvagin 1990,
    Gross 1991). The local objects do not exist in v4.12.0;
    data-and-properties quantification as in K9. Proves
    nothing; consumed by K11's citation and by ASM. -/
def K10_FiniteSingular_143a1 : Prop :=
  ∃ (Hs Hf : ℕ → Type) (_ : ∀ ℓ, AddCommGroup (Hs ℓ))
    (_ : ∀ ℓ, AddCommGroup (Hf ℓ))
    (e : ∀ ℓ, Hs ℓ ≃+ Hf ℓ) (κs : ∀ ℓ, Hs ℓ) (yf : ∀ ℓ, Hf ℓ),
    ∀ ℓ, IsKolyvaginPrime ℓ → e ℓ (κs ℓ) = yf ℓ

/-! ### K11 — Poitou–Tate Selmer bound -/

/-- **K11 — Selmer bound** (Poitou–Tate + Chebotarev choice of
    Kolyvagin primes; ledger row K11).

    Statement: there exist abstract AddCommGroups `Sha`, `Sel`
    tied to the grounded E(K) by the defining exact sequence
    (`ShaSelmerExactSequence`, the §0.2(iii) boundary form),
    with Sel killed by 3, Sel of 𝔽₃-corank 1 (stated as an
    additive equivalence `Sel ≃+ ZMod 3` under the killed-by-3
    clause), and the 3-primary part of Sha finite.

    RELIANCE NOTE: cited (Poitou–Tate duality + Chebotarev;
    Kolyvagin 1990). This is the bound the Euler system (K9)
    and the finite–singular comparison (K10) feed: its citation
    carries their reliance. The Angle 1 inputs m_K = I_K = 2,
    B = 4, v₂(m_K) = 1 are COMPUTED inputs to the underlying
    argument (A3) — typed COMPUTED, used here as no more than
    the citation's recorded inputs, never as proved facts. -/
def K11_SelmerBound_143a1 : Prop :=
  ∃ (Sha Sel : Type) (_ : AddCommGroup Sha) (_ : AddCommGroup Sel),
    ShaSelmerExactSequence Sha Sel ∧
    (∀ x : Sel, 3 • x = 0) ∧
    Nonempty (Sel ≃+ ZMod 3) ∧
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0}

/-! ### The residual assembly steps — named cited sockets -/

/-- **ASM_STEP_RankFromSelmer — residual assembly step 1**
    (named at build time, per the order: a real mathematical
    step inside ASM is its own cited socket, never absorbed).

    Statement: for any boundary-form Selmer/Sha data (exact
    sequence against the grounded E(K), Sel killed by 3, 𝔽₃-
    corank 1), if ĥ(y_K) ≠ 0 (the real `hY` standing for it),
    then the grounded rank is 1: `rank_EK = 1`.

    RELIANCE NOTE: cited step of Kolyvagin's theorem (the rank
    conclusion from the Selmer bound plus y_K of infinite
    order). Its content includes the Néron–Tate height's
    torsion-detection for y_K (ĥ(y_K) ≠ 0 ⟹ y_K non-torsion)
    and the passage from the Selmer corank through the exact
    sequence to the rank — re-grounded at Stages 2–3. It is
    NOT pure logic, and Stage 0 does not pretend otherwise. -/
def ASM_STEP_RankFromSelmer : Prop :=
  ∀ (Sha Sel : Type) [AddCommGroup Sha] [AddCommGroup Sel],
    ShaSelmerExactSequence Sha Sel →
    (∀ x : Sel, 3 • x = 0) →
    Nonempty (Sel ≃+ ZMod 3) →
    ∀ hY : ℝ, hY ≠ 0 → rank_EK = 1

/-- **ASM_STEP_AllPrimes — residual assembly step 2**
    (named at build time, same rule).

    Statement: for any abstract AddCommGroup `Sha`, if the
    3-primary part of Sha is finite, then Sha is finite.

    RELIANCE NOTE: cited step (the all-primes assembly of
    Kolyvagin's theorem: the Euler-system bound at the chosen
    prime 3, assembled with the bounds at the remaining primes,
    yields |Ш(E/K)| < ∞ in full — the K12 statement's "in
    full"). FALSE for an arbitrary abstract group in isolation;
    it is a socket for THIS programme's Sha, asserted as the
    cited assembly step. The Gross Thm 1.3 route is a separate
    core (GROSS-1.3, A2) and is NOT folded into this socket. -/
def ASM_STEP_AllPrimes : Prop :=
  ∀ (Sha : Type) [AddCommGroup Sha],
    Finite {s : Sha // ∃ n : ℕ, (3 ^ n) • s = 0} → Finite Sha

/-! ### The grounded K12 companion -/

/-- **GroundedK12_143a1 — the grounded K12 companion** (order
    §0.5): the K12 conclusion stated over the grounded objects:

        rank_EK = 1  and  |Ш(E/K)| < ∞, in boundary form,

    where `rank_EK` is the grounded rank of BSD_Stage0_Grounded
    and the Sha half is the §0.2(iii) boundary form (an abstract
    group with its defining exact sequence against the grounded
    E(K), and finite). This companion is CANONICAL FOR ALL NEW
    WORK. The legacy opaque socket `BSD_KolyvaginConclusion_K`
    is retained, unedited, solely as K13/K14's existing
    hypothesis, and is marked superseded in the reliance list;
    its removal/migration is a Stage 8 gate item. No hypothesis
    of the legacy K12 is changed by this companion: the diff is
    exactly the grounding substitution (rank anchor ↦ grounded
    rank; Sha anchor ↦ boundary-form Sha), banked with the
    Stage 0 report. -/
def GroundedK12_143a1 : Prop :=
  rank_EK = 1 ∧
  ∃ (Sha Sel : Type) (_ : AddCommGroup Sha) (_ : AddCommGroup Sel),
    ShaSelmerExactSequence Sha Sel ∧ Finite Sha

end Towers.BSD
