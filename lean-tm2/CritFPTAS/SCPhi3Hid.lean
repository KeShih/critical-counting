import CritFPTAS.SCPhi2Hid

/-!
# D6 round 3: the status-table key (`SCPhi3Hid`)

Obligation `d6phi3`.  Design log: `reports/SCPHI3-design.md`.  Versioned definitions alongside v2
`SCPhi2Hid` (never edited).  This module is **sorry-free**.

## D3-7 (D6-LV1): `stKey`, enforced by typing

LEVELS-VERDICT §5.2 D6-LV1: "Status uniforms (including the auxiliary promotion randomness) are
indexed by **(issuing vertex, slot, terminal incidence, copy)**, shared across depths r and window
guesses, and fixed before σ. The potential-label lists carry the copy index"; PROBE3-SYNTHESIS §2.5:
"It is **not enforced by typing**. `HidIdx.St` is an abstract finite type with only `stDart` … An
instantiation that put a depth or window coordinate into `St` would give independent statuses per
depth, which is exactly what breaks `hA3pt` (LEVELS X5). **Freeze:** an injective key
`stKey : St → V × (V×V) × Fin d × (V×V) × Fin (C+1)`, with no depth or window coordinate, and a clause
that every status read in D6-VALS and in the levels records goes through `stKey`"; `cover.md:7`:
"Table entries for status tests can be indexed by issuing pivot, incoming dart, slot, terminal
occurrence and a bounded copy number".

Here the status-table index **is** a finite set of keys: `HidIdx3.keys : Finset (StKey V d C)` with
`StKey V d C = V × (V × V) × Fin d × (V × V) × Fin (C + 1)` (issuing vertex, incoming dart, slot,
terminal occurrence, copy).  The v2 index `HidIdx3.toV2` takes `St := {k // k ∈ keys}`, so
* `stKey = Subtype.val` is injective (`stKey_injective`) and the key type has **no depth or window
  coordinate, by typing**;
* the terminal occurrence read by the status law **is** the key's terminal coordinate (`stDart` of
  `toV2` is a projection of the key): the promotion randomness `h(u_{va})` of an entry reads the cube
  at the key's terminal occurrence only (`promAt`, `statusLaw_key`), and the thresholds are indexed
  by the keys;
* every status and threshold read goes through the key (`statusAt`, `thAt`; `status_eq_statusAt`,
  `thresholds_eq_thAt`), so two reads at different depths or windows with the same key read the same
  uniform.
D6-HID v3 is the v2 law `Hid2.muPhi2` at the index `X.toV2` (unchanged law).

**Coupling owed by d6phi2 (LOW-5, `copyD ↔ St`)**, now supplied: the status entry of a D row at pivot
`v` and slot `x` with incoming dart `e` and terminal occurrence `q` is the key
`(v, e, x, q, copyD v x)` (`stOfD`; D-8: "copy index by (pivot, slot)"; `stOfD_key`).

Reused: `Hid2.HidIdx`, `Hid2.Hid`, `Hid2.status`, `Hid2.thresholds`, `Hid2.statusLaw`,
`Hid2.muPhi2` (`SCPhi2Hid`); Mathlib `Subtype.val_injective`, `Finset.Subtype.fintype`.
-/

namespace CritFPTAS.SC.Phi

namespace Hid3

open Finset

variable {V : Type} [DecidableEq V] {d : ℕ}

/-- **The status-table key** (`cover.md:7`): (issuing vertex, incoming dart, slot, terminal
occurrence, copy `≤ C`).  No depth, window or time coordinate. -/
abbrev StKey (V : Type) (d C : ℕ) := V × (V × V) × Fin d × (V × V) × Fin (C + 1)

/-- The continuous part `(u, ρ, θ)` of the hidden data (any v2 index). -/
def cont (K : PhiConst2) (X : Hid2.HidIdx V d) (η : Hid2.Hid K X) : Hid2.Cont V X.St := η.2.2.2.2

/-- **The index data of the hidden variables, version 3**: as v2 `Hid2.HidIdx`, with the status-table
index given as a finite set of **keys** (D3-7). -/
structure HidIdx3 (V : Type) (d : ℕ) where
  Ccopy : ℕ
  /-- the status-table entries, as keys (issuing vertex, incoming dart, slot, terminal occurrence,
  copy) -/
  keys : Finset (StKey V d Ccopy)
  copyD : V → Fin d → Fin (Ccopy + 1)
  Ard : Finset ℕ
  JZ : ℕ → Finset ℕ
  ℓZ : ℕ → ℕ
  rdIss : ℕ → V
  emIss : ℕ → V

namespace HidIdx3

variable (X : HidIdx3 V d)

/-- **The v2 index of a v3 index**: the status-table entries are the keys themselves, and the
terminal occurrence read by the status law is the key's terminal coordinate. -/
def toV2 : Hid2.HidIdx V d where
  St := {k : StKey V d X.Ccopy // k ∈ X.keys}
  dSt := fun a b => decidable_of_iff (a.1 = b.1) Subtype.ext_iff.symm
  stDart := fun k => k.1.2.2.2.1
  Ccopy := X.Ccopy
  copyD := X.copyD
  Ard := X.Ard
  JZ := X.JZ
  ℓZ := X.ℓZ
  rdIss := X.rdIss
  emIss := X.emIss

/-- **`stKey`** (D3-7): the key of a status-table entry. -/
def stKey : X.toV2.St → StKey V d X.Ccopy := Subtype.val

/-- `stKey` is injective (**proved**): distinct entries have distinct keys, so no hidden depth or
window coordinate can separate two entries with the same key. -/
theorem stKey_injective : Function.Injective X.stKey := Subtype.val_injective

/-- The issuing vertex of an entry. -/
def issV (i : X.toV2.St) : V := (X.stKey i).1

/-- The incoming dart of an entry. -/
def inDart (i : X.toV2.St) : V × V := (X.stKey i).2.1

/-- The slot of an entry. -/
def slot (i : X.toV2.St) : Fin d := (X.stKey i).2.2.1

/-- The terminal occurrence of an entry. -/
def term (i : X.toV2.St) : V × V := (X.stKey i).2.2.2.1

/-- The copy of an entry. -/
def copy (i : X.toV2.St) : Fin (X.Ccopy + 1) := (X.stKey i).2.2.2.2

/-- The status law reads the cube at the key's terminal occurrence (**proved**, by definition). -/
theorem stDart_eq_term (i : X.toV2.St) : X.toV2.stDart i = X.term i := rfl

/-- **The promotion probability of a key** (`projection.md:104`: "promote the cut to `a`
independently with probability `h(u_{va})`"): it reads the cube at the key's terminal occurrence
only. -/
noncomputable def promAt (K : PhiConst2) (u : V × V → ℝ) (k : StKey V d X.Ccopy) : ℝ :=
  K.hProm (u k.2.2.2.1)

/-- **The status law of D6-HID at a v3 index reads the promotion randomness through the keys**
(**proved**, by definition). -/
theorem statusLaw_key (K : PhiConst2) (u : V × V → ℝ) (s : X.toV2.St → Bool) :
    Hid2.statusLaw K.hProm X.toV2.stDart u s =
      ∏ i, if s i then X.promAt K u (X.stKey i) else 1 - X.promAt K u (X.stKey i) := rfl

/-- **The status of a key** (D3-7: "every status read goes through `stKey`"): the status of the entry
with that key, and `false` at a key that is not an entry. -/
def statusAt (K : PhiConst2) (η : Hid2.Hid K X.toV2) (k : StKey V d X.Ccopy) : Bool :=
  if h : k ∈ X.keys then Hid2.status K X.toV2 η ⟨k, h⟩ else false

/-- **The threshold of a key** (the thresholds are indexed as the status table). -/
noncomputable def thAt (K : PhiConst2) (η : Hid2.Hid K X.toV2) (k : StKey V d X.Ccopy) : ℝ :=
  if h : k ∈ X.keys then Hid2.thresholds K X.toV2 η ⟨k, h⟩ else 0

/-- Every status read is a read through the key (**proved**). -/
theorem status_eq_statusAt (K : PhiConst2) (η : Hid2.Hid K X.toV2) (i : X.toV2.St) :
    Hid2.status K X.toV2 η i = X.statusAt K η (X.stKey i) := by
  unfold statusAt stKey
  rw [dif_pos i.2]
  rfl

/-- Every threshold read is a read through the key (**proved**). -/
theorem thresholds_eq_thAt (K : PhiConst2) (η : Hid2.Hid K X.toV2) (i : X.toV2.St) :
    Hid2.thresholds K X.toV2 η i = X.thAt K η (X.stKey i) := by
  unfold thAt stKey
  rw [dif_pos i.2]
  rfl

/-- **The status entry of a D row** (LOW-5 coupling `copyD ↔ St`; D-8: "copy index by (pivot,
slot)"): at pivot `v`, incoming dart `e`, slot `x` and terminal occurrence `q`, the entry with key
`(v, e, x, q, copyD v x)`, if it is an entry. -/
def stOfD (v : V) (e : V × V) (x : Fin d) (q : V × V) : Option X.toV2.St :=
  if h : ((v, e, x, q, X.copyD v x) : StKey V d X.Ccopy) ∈ X.keys then some ⟨_, h⟩ else none

/-- The D-row entry has the key `(v, e, x, q, copyD v x)` (**proved**). -/
theorem stOfD_key {v : V} {e : V × V} {x : Fin d} {q : V × V} {i : X.toV2.St}
    (h : X.stOfD v e x q = some i) : X.stKey i = (v, e, x, q, X.copyD v x) := by
  unfold stOfD at h
  split_ifs at h with hk
  cases h
  rfl

/-- **D6-HID, version 3**: the v2 joint law at the v3 index (the law is unchanged). -/
noncomputable def muPhi3 [Fintype V] (K : PhiConst2) (P : DirectedProblem V d) :
    MeasureTheory.Measure (Hid2.Hid K X.toV2) :=
  Hid2.muPhi2 K P X.toV2

end HidIdx3

end Hid3

end CritFPTAS.SC.Phi
