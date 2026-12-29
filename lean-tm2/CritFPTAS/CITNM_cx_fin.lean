import CritFPTAS.CITNM_cx_params

/-! CN-M2. Callback price and engine time for gamTM (CITNMDefs.lean:182–212,420–448). -/

set_option maxHeartbeats 400000
set_option linter.unusedSectionVars false

namespace CritFPTAS.CITNM.cx

open CriticalCounting.Ising.Cost CriticalCounting.Ising.Cost.TimeM CriticalCounting.Walks.Cost
open CriticalCounting.Walks.Solve (readM)
open CritFPTAS.EngA CritFPTAS.KLA CritFPTAS.KEnum CritFPTAS.CITN

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ}

variable {S a b c x y : ℕ}

theorem Bd.ncmp (hx : Bd S x a) (hy : Bd S y b) :
    Bd S (sizeN x + sizeN y + 1) (a + b + 1 + 1 + 1) := (hx.bits.add hy.bits).plus 1

theorem Bd.product {u v : ℚ} (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    QB S (mulQ u v) ((a + b + 1 + 1 + 1) * 2 + (a + b + 1) + 1) :=
  (hu.arith hv).add (hu.qmul hv)

theorem Bd.ratio {u v : ℚ} (hu : Bd S (sizeQ u) a) (hv : Bd S (sizeQ v) b) :
    QB S (divQ u v) ((a + b + 1 + 1 + 1) * 2 + (a + b + 1) + 1) :=
  (hu.arith hv).add (hu.qdiv hv)

theorem qstep {m : TimeM ℚ} {f : ℚ → TimeM ℚ} (h : QB S m a)
    (k : ∀ x, Bd S (sizeQ x) a → QB S (f x) b) : QB S (m >>= f) (a + b + 1) :=
  h.tm.qbind (k _ h.sz)

theorem qif {p : Prop} [Decidable p] {m n : TimeM ℚ} (hm : QB S m a) (hn : QB S n b) :
    QB S (if p then m else n) (a + b) := by
  split
  · exact hm.up (Nat.le_add_right _ _)
  · exact hn.up (Nat.le_add_left _ _)

theorem qif0 {p : Prop} [Decidable p] {m : TimeM ℚ} (hm : QB S m a) :
    QB S (if p then m else pure 0) a := by
  split
  · exact hm
  · exact qzero hm.two _

theorem col_bound (a b : ℕ) : ∃ e : ℕ, ∀ {S : ℕ} {q : Par} {N : ℕ},
    ParBd S q a → Bd S N b → QB S (colFM q.θ q.B q.J N) e := by
  apply Exists.intro
  intro S q N hq hn
  have h1 := oneQ hn.two
  have hx := h1.qadd hq.th
  have hp := (hn.mul (((hn.plus 1).mul hx |>.plus 3).pow 2)).sub (powQ_time _ _)
  unfold colFM
  apply Bd.qbind
  · exact hn.ncmp hq.j
  apply qif0
  apply Bd.qbind
  · exact h1.arith hq.th
  apply Bd.qbind
  · exact hp
  rw [show (addQ 1 q.θ).val = 1 + q.θ from rfl, powQ_val]
  exact (hx.qpow hn).ratio hq.bs

theorem graph_price (d : ℕ) (hv : Bd S (Fintype.card V) 1) :
    Bd S (gT V d) ((1 + 1 + 1) * 2 + (d + 2) * 2) :=
  ((hv.plus 1).pow 2).mul ((num hv.two (d + 2)).pow 2)

theorem gam_tail (a b c : ℕ) : ∃ e : ℕ, ∀ {S J : ℕ} {θ B : ℚ} {x : ℚ} {u : TimeM Bool}
    {j : ℕ}, Bd S u.time a → Bd S (sizeQ x) b → QB S (colFM θ B J j) c →
    QB S (do
      let eb ← u
      let z ← if eb then colFM θ B J j else pure 0
      mulQ x z) e := by
  apply Exists.intro
  intro S J θ B x u j hu hx hz
  apply Bd.qbind
  · exact hu
  apply qif
  · apply qstep
    · exact hz
    exact fun _ ht => hx.product ht
  apply Bd.qbind
  · exact num hu.two 0
  exact hx.product (zeroQ hu.two)

theorem gamFin_bound (d a b c : ℕ) : ∃ e : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
    {S : ℕ} {q : Par} {K : ℕ} (pred : Option V) (cur y : V) (ℓ : Letter d) (last : Bool)
    (δa : Option (Option V × V)) (Da : List (V × MoveType V d)) (δb : Option (Option V × V))
    (nR : ℕ) (u : CSt V q.J K), Bd S (Fintype.card V) 1 → ParBd S q a → Bd S K b →
    nR ≤ K → Bd S Da.length c →
    QB S (gamFinM q.θ q.B q.J K pred cur y ℓ last δa Da δb nR u) e := by
  obtain ⟨e1, col1⟩ := col_bound a (a + 2 + 1 + 1 + 1)
  obtain ⟨e2, col2⟩ := col_bound a (a + 2 + 1)
  obtain ⟨ex, tx⟩ := gam_tail (2 + ((1 + 1 + 1) * 2 + (d + 2) * 2) + 1 + 1)
    ((2 + a + 1 + 1 + 1) * 2 + (2 + a + 1) + 1) e2
  obtain ⟨ey, ty⟩ := gam_tail (2 + ((1 + 1 + 1) * 2 + (d + 2) * 2) + 1 + 1) e1 e2
  obtain ⟨ez, tz⟩ := gam_tail (2 + ((1 + 1 + 1) * 2 + (d + 2) * 2) + 1 + 1) 1 e2
  apply Exists.intro
  intro V _ _ S q K pred cur y ℓ last δa Da δb nR u hv hq hK hnR hDa
  obtain ⟨w, i, j, t⟩ := u
  have hi := (hq.j.plus 2).sub i.isLt.le
  have hj := (hq.j.plus 2).sub j.isLt.le
  have ht := (hK.plus 2).sub t.isLt.le
  have hg := graph_price d hv
  have hw := (hg.times 2).plus 1
  have hcost := (hg.times 3).plus 1
  have hany := ((hDa.mul (hcost.plus 1)).plus 1).sub
    (anyL_time_le (eqC (ceT V d) (cur,(pred,ℓ))) (c := ceT V d) (fun _ => le_rfl) Da)
  unfold gamFinM
  apply Bd.qbind
  · exact hw
  apply Bd.qbind
  · exact ht.ncmp (hK.sub hnR)
  apply qif0
  apply qif
  · apply qstep
    · exact (oneQ hv.two).ratio hq.bs
    intro x hx
    apply tx
    · exact hw
    · exact hx
    exact col2 hq hj
  apply Bd.qbind
  · exact hw
  apply qif
  · apply Bd.qbind
    · exact hany
    have hm (b : Bool) := (num hv.two 1).sub (show (if b then 1 else 0) ≤ 1 by split <;> omega)
    apply Bd.qbind
    · exact hi.ncmp (hm _)
    apply qstep
    · exact col1 hq (hi.add (hm _))
    intro x hx
    apply ty
    · exact hw
    · exact hx
    exact col2 hq hj
  apply Bd.qbind
  · exact num hv.two 0
  apply tz
  · exact hw
  · exact zeroQ hv.two
  exact col2 hq hj

end CritFPTAS.CITNM.cx
