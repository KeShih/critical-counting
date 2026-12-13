import CriticalCounting.Fourier.SwitchDecoder

namespace CriticalCounting.Fourier.Switch

def ClauseSat {n : ℕ} (x : Cube n) (c : Clause n) : Prop :=
  ∃ l ∈ c, x l.1 = l.2

def normalizeClause {n : ℕ} : Clause n → Option (Clause n)
  | [(i,a),(j,b)] =>
      if i = j then if a = b then some [(i,a)] else none
      else some [(i,a),(j,b)]
  | c => some c

def normalize {n : ℕ} (F : Formula n) : Formula n :=
  F.filterMap normalizeClause

theorem normalizeClause_preserves {n : ℕ} (x : Cube n) (c : Clause n) :
    (match normalizeClause c with
    | none => True
    | some d => ClauseSat x d) ↔ ClauseSat x c := by
  rcases c with _ | ⟨⟨i,a⟩, cs⟩
  · rfl
  rcases cs with _ | ⟨⟨j,b⟩, rest⟩
  · rfl
  rcases rest with _ | ⟨z, zs⟩
  · by_cases h : i = j
    · subst j
      cases a <;> cases b <;> cases h : x i <;>
        simp [normalizeClause, ClauseSat, h]
    · simp [normalizeClause, h]
  · rfl

theorem normalizeClause_wellFormed {n : ℕ} (c d : Clause n)
    (hc : c.length ≤ 2) (h : normalizeClause c = some d) :
    d.length ≤ 2 ∧ (d.map Prod.fst).Nodup := by
  rcases c with _ | ⟨⟨i,a⟩, cs⟩
  · simp [normalizeClause] at h
    subst d
    simp
  rcases cs with _ | ⟨⟨j,b⟩, rest⟩
  · simp [normalizeClause] at h
    subst d
    simp
  rcases rest with _ | ⟨z, zs⟩
  · by_cases hij : i = j
    · subst j
      by_cases hab : a = b
      · simp [normalizeClause, hab] at h
        subst d
        simp
      · simp [normalizeClause, hab] at h
    · simp [normalizeClause, hij] at h
      subst d
      simp [hij]
  · simp only [List.length_cons] at hc
    omega

theorem normalize_preserves {n : ℕ} (x : Cube n) (F : Formula n) :
    (∀ c ∈ normalize F, ClauseSat x c) ↔ ∀ c ∈ F, ClauseSat x c := by
  induction F with
  | nil => simp [normalize]
  | cons c cs ih =>
    have ec := normalizeClause_preserves x c
    cases hn : normalizeClause c with
    | none =>
      rw [hn] at ec
      simp [normalize, hn, (ec.mp trivial), ← ih]
    | some d =>
      rw [hn] at ec
      simp [normalize, hn, ec, ← ih]

theorem normalize_wellFormed {n : ℕ} (F : Formula n) (hF : ∀ c ∈ F, c.length ≤ 2) :
    ∀ d ∈ normalize F, d.length ≤ 2 ∧ (d.map Prod.fst).Nodup := by
  intro d hd
  obtain ⟨c,hc,hn⟩ := List.mem_filterMap.mp hd
  exact normalizeClause_wellFormed c d (hF c hc) hn

end CriticalCounting.Fourier.Switch
