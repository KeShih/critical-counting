import CritFPTAS.ContactAsmDefsNodes

/-!
# CONTACT-ASM node CA-I `tidxL_spec` (proved)

Frozen statement: `ContactAsmNodes.lean` (`P_tidxL_spec`, ContactAsmDefsNodes.lean). Reuses
`CITN.N.centre_hs_lettersQ_nodup` (citnN_centre_hs.lean:74) and `KEnum.mem_lettersQ`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.ContactAsm.N

open CritFPTAS.I4 CritFPTAS.KEnum

variable {d : ℕ}

theorem sigL_nodup (n : Bool → ℕ) : (sigL n).Nodup := by
  unfold sigL
  refine List.nodup_flatMap.2 ⟨fun c _ => (List.nodup_finRange _).map fun a b h => ?_, ?_⟩
  · simpa using h
  · refine List.pairwise_cons.2 ⟨fun c hc => ?_, List.pairwise_singleton _ _⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    subst hc
    simp [List.disjoint_left]

theorem mem_sigL (n : Bool → ℕ) (q : Σ c : Bool, Fin (n c)) : q ∈ sigL n := by
  rcases q with ⟨c, j⟩
  cases c <;> simp [sigL]

theorem nodup_flatMap_letters {α : Type*} (f : Letter d → List α) (hf : ∀ ℓ, (f ℓ).Nodup)
    (hdisj : ∀ ℓ ℓ', ℓ ≠ ℓ' → (f ℓ).Disjoint (f ℓ')) : ((lettersQ d).flatMap f).Nodup :=
  List.nodup_flatMap.2 ⟨fun ℓ _ => hf ℓ,
    (CITN.N.centre_hs_lettersQ_nodup d).pairwise_of_forall_ne fun ℓ _ ℓ' _ h => hdisj ℓ ℓ' h⟩

/-- **CA-I.** -/
theorem tidxL_spec : P_tidxL_spec (d := d) := by
  intro V _ Lv x t
  constructor
  · unfold tidxL
    refine List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2 ⟨List.nodup_append.2
      ⟨?_, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · exact (sigL_nodup _).map fun a b h => by simpa using h
    · exact (sigL_nodup _).map fun a b h => by simpa using h
    · intro a ha b hb; simp only [List.mem_map] at ha hb
      obtain ⟨_, _, rfl⟩ := ha; obtain ⟨_, _, h⟩ := hb; cases h; simp
    · exact nodup_flatMap_letters _ (fun ℓ => (sigL_nodup _).map fun a b h => by simpa using h)
        fun ℓ ℓ' hne => by
          simp only [List.disjoint_left, List.mem_map]
          rintro _ ⟨q, _, rfl⟩ ⟨q', _, h⟩
          simp only [Sum.inr.injEq, Sum.inl.injEq, Prod.mk.injEq] at h
          exact hne h.1.symm
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha hb
      rcases ha with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> obtain ⟨_, _, _, _, h⟩ := hb <;> cases h <;> simp
    · exact (sigL_nodup _).map fun a b h => by simpa using h
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha hb
      obtain ⟨_, _, h⟩ := hb
      rcases ha with (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩ <;> cases h <;> simp
    · exact nodup_flatMap_letters _ (fun ℓ => (sigL_nodup _).map fun a b h => by simpa using h)
        fun ℓ ℓ' hne => by
          simp only [List.disjoint_left, List.mem_map]
          rintro _ ⟨q, _, rfl⟩ ⟨q', _, h⟩
          simp only [Sum.inr.injEq, Prod.mk.injEq] at h
          exact hne h.1.symm
    · intro a ha b hb
      simp only [List.mem_append, List.mem_map, List.mem_flatMap] at ha hb
      obtain ⟨_, _, _, _, h⟩ := hb
      rcases ha with ((⟨_, _, rfl⟩ | ⟨_, _, rfl⟩) | ⟨_, _, _, _, rfl⟩) | ⟨_, _, rfl⟩ <;> cases h <;> simp
  · intro i
    unfold tidxL
    rcases i with q | q | ⟨ℓ, q⟩ | q | ⟨ℓ, q⟩ <;>
      simp [mem_sigL, KEnum.mem_lettersQ]

end CritFPTAS.ContactAsm.N
