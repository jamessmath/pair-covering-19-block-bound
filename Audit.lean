import C71

namespace Review

def possible (v k b : ℕ) : Prop :=
  ∃ blocks : Fin b → Finset (Fin v), (∀ i, (blocks i).card = k) ∧
    ∀ x y : Fin v, x ≠ y → ∃ i, x ∈ blocks i ∧ y ∈ blocks i

theorem family (s : ℕ) (hs : 0 < s) : IsLeast {b : ℕ | possible (s*71) (s*19) b} 19 := by
  obtain ⟨yes,no⟩ := General.family_C71_19 s hs
  exact ⟨yes, fun b h => le_of_not_gt fun lt => no b lt h⟩

theorem finite_case : IsLeast {b : ℕ | possible 71 19 b} 19 := by
  simpa using family 1 (by decide)

theorem bound (v k b : ℕ) (hk : 2 ≤ k) (hkv : k < v) (h : 56*k ≤ 15*v)
    (c : possible v k b) : 19 ≤ b :=
  le_of_not_gt fun lt => General.barrier19 hk hkv h b lt c

end Review

#print axioms General.Covers
#print axioms General.Feasible
#print axioms General.degree
#print axioms General.inc
#print axioms General.excess
#print axioms General.inc_sum
#print axioms General.block_sum
#print axioms General.total_degree
#print axioms General.excess_diag
#print axioms General.excess_sum
#print axioms General.excess_nonneg
#print axioms General.partner_bound
#print axioms General.degree_two_le
#print axioms General.kernel_direction
#print axioms General.sparse_weights
#print axioms General.normalized_support
#print axioms General.excess_unit
#print axioms General.load_identities
#print axioms General.pair_le_sum
#print axioms General.degree_cap
#print axioms General.type_counts
#print axioms General.barrier19
#print axioms General.common_bit
#print axioms General.pairs_of_masks
#print axioms General.C71_19.rows
#print axioms General.C71_19.table_valid
#print axioms General.C71_19.labels
#print axioms General.C71_19.witness
#print axioms General.C71_19.block_sizes
#print axioms General.C71_19.masks
#print axioms General.C71_19.mask
#print axioms General.C71_19.mask_bound
#print axioms General.C71_19.mask_valid
#print axioms General.C71_19.mask_meet
#print axioms General.C71_19.label_pairs
#print axioms General.C71_19.witness_covers
#print axioms General.C71_19.upper
#print axioms General.blowUp
#print axioms General.blowUp_mem
#print axioms General.blowUp_covers
#print axioms General.scale_upper
#print axioms General.family_barrier
#print axioms General.family_C71_19
#print axioms General.exact_C71_19
#print axioms Review.possible
#print axioms Review.family
#print axioms Review.finite_case
#print axioms Review.bound
