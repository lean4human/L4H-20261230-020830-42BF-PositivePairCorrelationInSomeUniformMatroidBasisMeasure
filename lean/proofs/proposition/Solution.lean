import Target

/-- The 48 bases of the binary matroid on eight elements whose columns are the four unit
vectors, the three vectors of weight three having a zero among the first three
coordinates in turn, and the all-ones vector. -/
def S8.bases : Finset (Finset (Fin 8)) :=
  {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 2, 6}, {0, 1, 2, 7}, {0, 1, 3, 4},
   {0, 1, 3, 5}, {0, 1, 3, 7}, {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 1, 6, 7}, {0, 2, 3, 4},
   {0, 2, 3, 6}, {0, 2, 3, 7}, {0, 2, 4, 5}, {0, 2, 5, 6}, {0, 2, 5, 7}, {0, 3, 4, 5},
   {0, 3, 4, 6}, {0, 3, 5, 6}, {0, 3, 5, 7}, {0, 3, 6, 7}, {0, 4, 5, 6}, {0, 5, 6, 7},
   {1, 2, 3, 5}, {1, 2, 3, 6}, {1, 2, 3, 7}, {1, 2, 4, 5}, {1, 2, 4, 6}, {1, 2, 4, 7},
   {1, 3, 4, 5}, {1, 3, 4, 6}, {1, 3, 4, 7}, {1, 3, 5, 6}, {1, 3, 6, 7}, {1, 4, 5, 6},
   {1, 4, 6, 7}, {2, 3, 4, 5}, {2, 3, 4, 6}, {2, 3, 4, 7}, {2, 3, 5, 6}, {2, 3, 5, 7},
   {2, 4, 5, 6}, {2, 4, 5, 7}, {3, 4, 5, 7}, {3, 4, 6, 7}, {3, 5, 6, 7}, {4, 5, 6, 7}}

def S8.IsBase (S : Set (Fin 8)) : Prop := ∃ B ∈ S8.bases, (B : Set (Fin 8)) = S

theorem S8.swap : ∀ X ∈ S8.bases, ∀ Y ∈ S8.bases, ∀ a ∈ X \ Y,
    ∃ b ∈ Y \ X, insert b (X.erase a) ∈ S8.bases := by
  decide +kernel

theorem S8.exchange : Matroid.ExchangeProperty S8.IsBase := by
  rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ a ha
  have ha' : a ∈ X \ Y := by
    rw [Finset.mem_sdiff]
    exact ⟨Finset.mem_coe.mp ha.1, fun h => ha.2 (Finset.mem_coe.mpr h)⟩
  obtain ⟨b, hb, hbase⟩ := S8.swap X hX Y hY a ha'
  rw [Finset.mem_sdiff] at hb
  refine ⟨b, ⟨Finset.mem_coe.mpr hb.1, fun h => hb.2 (Finset.mem_coe.mp h)⟩, ?_⟩
  refine ⟨insert b (X.erase a), hbase, ?_⟩
  rw [Finset.coe_insert, Finset.coe_erase]

def S8.M : Matroid (Fin 8) :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ S8.IsBase
    ⟨_, ({0, 1, 2, 3} : Finset (Fin 8)), by decide, rfl⟩ S8.exchange
    (fun _ _ => Set.subset_univ _)

theorem S8.count (T : Finset (Fin 8)) :
    gardenBases S8.M (T : Set (Fin 8)) = (S8.bases.filter (fun B => T ⊆ B)).card := by
  unfold gardenBases
  have h : {B : Set (Fin 8) | S8.M.IsBase B ∧ (T : Set (Fin 8)) ⊆ B} =
      (fun B : Finset (Fin 8) => (B : Set (Fin 8))) ''
        ((S8.bases.filter (fun B => T ⊆ B) : Finset (Finset (Fin 8))) :
          Set (Finset (Fin 8))) := by
    ext S
    constructor
    · rintro ⟨⟨B, hB, rfl⟩, hT⟩
      exact ⟨B, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hB, Finset.coe_subset.mp hT⟩), rfl⟩
    · rintro ⟨B, hB, rfl⟩
      have hB' := Finset.mem_filter.mp (Finset.mem_coe.mp hB)
      exact ⟨⟨B, hB'.1, rfl⟩, Finset.coe_subset.mpr hB'.2⟩
  rw [h, Set.ncard_image_of_injective _ Finset.coe_injective, Set.ncard_coe_finset]

theorem wishpool_solution : wishpool_target_prop := by
  refine ⟨8, S8.M, 3, 7, Set.mem_univ _, Set.mem_univ _, by decide, ?_⟩
  have h1 : ({3} : Set (Fin 8)) = (({3} : Finset (Fin 8)) : Set (Fin 8)) := by simp
  have h2 : ({7} : Set (Fin 8)) = (({7} : Finset (Fin 8)) : Set (Fin 8)) := by simp
  have h3 : ({3, 7} : Set (Fin 8)) = (({3, 7} : Finset (Fin 8)) : Set (Fin 8)) := by simp
  have h4 : (∅ : Set (Fin 8)) = ((∅ : Finset (Fin 8)) : Set (Fin 8)) := by simp
  rw [h3, h1, h2, h4, S8.count, S8.count, S8.count, S8.count]
  decide +kernel
