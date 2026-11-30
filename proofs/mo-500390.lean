import OMAStatements.S_mo_500390

namespace OMA.S_mo_500390

open TopologicalSpace PrimeSpectrum Set

variable {R : Type*} [CommRing R]

/-- The distinguished open, with its compactness bundled. -/
private def D (g : R) : CompactOpens (PrimeSpectrum R) :=
  ⟨⟨basicOpen g, isCompact_basicOpen g⟩, isOpen_basicOpen⟩

private theorem coe_sup_D (s : Finset R) :
    (↑(s.sup D) : Set (PrimeSpectrum R)) = (zeroLocus (s : Set R))ᶜ := by
  rw [CompactOpens.coe_finsetSup]
  ext p
  simp only [mem_iUnion, SetLike.mem_coe, mem_compl_iff, mem_zeroLocus, not_subset, exists_prop]
  rfl

private theorem sup_eq_iff_radical_eq (s t : Finset R) :
    s.sup D = t.sup D ↔ (Ideal.span (s : Set R)).radical = (Ideal.span (t : Set R)).radical := by
  rw [SetLike.ext'_iff, coe_sup_D, coe_sup_D, ← zeroLocus_eq_iff, zeroLocus_span, zeroLocus_span]
  exact compl_injective.eq_iff

private theorem exists_sup_D (U : CompactOpens (PrimeSpectrum R)) :
    ∃ s : Finset R, s.sup D = U := by
  obtain ⟨s, hs⟩ := isCompact_isOpen_iff.mp ⟨U.isCompact, U.isOpen⟩
  exact ⟨s, CompactOpens.ext ((coe_sup_D s).trans hs)⟩

private theorem isUnit_of_D_full {x : R} (h : (D x : Set (PrimeSpectrum R)) = univ) : IsUnit x := by
  by_contra hn
  obtain ⟨m, hm, hxm⟩ := exists_max_ideal_of_mem_nonunits (show x ∈ nonunits R from hn)
  let p : PrimeSpectrum R := ⟨m, hm.isPrime⟩
  have hp : p ∈ (D x : Set (PrimeSpectrum R)) := h ▸ mem_univ p
  exact hp hxm

/-- The spectrum of the localization maps onto D(f). If D(f) is coprime, the cover
by the images of D(x) and D(1-x) forces one of x and 1-x to be a unit.
Conversely, the closed point of a local ring belongs to no proper open neighborhood. -/
private theorem coprime_D_iff_local (f : R) :
    SupIrred (D f) ↔ IsLocalRing (Localization.Away f) := by
  let S := Localization.Away f
  let e := comap (algebraMap R S)
  have he : Topology.IsOpenEmbedding e := localization_away_isOpenEmbedding S f
  have hr : range e = (D f : Set (PrimeSpectrum R)) := localization_away_comap_range S f
  constructor
  · intro hf
    have hne : (D f : Set (PrimeSpectrum R)).Nonempty := by
      apply Set.nonempty_iff_ne_empty.mpr
      intro h
      exact hf.ne_bot (CompactOpens.ext h)
    rw [← hr] at hne
    obtain ⟨_, p, rfl⟩ := hne
    let _ : Nontrivial S := p.nontrivial
    let F (V : CompactOpens (PrimeSpectrum S)) := V.map e he.continuous he.isOpenMap
    have full : F ⊤ = D f := by
      apply CompactOpens.ext
      change e '' univ = _
      rw [image_univ, hr]
    have unit {x : S} (hx : F (D x) = D f) : IsUnit x := by
      apply isUnit_of_D_full
      apply he.injective.image_injective
      exact congrArg (fun V : CompactOpens (PrimeSpectrum R) => (V : Set (PrimeSpectrum R)))
        (hx.trans full.symm)
    apply IsLocalRing.of_isUnit_or_isUnit_one_sub_self (R := S)
    intro x
    have cover : D x ⊔ D (1 - x) = ⊤ := by
      apply top_unique
      intro q _
      change x ∉ q.asIdeal ∨ 1 - x ∉ q.asIdeal
      by_cases hx : x ∈ q.asIdeal
      · exact Or.inr fun h => q.isPrime.one_notMem (by simpa using q.asIdeal.add_mem h hx)
      · exact Or.inl hx
    have cover' : F (D x) ⊔ F (D (1 - x)) = D f := calc
      _ = F (D x ⊔ D (1 - x)) := CompactOpens.ext (image_union e _ _).symm
      _ = D f := cover ▸ full
    exact (hf.2 cover').imp unit unit
  · intro hlocal
    let _ : IsLocalRing S := hlocal
    let p := IsLocalRing.closedPoint S
    have hp : e p ∈ (D f : Set (PrimeSpectrum R)) := hr ▸ mem_range_self p
    have fills {V : CompactOpens (PrimeSpectrum R)} (hV : e p ∈ V) : D f ≤ V := by
      intro z hz
      obtain ⟨q, rfl⟩ := (show z ∈ range e from hr.symm ▸ hz)
      exact (IsLocalRing.specializes_closedPoint q).mem_open (V.isOpen.preimage he.continuous) hV
    refine ⟨fun hm => ?_, ?_⟩
    · have h := hm.eq_bot
      rw [h] at hp
      exact hp
    · intro V W h
      have hunion : e p ∈ V ∨ e p ∈ W := (show e p ∈ V ⊔ W from h.symm ▸ hp)
      exact hunion.imp (fun hv => le_antisymm (h ▸ le_sup_left) (fills hv))
        (fun hw => le_antisymm (h ▸ le_sup_right) (fills hw))

private theorem exists_local_generator {U : CompactOpens (PrimeSpectrum R)} (hU : SupIrred U) :
    ∃ g : R, IsLocalRing (Localization.Away g) ∧ D g = U := by
  obtain ⟨s, hs⟩ := exists_sup_D U
  obtain ⟨g, _, hg⟩ := hU.finset_sup_eq hs
  exact ⟨g, (coprime_D_iff_local g).mp (hg ▸ hU), hg⟩

private theorem characterization (R : Type*) [CommRing R] :
    HasAlgebraicTopology (PrimeSpectrum R) ↔
      ∀ I : Ideal R, I.FG → ∃ s : Finset R,
        (∀ g ∈ s, IsLocalRing (Localization.Away g)) ∧
        (Ideal.span (s : Set R)).radical = I.radical := by
  classical
  constructor
  · intro h I hI
    obtain ⟨t, ht⟩ := hI
    rw [← ht]
    obtain ⟨k, hk, he⟩ := h.2 (t.sup D)
    have reps (V : ↥k) := exists_local_generator (hk V V.property)
    choose g hlocal hg using reps
    refine ⟨k.attach.image g, ?_, (sup_eq_iff_radical_eq _ _).mp ?_⟩
    · intro x hx
      obtain ⟨V, _, rfl⟩ := Finset.mem_image.mp hx
      exact hlocal V
    · calc
        (k.attach.image g).sup D = k.attach.sup (D ∘ g) := Finset.sup_image _ _ _
        _ = k.attach.sup (fun V => V.val) := Finset.sup_congr rfl fun V _ => hg V
        _ = k.sup id := k.sup_attach id
        _ = t.sup D := he
  · intro h
    refine ⟨inferInstance, fun U => ?_⟩
    obtain ⟨t, ht⟩ := exists_sup_D U
    obtain ⟨s, hs, he⟩ := h (Ideal.span (t : Set R)) ⟨t, rfl⟩
    refine ⟨s.image D, ?_, ?_⟩
    · intro V hV
      obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hV
      exact (coprime_D_iff_local g).mpr (hs g hg)
    · rw [Finset.sup_image]
      exact ((sup_eq_iff_radical_eq s t).mpr he).trans ht

end OMA.S_mo_500390

theorem OMA.solution : type_of% @OMA.S_mo_500390.main :=
  OMA.S_mo_500390.characterization
