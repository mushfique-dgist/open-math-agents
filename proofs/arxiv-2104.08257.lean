import OMAStatements.S_arxiv_2104_08257

namespace WalshCounterexample

open OMA.S_arxiv_2104_08257

private abbrev Pt := Fin 8
private abbrev Points := Finset Pt

-- Pairs A = 01, B = 23, C = 45 and D = 67. Only CD is a basis.
private def ab : Points := {0, 1, 2, 3}
private def ac : Points := {0, 1, 4, 5}
private def ad : Points := {0, 1, 6, 7}
private def bc : Points := {2, 3, 4, 5}
private def bd : Points := {2, 3, 6, 7}
private def cd : Points := {4, 5, 6, 7}
private def blocked : Finset Points := {ab, ac, ad, bc, bd}
private def SmallIndep (I : Points) := I.card ≤ 4 ∧ I ∉ blocked

private instance (I : Points) : Decidable (SmallIndep I) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxRecDepth 8192 in
private lemma blocked_card : ∀ I ∈ blocked, I.card = 4 := by decide
set_option maxRecDepth 8192 in
private lemma blocked_inter :
    ∀ I ∈ blocked, ∀ J ∈ blocked, I ≠ J → (I ∩ J).card ≤ 2 := by decide

private lemma hereditary {I J : Points} (hJ : SmallIndep J) (h : I ⊆ J) : SmallIndep I := by
  refine ⟨(Finset.card_le_card h).trans hJ.1, fun hI ↦ ?_⟩
  have heq := Finset.eq_of_subset_of_card_le h (hJ.1.trans (blocked_card I hI).ge)
  exact hJ.2 (heq ▸ hI)

private lemma augment {I J : Points} (_ : SmallIndep I) (hJ : SmallIndep J)
    (h : I.card < J.card) : ∃ e ∈ J, e ∉ I ∧ SmallIndep (insert e I) := by
  obtain ⟨e, heJ, heI⟩ := Finset.exists_mem_notMem_of_card_lt_card h
  have hecard := Finset.card_insert_of_notMem heI
  have hJcard := hJ.1
  by_cases he : insert e I ∈ blocked
  · have hIcard : I.card = 3 := by have := blocked_card _ he; omega
    have hn : ¬ J ⊆ insert e I := by
      intro hs
      have heq := Finset.eq_of_subset_of_card_le hs (by omega)
      exact hJ.2 (heq ▸ he)
    obtain ⟨f, hfJ, hf⟩ := Finset.not_subset.mp hn
    have hfI : f ∉ I := fun hmem ↦ hf (Finset.mem_insert_of_mem hmem)
    refine ⟨f, hfJ, hfI, ?_, fun hbad ↦ ?_⟩
    · rw [Finset.card_insert_of_notMem hfI, hIcard]
    · have hne : insert f I ≠ insert e I := fun eq ↦ hf (eq ▸ Finset.mem_insert_self f I)
      have hsmall := blocked_inter _ hbad _ he hne
      have hsub : I ⊆ insert f I ∩ insert e I := Finset.subset_inter
        (Finset.subset_insert _ _) (Finset.subset_insert _ _)
      have := Finset.card_le_card hsub
      omega
  · exact ⟨e, heJ, heI, by omega, he⟩

private noncomputable def V : Matroid Pt :=
  (IndepMatroid.ofFinset Set.univ SmallIndep (by decide) (@hereditary) (@augment)
    (fun {_} _ ↦ Set.subset_univ _)).matroid

private lemma ground : V.E = Set.univ := rfl

private lemma indep (I : Points) : V.Indep (I : Set Pt) ↔ SmallIndep I := by
  simp only [V, IndepMatroid.matroid_indep_iff, IndepMatroid.ofFinset_indep]

private def CircuitTest (I : Points) : Prop :=
  ¬ SmallIndep I ∧ ∀ x ∈ I, SmallIndep (I.erase x)

private instance (I : Points) : Decidable (CircuitTest I) :=
  inferInstanceAs (Decidable (¬ SmallIndep I ∧ ∀ x ∈ I, SmallIndep (I.erase x)))

private lemma circuit {I : Points} (h : CircuitTest I) : V.IsCircuit (I : Set Pt) := by
  rw [Matroid.isCircuit_iff_dep_forall_sdiff_singleton_indep]
  refine ⟨⟨fun hi ↦ h.1 ((indep _).mp hi), ground ▸ Set.subset_univ _⟩, ?_⟩
  intro x hx
  rw [← Finset.coe_erase]
  exact (indep _).mpr (h.2 x hx)

private lemma cast_rank {α : Type*} [Finite α] (M : Matroid α) (S : Set α) :
    (rank M S : ℕ∞) = M.eRk S :=
  ENat.natCast_toNat ((M.isRkFinite_of_finite (Set.toFinite S)).eRk_lt_top.ne)

private lemma rank_mono {α : Type*} [Finite α] (M : Matroid α) {S T : Set α} (h : S ⊆ T) :
    rank M S ≤ rank M T := by
  have hh := M.eRk_mono h
  rwa [← cast_rank M S, ← cast_rank M T, Nat.cast_le] at hh

private lemma rank_submod {α : Type*} [Finite α] (M : Matroid α) (S T : Set α) :
    rank M (S ∩ T) + rank M (S ∪ T) ≤ rank M S + rank M T := by
  have hh := M.eRk_inter_add_eRk_union_le S T
  simp only [← cast_rank M] at hh
  exact_mod_cast hh

private lemma rank_closure {α : Type*} [Finite α] (M : Matroid α) (S : Set α) :
    rank M (M.closure S) = rank M S := by simp [rank]

private lemma rk_upper (X : Points) : V.eRk (X : Set Pt) ≤ 4 := by
  refine Matroid.eRk_le_iff.mpr fun I _ hi ↦ ?_
  classical
  let s := I.toFinset
  have hs : (s : Set Pt) = I := Set.coe_toFinset I
  have hsmall := (indep s).mp (hs ▸ hi)
  rw [← hs, Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast hsmall.1

private lemma rk_four (X B : Points) (hs : B ⊆ X) (hb : SmallIndep B) (hc : B.card = 4) :
    rank V X = 4 := by
  have hlo := ((indep B).mpr hb).encard_le_eRk_of_subset (Finset.coe_subset.mpr hs)
  rw [Set.encard_coe_eq_coe_finsetCard, hc] at hlo
  have heq : V.eRk (X : Set Pt) = 4 := le_antisymm (rk_upper X) hlo
  simp [rank, heq]

private lemma rk_ab : rank V ab = 3 := by
  have hh := (circuit (I := ab) (by decide)).eRk_add_one_eq
  rw [Set.encard_coe_eq_coe_finsetCard, show ab.card = 4 by decide, ← cast_rank] at hh
  have hnat : rank V ab + 1 = 4 := by exact_mod_cast hh
  omega

private def abc : Points := ab ∪ ac
private def abd : Points := ab ∪ ad
private def pairA : Finset Points := {ac, ad}
private def pairB : Finset Points := {bc, bd}

-- Fundamental circuits for the basis CD.
private def fund : Finset Points :=
  {insert 0 cd, insert 1 cd, insert 2 cd, insert 3 cd}

private lemma perfect_of_test (F : Finset Points)
    (hc : ∀ C ∈ F, CircuitTest C) (hb : cd ⊆ covered F)
    (hn : 4 + F.card = (covered F).card)
    (hp : ∀ C ∈ F, ¬ C ⊆ covered (F.erase C)) : Perfect V F := by
  refine ⟨fun C hC ↦ circuit (hc C hC), ?_, hp⟩
  rwa [rk_four _ cd hb (by decide) (by decide)]

set_option maxRecDepth 8192 in
private lemma perfectA : Perfect V pairA :=
  perfect_of_test _ (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private lemma perfectB : Perfect V pairB :=
  perfect_of_test _ (by decide) (by decide) (by decide) (by decide)

set_option maxRecDepth 8192 in
private lemma perfectFund : Perfect V fund :=
  perfect_of_test _ (by decide) (by decide) (by decide) (by decide)

private lemma cover_fund : covered fund = Finset.univ := by decide

private lemma circuits_mono {X Y : Points} (h : X ⊆ Y) :
    circuitsIn V X ⊆ circuitsIn V Y := fun _ hC ↦ ⟨hC.1, hC.2.trans h⟩

private def both : Set Points := circuitsIn V abc ∪ circuitsIn V abd

private lemma in_both {F : Finset Points} (hF : Perfect V F)
    (hloc : ∀ C ∈ F, C ⊆ abc ∨ C ⊆ abd) : (F : Set Points) ⊆ both := by
  intro C hC
  rcases hloc C hC with h | h
  · exact Or.inl ⟨hF.1 C hC, h⟩
  · exact Or.inr ⟨hF.1 C hC, h⟩

set_option maxRecDepth 8192 in
private lemma obstruction (N : Matroid Points)
    (span : ∀ F, Perfect V F → circuitsIn V (covered F) ⊆ N.closure (F : Set Points))
    (formula : ∀ X : Points, X.card = rank V X + rank N (circuitsIn V X)) : False := by
  -- AC, AD and BC, BD each span all circuits on the corresponding six points.
  have ha := (span _ perfectA).trans (N.closure_subset_closure (in_both perfectA (by decide)))
  have hb := (span _ perfectB).trans (N.closure_subset_closure (in_both perfectB (by decide)))
  have hfund : (fund : Set Points) ⊆ N.closure both := by
    intro C hC
    have loc : ∀ T ∈ fund, T ⊆ covered pairA ∨ T ⊆ covered pairB := by decide
    rcases loc C hC with h | h
    · exact ha ⟨perfectFund.1 C hC, h⟩
    · exact hb ⟨perfectFund.1 C hC, h⟩
  have hall := (span _ perfectFund).trans (Matroid.closure_subset_closure_of_subset_closure hfund)
  rw [cover_fund] at hall
  have hle := rank_mono N hall
  rw [rank_closure] at hle
  -- The two families defining 'both' have ranks two and share a rank-one subfamily.
  have hsub := rank_submod N (circuitsIn V abc) (circuitsIn V abd)
  change _ + rank N both ≤ _ at hsub
  have hinter : circuitsIn V ab ⊆ circuitsIn V abc ∩ circuitsIn V abd :=
    Set.subset_inter (circuits_mono (by decide)) (circuits_mono (by decide))
  have hrinter := rank_mono N hinter
  have hab := formula ab
  rw [rk_ab, show ab.card = 4 by decide] at hab
  have habc := formula abc
  rw [rk_four abc {0, 1, 2, 4} (by decide) (by decide) (by decide),
    show abc.card = 6 by decide] at habc
  have habd := formula abd
  rw [rk_four abd {0, 1, 2, 6} (by decide) (by decide) (by decide),
    show abd.card = 6 by decide] at habd
  have huniv := formula Finset.univ
  rw [rk_four _ cd (Finset.subset_univ _) (by decide) (by decide),
    show (Finset.univ : Points).card = 8 by decide] at huniv
  omega

private theorem counterexample : ¬ (type_of% @OMA.S_arxiv_2104_08257.main) := by
  intro h
  let K : Matroid Pt := Matroid.freeOn Set.univ
  have hlift : IsLift K V := by
    refine ⟨ground.symm, fun X _ ↦ Matroid.isFlat_iff_closure_eq.mpr ?_⟩
    simp [K]
  obtain ⟨N, σ, _, hspan, hformula⟩ := h Pt V K ground hlift
  apply obstruction N hspan
  intro X
  simpa only [K, rank, Matroid.eRk_freeOn (Set.subset_univ _),
    Set.encard_coe_eq_coe_finsetCard, Finset.card_map, ENat.toNat_natCast] using hformula X

end WalshCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2104_08257.main) :=
  WalshCounterexample.counterexample
