import Target

private def S0 : Finset (LiWangW_Label 3) :=
  Finset.univ.filter fun x => x 1 = true ∨ x 2 = true

private def wColZ (x y : LiWangW_Label 3) : ℤ :=
  ∑ j : Fin 3, if y = LiWangW_flipBit j x then (-1 : ℤ) ^ LiWangW_prefixWeight j x else 0

private def E0Z (u v : LiWangW_BlockLabel 3 0) : ℤ :=
  let u1 := u ⟨1, by decide⟩
  let u2 := u ⟨2, by decide⟩
  let v1 := v ⟨1, by decide⟩
  let v2 := v ⟨2, by decide⟩
  if (u1 = false ∧ u2 = false ∧ v1 ≠ v2) ∨ (u1 ≠ u2 ∧ v1 = false ∧ v2 = false) then 1 else 0

private def E0 : Matrix (LiWangW_BlockLabel 3 0) (LiWangW_BlockLabel 3 0) ℂ :=
  fun u v => (E0Z u v : ℂ)

private def overlapZ (x y : LiWangW_Label 3) : ℤ :=
  ∑ s : Bool, ∑ u : LiWangW_BlockLabel 3 0, ∑ v : LiWangW_BlockLabel 3 0,
    wColZ x (LiWangW_insertBit 0 s u) * E0Z u v * wColZ y (LiWangW_insertBit 0 s v)

private lemma wCol_eq (x y : LiWangW_Label 3) :
    LiWangW_wColumn x y = (wColZ x y : ℂ) := by
  unfold LiWangW_wColumn wColZ
  push_cast
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs <;> simp

private lemma overlap_eq (x y : LiWangW_Label 3) :
    LiWangW_overlap 0 E0 x y = (overlapZ x y : ℂ) := by
  unfold LiWangW_overlap overlapZ E0
  push_cast
  refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun u _ =>
    Finset.sum_congr rfl fun v _ => ?_
  rw [wCol_eq, wCol_eq]
  simp

private lemma S0_card : S0.card = 6 := by decide

private lemma overlapZ_zero : ∀ x ∈ S0, ∀ y ∈ S0, x ≠ y → overlapZ x y = 0 := by decide

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hS := h S0 S0_card 0 E0 (fun x hx y hy hxy => by
    rw [overlap_eq, overlapZ_zero x hx y hy hxy]
    simp)
  rcases hS with ⟨lam, hlam⟩
  let u0 : LiWangW_BlockLabel 3 0 := fun _ => false
  let v0 : LiWangW_BlockLabel 3 0 := fun j => decide (j.1 = 1)
  have hne : u0 ≠ v0 := by
    intro heq
    have h1 : u0 ⟨1, by decide⟩ = v0 ⟨1, by decide⟩ := congrFun heq ⟨1, by decide⟩
    exact Bool.false_ne_true h1
  have hv := hlam u0 v0
  simp [hne] at hv
  have hE : E0 u0 v0 = 1 := by
    show (E0Z u0 v0 : ℂ) = 1
    have : E0Z u0 v0 = 1 := by decide
    rw [this]
    simp
  rw [hE] at hv
  exact one_ne_zero hv
