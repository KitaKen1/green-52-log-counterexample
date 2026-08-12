import FormalConjectures.GreensOpenProblems.«52»
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Green's Open Problem 52: the logarithmic strengthening is false

This file constructs, using Walsh characters, Hamming balls in Boolean cubes with additive
complements of linear size.  Their double sumsets contain no affine subspace of logarithmic
codimension.  Consequently the proposition on the right of `Green52.green_52_log` is false.
-/

open Filter Real
open scoped Pointwise BigOperators ComplexConjugate

namespace Green52Proof

noncomputable section

/- ## A pivot-coordinate lemma for affine subspaces of the Boolean cube -/

variable {n : ℕ}

private def coord (W : Submodule (ZMod 2) (𝔽₂ n)) (i : Fin n) :
    Module.Dual (ZMod 2) W :=
  (LinearMap.proj i).comp W.subtype

private lemma span_range_coord_eq_top (W : Submodule (ZMod 2) (𝔽₂ n)) :
    Submodule.span (ZMod 2) (Set.range (coord W)) = ⊤ := by
  rw [eq_top_iff]
  intro f _
  obtain ⟨g, hg⟩ := LinearMap.exists_extend f
  let c : Fin n → ZMod 2 :=
    (Module.piEquiv (Fin n) (ZMod 2) (ZMod 2)).symm g
  have hsum : f = ∑ i, c i • coord W i := by
    ext w
    have hgc : g = Module.piEquiv (Fin n) (ZMod 2) (ZMod 2) c := by
      exact ((Module.piEquiv (Fin n) (ZMod 2) (ZMod 2)).apply_symm_apply g).symm
    rw [← hg]
    simp only [LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, coord,
      LinearMap.proj_apply]
    rw [hgc, Module.piEquiv_apply_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _
    (Submodule.subset_span ⟨i, rfl⟩)

private lemma exists_pivot_coordinates (W : Submodule (ZMod 2) (𝔽₂ n)) :
    ∃ j : Fin (Module.finrank (ZMod 2) W) → Fin n,
      Function.Injective j ∧
      ∀ z : Fin (Module.finrank (ZMod 2) W) → ZMod 2,
        ∃ w : W, ∀ i, w.1 (j i) = z i := by
  let d := Module.finrank (ZMod 2) W
  change ∃ j : Fin d → Fin n, Function.Injective j ∧
    ∀ z : Fin d → ZMod 2, ∃ w : W, ∀ i, w.1 (j i) = z i
  by_cases hd : d = 0
  · let j : Fin d → Fin n := fun i ↦ Fin.elim0 (Fin.cast hd i)
    refine ⟨j, ?_, ?_⟩
    · intro i
      exact Fin.elim0 (Fin.cast hd i)
    · intro z
      refine ⟨0, ?_⟩
      intro i
      exact Fin.elim0 (Fin.cast hd i)
  letI : Nonempty (Fin d) := Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hd)
  have hspan : Submodule.span (ZMod 2) (Set.range (coord W)) =
      (⊤ : Submodule (ZMod 2) (Module.Dual (ZMod 2) W)) :=
    span_range_coord_eq_top W
  obtain ⟨f, hf_mem, hf_span, hf_ind⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq (ZMod 2) (Set.range (coord W))
  have hdual : Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) = d := by
    simp [d, Subspace.dual_finrank_eq (K := ZMod 2) (V := W)]
  let e : Fin d ≃ Fin (Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) (Set.range (coord W)))) :=
    finCongr (by rw [hspan, finrank_top, hdual])
  let f' : Fin d → Module.Dual (ZMod 2) W := fun i ↦ f (e i)
  have hf'_ind : LinearIndependent (ZMod 2) f' := hf_ind.comp _ e.injective
  have hcard : Fintype.card (Fin d) =
      Module.finrank (ZMod 2) (Module.Dual (ZMod 2) W) := by
    simp [hdual]
  let b := basisOfLinearIndependentOfCardEqFinrank hf'_ind hcard
  have hb : ⇑b = f' := by
    exact coe_basisOfLinearIndependentOfCardEqFinrank hf'_ind hcard
  choose j hj using fun i ↦ hf_mem (e i)
  refine ⟨j, ?_, ?_⟩
  · intro i k hik
    have hcoord : f' i = f' k := by
      simpa [f', hj] using congrArg (coord W) hik
    exact e.injective (hf_ind.injective hcoord)
  · intro z
    let L : Module.Dual (ZMod 2) (Module.Dual (ZMod 2) W) :=
      b.constr (ZMod 2) z
    let w : W := (Module.evalEquiv (ZMod 2) W).symm L
    refine ⟨w, fun i ↦ ?_⟩
    have hfi : f' i w = z i := by
      calc
        f' i w = b i w := by rw [congrFun hb i]
        _ = L (b i) := Module.apply_evalEquiv_symm_apply (ZMod 2) W (b i) L
        _ = z i := b.constr_basis (ZMod 2) z i
    calc
      w.1 (j i) = coord W (j i) w := rfl
      _ = f (e i) w := by rw [hj i]
      _ = f' i w := rfl
      _ = z i := hfi

theorem affineSubspace_exists_large_hammingNorm
    (V : AffineSubspace (ZMod 2) (𝔽₂ n)) (hV : (V : Set (𝔽₂ n)).Nonempty) :
    ∃ v : 𝔽₂ n, v ∈ V ∧ Module.finrank (ZMod 2) V.direction ≤ hammingNorm v := by
  let d := Module.finrank (ZMod 2) V.direction
  obtain ⟨j, hj_inj, hj_surj⟩ := exists_pivot_coordinates V.direction
  obtain ⟨p, hp⟩ := hV
  obtain ⟨w, hw⟩ := hj_surj (fun i ↦ 1 - p (j i))
  let v : 𝔽₂ n := w.1 + p
  refine ⟨v, ?_, ?_⟩
  · exact AffineSubspace.vadd_mem_of_mem_direction w.2 hp
  · let pivots : Finset (Fin n) := Finset.univ.image j
    have hpivots : pivots ⊆ Finset.univ.filter (fun i ↦ v i ≠ 0) := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := hw i
      simp only [v, Pi.add_apply] at this ⊢
      rw [this]
      norm_num
    calc
      d = pivots.card := by
        simp [pivots, d, Finset.card_image_iff.mpr hj_inj.injOn]
      _ ≤ (Finset.univ.filter (fun i ↦ v i ≠ 0)).card := Finset.card_le_card hpivots
      _ = hammingNorm v := rfl

/- ## Walsh characters give small covering sets -/

private def fourierCoeff {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) (ψ : AddChar G ℂ) : ℂ :=
  ∑ x, f x * conj (ψ x)

private lemma character_parseval {G : Type*} [Fintype G] [AddCommGroup G]
    (f : G → ℂ) :
    ∑ ψ : AddChar G ℂ, Complex.normSq (fourierCoeff f ψ) =
      Fintype.card G * ∑ x, Complex.normSq (f x) := by
  classical
  have hchar (x y : G) :
      ∑ ψ : AddChar G ℂ, ψ x * conj (ψ y) =
        if x = y then (Fintype.card G : ℂ) else 0 := by
    calc
      ∑ ψ : AddChar G ℂ, ψ x * conj (ψ y) =
          ∑ ψ : AddChar G ℂ, ψ (x - y) := by
            apply Finset.sum_congr rfl
            intro ψ _
            rw [← ψ.map_neg_eq_conj, ← ψ.map_add_eq_mul]
            simp [sub_eq_add_neg]
      _ = if x - y = 0 then (Fintype.card G : ℂ) else 0 :=
        AddChar.sum_apply_eq_ite (x - y)
      _ = if x = y then (Fintype.card G : ℂ) else 0 := by rw [sub_eq_zero]
  have hcomplex :
      ∑ ψ : AddChar G ℂ,
          conj (fourierCoeff f ψ) * fourierCoeff f ψ =
        (Fintype.card G : ℂ) * ∑ x, conj (f x) * f x := by
    unfold fourierCoeff
    simp only [map_sum, map_mul, starRingEnd_apply, star_star]
    calc
      ∑ ψ : AddChar G ℂ,
          (∑ x, star (f x) * ψ x) * (∑ y, f y * star (ψ y)) =
          ∑ ψ : AddChar G ℂ, ∑ x, ∑ y,
            star (f x) * f y * (ψ x * star (ψ y)) := by
              apply Finset.sum_congr rfl
              intro ψ _
              rw [Finset.sum_mul]
              apply Finset.sum_congr rfl
              intro x _
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro y _
              ring
      _ = ∑ x, ∑ ψ : AddChar G ℂ, ∑ y,
            star (f x) * f y * (ψ x * star (ψ y)) := Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ ψ : AddChar G ℂ,
            star (f x) * f y * (ψ x * star (ψ y)) := by
              apply Finset.sum_congr rfl
              intro x _
              exact Finset.sum_comm
      _ = ∑ x, ∑ y, star (f x) * f y *
            (∑ ψ : AddChar G ℂ, ψ x * star (ψ y)) := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y _
              rw [Finset.mul_sum]
      _ = ∑ x, ∑ y, star (f x) * f y *
            (if x = y then (Fintype.card G : ℂ) else 0) := by
              apply Finset.sum_congr rfl
              intro x _
              apply Finset.sum_congr rfl
              intro y _
              simpa only [starRingEnd_apply] using
                congrArg (fun z : ℂ ↦ star (f x) * f y * z) (hchar x y)
      _ = (Fintype.card G : ℂ) * ∑ x, star (f x) * f x := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro x _
              simp
              exact mul_comm _ _
  simpa [Complex.normSq_eq_conj_mul_self] using congrArg Complex.re hcomplex

private lemma boolCube_exponent_two {m : ℕ} (x : 𝔽₂ m) : x + x = 0 := by
  ext i
  simp only [Pi.add_apply, Pi.zero_apply]
  calc
    x i + x i = x i + (-x i) :=
      congrArg (x i + ·) (ZMod.neg_eq_self_mod_two (x i)).symm
    _ = 0 := add_neg_cancel (x i)

private lemma addChar_boolCube_eq_one_or_neg_one {m : ℕ}
    (ψ : AddChar (𝔽₂ m) ℂ) (x : 𝔽₂ m) : ψ x = 1 ∨ ψ x = -1 := by
  apply (sq_eq_one_iff).mp
  rw [pow_two, ← ψ.map_add_eq_mul, boolCube_exponent_two, ψ.map_zero_eq_one]

private def bitSign (a : ZMod 2) : ℂ := if a = 0 then 1 else -1

@[simp] private lemma normSq_bitSign (a : ZMod 2) :
    Complex.normSq (bitSign a) = 1 := by
  simp only [bitSign]
  split_ifs <;> norm_num

private def charWord {m : ℕ} (ψ : AddChar (𝔽₂ m) ℂ) : 𝔽₂ m → ZMod 2 :=
  fun x ↦ if ψ x = 1 then 0 else 1

private lemma char_apply_eq_bitSign {m : ℕ} (ψ : AddChar (𝔽₂ m) ℂ) (x : 𝔽₂ m) :
    ψ x = bitSign (charWord ψ x) := by
  rcases addChar_boolCube_eq_one_or_neg_one ψ x with h | h
  · simp [charWord, bitSign, h]
  · simp [charWord, bitSign, h]

private lemma bitSign_mul_bitSign (a b : ZMod 2) :
    bitSign a * bitSign b = if a = b then 1 else -1 := by
  fin_cases a <;> fin_cases b <;> norm_num [bitSign]

private lemma signCorrelation_eq {ι : Type*} [Fintype ι]
    (a b : ι → ZMod 2) :
    ∑ i, bitSign (a i) * bitSign (b i) =
      ((Fintype.card ι : ℝ) - 2 * hammingDist a b : ℝ) := by
  classical
  simp_rw [bitSign_mul_bitSign]
  have hterm (i : ι) :
      (if a i = b i then (1 : ℂ) else -1) =
        (1 : ℂ) - 2 * (if a i ≠ b i then 1 else 0) := by
    by_cases h : a i = b i
    · simp [h]
    · simp [h]
      ring
  simp_rw [hterm, Finset.sum_sub_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum]
  have hindicator :
      (∑ x, (if a x ≠ b x then (1 : ℂ) else 0)) = hammingDist a b := by
    simpa [hammingDist] using
      (Finset.sum_boole (R := ℂ) (fun x ↦ a x ≠ b x) Finset.univ)
  rw [hindicator]
  norm_num

private lemma fourierCoeff_bitSign_eq {m : ℕ}
    (a : 𝔽₂ m → ZMod 2) (ψ : AddChar (𝔽₂ m) ℂ) :
    fourierCoeff (fun x ↦ bitSign (a x)) ψ =
      ((Fintype.card (𝔽₂ m) : ℝ) - 2 * hammingDist a (charWord ψ) : ℝ) := by
  classical
  unfold fourierCoeff
  have hconj (x : 𝔽₂ m) : conj (ψ x) = bitSign (charWord ψ x) := by
    rw [char_apply_eq_bitSign]
    simp only [bitSign]
    split_ifs <;> norm_num
  simp_rw [hconj]
  exact signCorrelation_eq a (charWord ψ)

private lemma exists_character_large_correlation (t : ℕ)
    (a : 𝔽₂ (t + t) → ZMod 2) :
    ∃ ψ : AddChar (𝔽₂ (t + t)) ℂ,
      (2 ^ t : ℝ) ≤
        |(Fintype.card (𝔽₂ (t + t)) : ℝ) - 2 * hammingDist a (charWord ψ)| := by
  classical
  let f : 𝔽₂ (t + t) → ℂ := fun x ↦ bitSign (a x)
  have hsum :
      ∑ ψ : AddChar (𝔽₂ (t + t)) ℂ,
          (Fintype.card (𝔽₂ (t + t)) : ℝ) ≤
        ∑ ψ : AddChar (𝔽₂ (t + t)) ℂ,
          Complex.normSq (fourierCoeff f ψ) := by
    rw [character_parseval]
    simp [f, AddChar.card_eq]
  obtain ⟨ψ, -, hψ⟩ :=
    Finset.exists_le_of_sum_le (s := Finset.univ) Finset.univ_nonempty hsum
  refine ⟨ψ, ?_⟩
  rw [fourierCoeff_bitSign_eq] at hψ
  have hcard : Fintype.card (𝔽₂ (t + t)) = 2 ^ t * 2 ^ t := by
    simp [pow_add]
  rw [hcard] at hψ ⊢
  rw [Complex.normSq_ofReal] at hψ
  have hq : (0 : ℝ) ≤ 2 ^ t := by positivity
  apply (sq_le_sq₀ hq (abs_nonneg _)).mp
  rw [sq_abs]
  norm_num [pow_two] at hψ ⊢
  nlinarith

private lemma dist_le_half_sub_of_correlation {N q d : ℕ}
    (h : (q : ℝ) ≤ (N : ℝ) - 2 * d) : d ≤ (N - q) / 2 := by
  have h' : (2 * d + q : ℝ) ≤ N := by
    linarith
  have hnat : 2 * d + q ≤ N := by exact_mod_cast h'
  omega

private lemma zmod2_eq_zero_or_one (a : ZMod 2) : a = 0 ∨ a = 1 := by
  have hv : a.val < 2 := ZMod.val_lt a
  have hval : a.val = 0 ∨ a.val = 1 := by omega
  rcases hval with h | h
  · left
    rw [← ZMod.natCast_zmod_val a, h]
    norm_num
  · right
    rw [← ZMod.natCast_zmod_val a, h]
    norm_num

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  calc
    (1 : ZMod 2) + 1 = 1 + (-1) :=
      congrArg ((1 : ZMod 2) + ·) (ZMod.neg_eq_self_mod_two 1).symm
    _ = 0 := add_neg_cancel 1

private lemma zmod2_ne_add_one_iff_eq (a b : ZMod 2) : a ≠ b + 1 ↔ a = b := by
  rcases zmod2_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb, zmod2_one_add_one]

private lemma hammingDist_add_one {ι : Type*} [Fintype ι]
    (a b : ι → ZMod 2) :
    hammingDist a b + hammingDist a (fun i ↦ b i + 1) = Fintype.card ι := by
  classical
  unfold hammingDist
  change (Finset.univ.filter (fun i ↦ a i ≠ b i)).card +
      (Finset.univ.filter (fun i ↦ a i ≠ b i + 1)).card = Finset.univ.card
  have hfilters :
      Finset.univ.filter (fun i ↦ a i ≠ b i + 1) =
        Finset.univ.filter (fun i ↦ ¬a i ≠ b i) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [zmod2_ne_add_one_iff_eq]
    simp
  rw [hfilters]
  exact Finset.card_filter_add_card_filter_not (s := Finset.univ)
    (fun i ↦ a i ≠ b i)

private lemma exists_character_center_close (t : ℕ)
    (a : 𝔽₂ (t + t) → ZMod 2) :
    ∃ (ψ : AddChar (𝔽₂ (t + t)) ℂ) (ε : ZMod 2),
      hammingDist a (fun x ↦ charWord ψ x + ε) ≤
        (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := by
  obtain ⟨ψ, hψ⟩ := exists_character_large_correlation t a
  let r : ℝ := (Fintype.card (𝔽₂ (t + t)) : ℝ) -
    2 * hammingDist a (charWord ψ)
  by_cases hr : 0 ≤ r
  · refine ⟨ψ, 0, ?_⟩
    simp only [add_zero]
    apply dist_le_half_sub_of_correlation
    change 0 ≤ (Fintype.card (𝔽₂ (t + t)) : ℝ) -
      2 * hammingDist a (charWord ψ) at hr
    rw [abs_of_nonneg hr] at hψ
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hψ ⊢
    exact hψ
  · refine ⟨ψ, 1, ?_⟩
    apply dist_le_half_sub_of_correlation
    have hsum := hammingDist_add_one a (charWord ψ)
    have hneg : r < 0 := lt_of_not_ge hr
    change (Fintype.card (𝔽₂ (t + t)) : ℝ) -
      2 * hammingDist a (charWord ψ) < 0 at hneg
    rw [abs_of_neg hneg] at hψ
    have hsumR := congrArg (fun n : ℕ ↦ (n : ℝ)) hsum
    push_cast at hsumR
    have heq :
        (Fintype.card (𝔽₂ (t + t)) : ℝ) -
            2 * hammingDist a (fun x ↦ charWord ψ x + 1) =
          -((Fintype.card (𝔽₂ (t + t)) : ℝ) -
            2 * hammingDist a (charWord ψ)) := by
      nlinarith
    rw [heq]
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hψ ⊢
    exact hψ

private def cubeReindex {G : Type*} [Fintype G] (a : G → ZMod 2) :
    𝔽₂ (Fintype.card G) :=
  fun i ↦ a ((Fintype.equivFin G).symm i)

private lemma hammingDist_cubeReindex {G : Type*} [Fintype G]
    (a b : G → ZMod 2) :
    hammingDist (cubeReindex a) (cubeReindex b) = hammingDist a b := by
  classical
  let e := Fintype.equivFin G
  let E : {i : Fin (Fintype.card G) // cubeReindex a i ≠ cubeReindex b i} ≃
      {x : G // a x ≠ b x} :=
    { toFun := fun i ↦ ⟨e.symm i, by simpa [cubeReindex, e] using i.2⟩
      invFun := fun x ↦ ⟨e x, by simpa [cubeReindex, e] using x.2⟩
      left_inv := fun i ↦ by ext; simp [e]
      right_inv := fun x ↦ by ext; simp [e] }
  unfold hammingDist
  rw [← Fintype.card_subtype (fun i : Fin (Fintype.card G) ↦
    cubeReindex a i ≠ cubeReindex b i)]
  rw [← Fintype.card_subtype (fun x : G ↦ a x ≠ b x)]
  exact Fintype.card_congr E

private lemma cubeReindex_roundtrip {G : Type*} [Fintype G]
    (a : 𝔽₂ (Fintype.card G)) :
    cubeReindex (fun x : G ↦ a (Fintype.equivFin G x)) = a := by
  ext i
  simp [cubeReindex]

private def walshCenter (t : ℕ)
    (p : AddChar (𝔽₂ (t + t)) ℂ × ZMod 2) :
    𝔽₂ (Fintype.card (𝔽₂ (t + t))) :=
  cubeReindex (fun x ↦ charWord p.1 x + p.2)

private def walshCenters (t : ℕ) :
    Finset (𝔽₂ (Fintype.card (𝔽₂ (t + t)))) :=
  Finset.univ.image (walshCenter t)

private lemma walshCenters_card_le (t : ℕ) :
    (walshCenters t).card ≤ 2 * Fintype.card (𝔽₂ (t + t)) := by
  classical
  calc
    (walshCenters t).card ≤
        (Finset.univ : Finset (AddChar (𝔽₂ (t + t)) ℂ × ZMod 2)).card :=
      Finset.card_image_le
    _ = 2 * Fintype.card (𝔽₂ (t + t)) := by
      simp [AddChar.card_eq, Nat.mul_comm]

private lemma walshCenters_nonempty (t : ℕ) : (walshCenters t).Nonempty := by
  classical
  exact Finset.image_nonempty.mpr Finset.univ_nonempty

private lemma exists_walshCenter_close (t : ℕ)
    (a : 𝔽₂ (Fintype.card (𝔽₂ (t + t)))) :
    ∃ c ∈ walshCenters t,
      hammingDist a c ≤ (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := by
  let raw : 𝔽₂ (t + t) → ZMod 2 :=
    fun x ↦ a (Fintype.equivFin (𝔽₂ (t + t)) x)
  obtain ⟨ψ, ε, hψε⟩ := exists_character_center_close t raw
  refine ⟨walshCenter t (ψ, ε), ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨(ψ, ε), Finset.mem_univ _, rfl⟩
  · calc
      hammingDist a (walshCenter t (ψ, ε)) =
          hammingDist (cubeReindex raw)
            (cubeReindex (fun x ↦ charWord ψ x + ε)) := by
              rw [cubeReindex_roundtrip]
              rfl
      _ = hammingDist raw (fun x ↦ charWord ψ x + ε) :=
        hammingDist_cubeReindex _ _
      _ ≤ (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := hψε

private lemma zmod2_add_ne_zero_iff_ne (a b : ZMod 2) : a + b ≠ 0 ↔ a ≠ b := by
  rcases zmod2_eq_zero_or_one a with ha | ha <;>
    rcases zmod2_eq_zero_or_one b with hb | hb <;>
    simp [ha, hb, zmod2_one_add_one]

private lemma hammingNorm_add_eq_hammingDist {n : ℕ} (a b : 𝔽₂ n) :
    hammingNorm (a + b) = hammingDist a b := by
  classical
  unfold hammingNorm hammingDist
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
  exact zmod2_add_ne_zero_iff_ne (a i) (b i)

private def hammingBall (t : ℕ) :
    Set (𝔽₂ (Fintype.card (𝔽₂ (t + t)))) :=
  {x | hammingNorm x ≤ (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2}

private lemma hammingBall_add_walshCenters (t : ℕ) :
    hammingBall t + (walshCenters t : Set
      (𝔽₂ (Fintype.card (𝔽₂ (t + t))))) = Set.univ := by
  apply Set.eq_univ_of_forall
  intro x
  obtain ⟨c, hc, hxc⟩ := exists_walshCenter_close t x
  let y := x + c
  have hy : y ∈ hammingBall t := by
    change hammingNorm y ≤ (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2
    rw [show y = x + c by rfl, hammingNorm_add_eq_hammingDist]
    exact hxc
  have hc' : c ∈ (walshCenters t : Set
      (𝔽₂ (Fintype.card (𝔽₂ (t + t))))) := hc
  have hyc := Set.add_mem_add hy hc'
  have hsum : y + c = x := by
    dsimp [y]
    rw [add_assoc, boolCube_exponent_two, add_zero]
  rwa [hsum] at hyc

private lemma hammingBall_add_self_norm_le (t : ℕ) {x :
    𝔽₂ (Fintype.card (𝔽₂ (t + t)))}
    (hx : x ∈ hammingBall t + hammingBall t) :
    hammingNorm x ≤ Fintype.card (𝔽₂ (t + t)) - 2 ^ t := by
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_add.mp hx
  rw [← hab]
  have htri : hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := by
    rw [hammingNorm_add_eq_hammingDist]
    simpa using hammingDist_triangle a 0 b
  have ha' : hammingNorm a ≤
      (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := ha
  have hb' : hammingNorm b ≤
      (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := hb
  calc
    hammingNorm (a + b) ≤ hammingNorm a + hammingNorm b := htri
    _ ≤ (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 +
        (Fintype.card (𝔽₂ (t + t)) - 2 ^ t) / 2 := Nat.add_le_add ha' hb'
    _ ≤ Fintype.card (𝔽₂ (t + t)) - 2 ^ t := by omega

private lemma exists_pow_gt_log_bound (C D : ℝ) (hC : 0 ≤ C) :
    ∃ t : ℕ, 1 ≤ t ∧
      C * log (2 * (2 : ℝ) ^ (t + t)) + D < (2 : ℝ) ^ t := by
  let ε : ℝ := 1 / (6 * (C + 1))
  have hC1 : 0 < C + 1 := by linarith
  have hε : 0 < ε := by positivity
  have hpow : Tendsto (fun t : ℕ ↦ (2 : ℝ) ^ t) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlogEvent : ∀ᶠ x : ℝ in atTop, ‖log x‖ ≤ ε * ‖x‖ :=
    Real.isLittleO_log_id_atTop.bound hε
  have hDEvent : ∀ᶠ x : ℝ in atTop, 2 * |D| < x :=
    eventually_gt_atTop (2 * |D|)
  have hevent : ∀ᶠ t : ℕ in atTop,
      ‖log ((2 : ℝ) ^ t)‖ ≤ ε * ‖(2 : ℝ) ^ t‖ ∧
      2 * |D| < (2 : ℝ) ^ t ∧ 1 ≤ t := by
    filter_upwards [hpow hlogEvent, hpow hDEvent, eventually_ge_atTop 1] with t htlog htD ht
    exact ⟨htlog, htD, ht⟩
  obtain ⟨t, htlog, htD, ht⟩ := hevent.exists
  refine ⟨t, ht, ?_⟩
  have hqpos : 0 < (2 : ℝ) ^ t := pow_pos (by norm_num) _
  have htlog' : |log ((2 : ℝ) ^ t)| ≤ ε * (2 : ℝ) ^ t := by
    simpa [Real.norm_eq_abs, abs_of_pos hqpos] using htlog
  have hlog2 : 0 ≤ log (2 : ℝ) := (log_pos (by norm_num)).le
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hlogBig :
      log (2 * (2 : ℝ) ^ (t + t)) ≤ 3 * |log ((2 : ℝ) ^ t)| := by
    rw [show 2 * (2 : ℝ) ^ (t + t) = (2 : ℝ) ^ (1 + t + t) by
      simp [pow_add, mul_assoc]]
    rw [Real.log_pow, Real.log_pow]
    rw [abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hlog2)]
    push_cast
    nlinarith
  have hcoef : 3 * C * ε ≤ (1 : ℝ) / 2 := by
    have hden : 0 < 6 * (C + 1) := mul_pos (by norm_num) hC1
    calc
      3 * C * ε = (3 * C) / (6 * (C + 1)) := by
        dsimp [ε]
        field_simp [ne_of_gt hC1]
      _ ≤ (1 : ℝ) / 2 := by
        rw [div_le_iff₀ hden]
        nlinarith
  have hmain : C * log (2 * (2 : ℝ) ^ (t + t)) ≤
      ((2 : ℝ) ^ t) / 2 := by
    calc
      C * log (2 * (2 : ℝ) ^ (t + t)) ≤
          C * (3 * |log ((2 : ℝ) ^ t)|) :=
        mul_le_mul_of_nonneg_left hlogBig hC
      _ ≤ 3 * C * ε * (2 : ℝ) ^ t := by
        nlinarith [mul_nonneg hC (abs_nonneg (log ((2 : ℝ) ^ t)))]
      _ ≤ ((2 : ℝ) ^ t) / 2 := by
        have := mul_le_mul_of_nonneg_right hcoef hqpos.le
        nlinarith
  have hDhalf : D < ((2 : ℝ) ^ t) / 2 := by
    have hDle : D ≤ |D| := le_abs_self D
    linarith
  linarith

/-- The proposed `O(log K)` strengthening in Green's problem 52 is false. -/
theorem not_green_52_log_statement :
    ¬ ∃ (C D : ℝ), ∀ (n K : ℕ) (A : Set (𝔽₂ n)) (S : Finset (𝔽₂ n)),
      0 < K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
      ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
        (n : ℝ) ≤ (Module.finrank (ZMod 2) V.direction : ℝ) +
          C * log (K : ℝ) + D := by
  rintro ⟨C, D, hCD⟩
  let C₀ := max C 0
  have hC₀ : 0 ≤ C₀ := le_max_right _ _
  obtain ⟨t, ht, hlarge⟩ := exists_pow_gt_log_bound C₀ D hC₀
  let n := Fintype.card (𝔽₂ (t + t))
  let A : Set (𝔽₂ n) := hammingBall t
  let S : Finset (𝔽₂ n) := walshCenters t
  let K := S.card
  have hKpos : 0 < K := Finset.card_pos.mpr (walshCenters_nonempty t)
  have hKle : K ≤ 2 * n := by
    exact walshCenters_card_le t
  have hcover : A + (S : Set (𝔽₂ n)) = Set.univ :=
    hammingBall_add_walshCenters t
  obtain ⟨V, hVsub, hVineq⟩ := hCD n K A S hKpos rfl hcover
  have hq_le_n : 2 ^ t ≤ n := by
    change 2 ^ t ≤ Fintype.card (𝔽₂ (t + t))
    rw [show Fintype.card (𝔽₂ (t + t)) = 2 ^ t * 2 ^ t by simp [pow_add]]
    simpa using Nat.mul_le_mul_left (2 ^ t)
      (one_le_pow₀ (by norm_num : (1 : ℕ) ≤ 2))
  have hdim : Module.finrank (ZMod 2) V.direction ≤ n - 2 ^ t := by
    rcases V.eq_bot_or_nonempty with hbot | hnonempty
    · rw [hbot, AffineSubspace.direction_bot, finrank_bot]
      exact Nat.zero_le _
    · obtain ⟨v, hvV, hvdim⟩ := affineSubspace_exists_large_hammingNorm V hnonempty
      exact hvdim.trans (hammingBall_add_self_norm_le t (hVsub hvV))
  have hdimR : (Module.finrank (ZMod 2) V.direction : ℝ) ≤
      (n : ℝ) - (2 ^ t : ℕ) := by
    have hcast : (Module.finrank (ZMod 2) V.direction : ℝ) ≤
        ((n - 2 ^ t : ℕ) : ℝ) := by exact_mod_cast hdim
    rw [Nat.cast_sub hq_le_n] at hcast
    exact hcast
  have hlogK_nonneg : 0 ≤ log (K : ℝ) := by
    apply log_nonneg
    exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hKpos.ne')
  have hlogK_le : log (K : ℝ) ≤ log (2 * (n : ℝ)) := by
    apply log_le_log
    · exact_mod_cast hKpos
    · exact_mod_cast hKle
  have hsmall : C * log (K : ℝ) + D < (2 : ℝ) ^ t := by
    calc
      C * log (K : ℝ) + D ≤ C₀ * log (K : ℝ) + D := by
        gcongr
        exact le_max_left _ _
      _ ≤ C₀ * log (2 * (n : ℝ)) + D := by
        gcongr
      _ = C₀ * log (2 * (2 : ℝ) ^ (t + t)) + D := by
        simp [n]
      _ < (2 : ℝ) ^ t := hlarge
  have hqbound : ((2 ^ t : ℕ) : ℝ) ≤ C * log (K : ℝ) + D := by
    norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hdimR ⊢
    linarith
  norm_num only [Nat.cast_pow, Nat.cast_ofNat] at hqbound
  linarith

/-- This is the solved, repository-style form of `Green52.green_52_log`. -/
theorem green_52_log_solved :
    answer(False) ↔ ∃ (C D : ℝ), ∀ (n K : ℕ) (A : Set (𝔽₂ n))
      (S : Finset (𝔽₂ n)),
      0 < K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
      ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
        (n : ℝ) ≤ (Module.finrank (ZMod 2) V.direction : ℝ) +
          C * log (K : ℝ) + D := by
  constructor
  · intro h
    exact h.elim
  · intro h
    exact (not_green_52_log_statement h).elim

end

end Green52Proof


/- ## Connection to the Formal Conjectures entry -/

theorem Green52.green_52_log_is_false :
    ¬ ∃ (C D : ℝ), ∀ (n K : ℕ) (A : Set (𝔽₂ n))
      (S : Finset (𝔽₂ n)),
      0 < K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
      ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
        (n : ℝ) ≤ (Module.finrank (ZMod 2) V.direction : ℝ) +
          C * log (K : ℝ) + D :=
  Green52Proof.not_green_52_log_statement

theorem Green52.green_52_log_solved :
    answer(False) ↔ ∃ (C D : ℝ), ∀ (n K : ℕ) (A : Set (𝔽₂ n))
      (S : Finset (𝔽₂ n)),
      0 < K → S.card = K → A + (S : Set (𝔽₂ n)) = Set.univ →
      ∃ (V : AffineSubspace (ZMod 2) (𝔽₂ n)), (V : Set (𝔽₂ n)) ⊆ A + A ∧
        (n : ℝ) ≤ (Module.finrank (ZMod 2) V.direction : ℝ) +
          C * log (K : ℝ) + D :=
  Green52Proof.green_52_log_solved

#check Green52.green_52_log_is_false
#check Green52.green_52_log_solved
#print axioms Green52.green_52_log_is_false
#print axioms Green52.green_52_log_solved
