(*  Title:      Display_Gram.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A display with a checked local chain has a unique Gram matrix.
*)

section \<open>The Gram matrix of a display with a local chain\<close>

theory Display_Gram
  imports "Display_Chain.Display_Chain" "Bilinear_Squares_Gluing.Bilinear_Squares_Glue"
begin

paragraph \<open>Idea.\<close>

text \<open>The local chain shows step by step that the Gram matrix of any representation agrees with the one of the display. When it reaches all pairs of basis cells and all pairs inside each component, no freedom is left.\<close>

paragraph \<open>Scope.\<close>

text \<open>The check is sufficient, not necessary. A display that fails it may still have a unique Gram matrix.\<close>

paragraph \<open>Open.\<close>

text \<open>Does every display with a unique Gram matrix have a chain of these local steps?\<close>

subsection \<open>The check\<close>

text \<open>Besides the basis pairs, the chain has to annihilate all pairs of cells inside each
component.\<close>

definition full_check :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> chain_step list \<Rightarrow> bool" where
  "full_check m n C ps \<longleftrightarrow> wf_display m n C \<and> distinct (map fst C) \<and>
    (case chain_run m n C ps [] [] of None \<Rightarrow> False
     | Some Z \<Rightarrow> (\<forall>a \<in> set (basis_cells m n C). \<forall>b \<in> set (basis_cells m n C). known_zero Z a b) \<and>
         (\<forall>(c, L) \<in> set C. \<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). known_zero Z a b))"

abbreviation grid :: "nat \<Rightarrow> nat \<Rightarrow> grid_cell set" where
  "grid m n \<equiv> {..<m} \<times> {..<n}"

text \<open>If the check succeeds, all inner products between coefficient vectors are the same in every representation. Reason: the chain makes the difference of the two Gram matrices vanish on the basis cells and inside each component. A centre is the sum of its leaves up to that difference, so the difference vanishes on the whole grid.\<close>

lemma full_check_inner:
  fixes r :: nat
  assumes check: "full_check m n C ps"
    and sq: "\<And>x y. (\<Sum>k<r. (bilinear_eval m n (v k) x y)\<^sup>2) = display_form m n C x y"
    and a: "a \<in> grid m n" and b: "b \<in> grid m n"
  shows "coeff_inner {..<r} v a b = coeff_inner (set (basis_cells m n C)) (ref_vec C) a b"
proof -
  let ?B = "set (basis_cells m n C)"
  have wf: "wf_display m n C"
    using check by (simp add: full_check_def)
  interpret display_representation m n r C v
    using wf sq by unfold_locales (simp_all add: display_form_def)
  obtain Z where Z: "chain_run m n C ps [] [] = Some Z"
    and basis: "\<forall>a \<in> ?B. \<forall>b \<in> ?B. known_zero Z a b"
    and comps: "\<forall>(c, L) \<in> set C. \<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). known_zero Z a b"
    using check unfolding full_check_def by (auto split: option.splits)
  have marks: "sound_marks Z"
    by (rule run_sound[OF Z]) (simp_all add: active_centres_def sound_marks_def)
  have grid_iff: "in_grid m n c \<longleftrightarrow> c \<in> grid m n" for c :: grid_cell
    by (cases c) (simp add: in_grid_def)
  have B_iff: "c \<in> ?B \<longleftrightarrow> c \<in> grid m n \<and> map_of C c = None" for c
    by (auto simp: basis_cells_def)
  have split: "gram_diff c d = (\<Sum>l \<in> set (represented_by C c). gram_diff l d) \<and>
      set (represented_by C c) \<subseteq> ?B" if c: "c \<in> grid m n" for c d
  proof (cases "map_of C c")
    case None
    then show ?thesis
      using c B_iff by (simp add: represented_by_def)
  next
    case (Some L)
    have CL: "(c, L) \<in> set C"
      by (rule map_of_SomeD[OF Some])
    have cells: "e \<in> grid m n" if "e \<in> set (c # L)" for e
    proof -
      have "in_grid m n e"
        using that leaves_in_grid(1)[OF Some] leaves_in_grid(2)[OF Some, of e]
        by (cases "e = c") simp_all
      then show ?thesis
        by (simp add: grid_iff)
    qed
    have "gram_diff e e' = 0" if "e \<in> set (c # L)" "e' \<in> set (c # L)" for e e'
      using comps CL that cells grid_iff by (intro null_D[OF marks]) auto
    then have "gram_diff c d = (\<Sum>l\<in>set L. gram_diff l d)"
      by (intro activation[OF Some])
    moreover have "set L \<subseteq> ?B"
    proof
      fix l assume l: "l \<in> set L"
      then show "l \<in> ?B"
        unfolding B_iff using cells[of l] leaves_in_grid(3)[OF Some l] by simp
    qed
    ultimately show ?thesis
      using Some by (simp add: represented_by_def)
  qed
  have zero: "gram_diff c d = 0" if "c \<in> ?B" "d \<in> ?B" for c d
    using that basis B_iff grid_iff by (intro null_D[OF marks]) auto
  have left: "gram_diff c d = 0" if "c \<in> ?B" "d \<in> grid m n" for c d
  proof -
    have "(\<Sum>l\<in>set (represented_by C d). gram_diff l c) = 0"
      using split[OF that(2), of c] zero[OF _ that(1)] by (intro sum.neutral) blast
    then have "gram_diff d c = 0"
      using split[OF that(2), of c] by simp
    then show ?thesis
      by (simp add: D_sym[of c d])
  qed
  have "(\<Sum>l\<in>set (represented_by C a). gram_diff l b) = 0"
    using split[OF a, of b] left[OF _ b] by (intro sum.neutral) blast
  then have "gram_diff a b = 0"
    using split[OF a, of b] by simp
  then show ?thesis
    by (simp add: gram_diff_def)
qed

subsection \<open>Forms given by lists of cells\<close>

text \<open>The bilinear form of a list of cells is the sum of the monomials \<open>x_i b_j\<close>; the functions
\<open>\<rho>\<close> and \<open>\<kappa>\<close> number the coordinates.\<close>

definition cells_form ::
  "(nat \<Rightarrow> 'm) \<Rightarrow> (nat \<Rightarrow> 'n) \<Rightarrow> grid_cell list \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "cells_form \<rho> \<kappa> cs x b = (\<Sum>c\<leftarrow>cs. x $ \<rho> (fst c) * b $ \<kappa> (snd c))"

definition display_forms :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> grid_cell list list" where
  "display_forms m n C = map (\<lambda>p. p # centres_of C p) (basis_cells m n C)"

text \<open>A sum of monomials \<open>x_i b_j\<close> is bilinear. Reason: each monomial is linear in \<open>x\<close> and in \<open>b\<close>, and so is a finite sum.\<close>

lemma bilinear_cells_form: "bilinear (cells_form \<rho> \<kappa> cs)"
  unfolding bilinear_def cells_form_def
  by (intro conjI allI linearI)
    (simp_all add: algebra_simps sum_list_addf sum_list_const_mult)

text \<open>The value depends only on the first \<open>m\<close> and \<open>n\<close> coordinates. Reason: no other coordinate occurs in the double sum.\<close>

lemma bilinear_eval_cong:
  assumes "\<And>i. i < m \<Longrightarrow> x i = x' i" and "\<And>j. j < n \<Longrightarrow> y j = y' j"
  shows "bilinear_eval m n f x y = bilinear_eval m n f x' y'"
  unfolding bilinear_eval_def using assms by (intro sum.cong refl) simp

text \<open>The double sum over rows and columns is one sum over the cells. Reason: Fubini for finite sums.\<close>

lemma bilinear_eval_grid:
  "bilinear_eval m n f x y = (\<Sum>a \<in> grid m n. f a * (x (fst a) * y (snd a)))"
  unfolding bilinear_eval_def by (simp add: sum.cartesian_product case_prod_unfold mult.assoc)

text \<open>A sum of products of forms sees the coefficients only through their inner products. Reason: multiply out and sum over \<open>k\<close> first.\<close>

lemma sum_bilinear_eval_product:
  "(\<Sum>k\<in>K. bilinear_eval m n (w k) x b * bilinear_eval m n (w k) y c)
     = (\<Sum>a \<in> grid m n. \<Sum>a' \<in> grid m n.
          coeff_inner K w a a' * (x (fst a) * b (snd a) * (y (fst a') * c (snd a'))))"
proof -
  let ?t = "\<lambda>k a a'. w k a * w k a' * (x (fst a) * b (snd a) * (y (fst a') * c (snd a')))"
  have "(\<Sum>k\<in>K. bilinear_eval m n (w k) x b * bilinear_eval m n (w k) y c)
      = (\<Sum>k\<in>K. \<Sum>a \<in> grid m n. \<Sum>a' \<in> grid m n. ?t k a a')"
    unfolding bilinear_eval_grid sum_product by (simp add: mult_ac)
  also have "\<dots> = (\<Sum>a \<in> grid m n. \<Sum>k\<in>K. \<Sum>a' \<in> grid m n. ?t k a a')"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>a \<in> grid m n. \<Sum>a' \<in> grid m n. \<Sum>k\<in>K. ?t k a a')"
    by (rule sum.cong[OF refl], rule sum.swap)
  finally show ?thesis
    by (simp add: coeff_inner_def sum_distrib_right)
qed

text \<open>A vector is the combination of the unit vectors, also when the coordinates are numbered by \<open>\<rho>\<close>. Reason: \<open>\<rho>\<close> is a bijection, so it only reorders the sum.\<close>

lemma vec_expansion:
  fixes x :: "real^'m::finite"
  assumes "bij_betw \<rho> {..<m} (UNIV :: 'm set)"
  shows "x = (\<Sum>i<m. x $ \<rho> i *\<^sub>R axis (\<rho> i) 1)"
proof -
  have "(\<Sum>i<m. x $ \<rho> i *\<^sub>R axis (\<rho> i) 1) = (\<Sum>a\<in>UNIV. x $ a *\<^sub>R axis a 1)"
    by (rule sum.reindex_bij_betw[OF assms])
  also have "\<dots> = x"
    by (simp add: basis_expansion scalar_mult_eq_scaleR[symmetric])
  finally show ?thesis
    by simp
qed

text \<open>A bilinear map is given by its values on pairs of unit vectors. Reason: expand both arguments and use bilinearity.\<close>

lemma bilinear_coordinates:
  fixes u :: "real^'m::finite \<Rightarrow> real^'n::finite \<Rightarrow> real"
  assumes u: "bilinear u" and \<rho>: "bij_betw \<rho> {..<m} (UNIV :: 'm set)"
    and \<kappa>: "bij_betw \<kappa> {..<n} (UNIV :: 'n set)"
  shows "u x b = bilinear_eval m n (\<lambda>a. u (axis (\<rho> (fst a)) 1) (axis (\<kappa> (snd a)) 1))
      (\<lambda>i. x $ \<rho> i) (\<lambda>j. b $ \<kappa> j)"
proof -
  have "u x b = u (\<Sum>i<m. x $ \<rho> i *\<^sub>R axis (\<rho> i) 1) (\<Sum>j<n. b $ \<kappa> j *\<^sub>R axis (\<kappa> j) 1)"
    using vec_expansion[OF \<rho>, of x] vec_expansion[OF \<kappa>, of b] by simp
  also have "\<dots> = (\<Sum>(i, j)\<in>{..<m} \<times> {..<n}.
      u (x $ \<rho> i *\<^sub>R axis (\<rho> i) 1) (b $ \<kappa> j *\<^sub>R axis (\<kappa> j) 1))"
    by (rule bilinear_sum[OF u])
  also have "\<dots> = bilinear_eval m n (\<lambda>a. u (axis (\<rho> (fst a)) 1) (axis (\<kappa> (snd a)) 1))
      (\<lambda>i. x $ \<rho> i) (\<lambda>j. b $ \<kappa> j)"
    unfolding bilinear_eval_grid
    by (intro sum.cong refl)
      (auto simp: bilinear_lmul[OF u] bilinear_rmul[OF u] mult_ac)
  finally show ?thesis .
qed

subsection \<open>Uniqueness of the Gram matrix\<close>

text \<open>A display that passes the check has a unique Gram matrix, whatever the number \<open>K\<close> of squares. Reason: the forms are independent because each one is the only form that contains its basis cell. By the first lemma of this theory all inner products are forced, and the sums of products depend on nothing else.\<close>

theorem unique_gram_display:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes check: "full_check m n C ps"
    and \<rho>: "bij_betw \<rho> {..<m} (UNIV :: 'm set)" and \<kappa>: "bij_betw \<kappa> {..<n} (UNIV :: 'n set)"
  shows "unique_gram K (length (display_forms m n C))
      (\<lambda>i. cells_form \<rho> \<kappa> (display_forms m n C ! i))"
proof -
  define B where "B = basis_cells m n C"
  define s where "s = length B"
  define f where "f i = cells_form \<rho> \<kappa> (display_forms m n C ! i)" for i
  have len: "length (display_forms m n C) = s"
    by (simp add: display_forms_def s_def B_def)
  have wf: "wf_display m n C" and d: "distinct (map fst C)"
    using check by (simp_all add: full_check_def)
  have dB: "distinct B"
    by (simp add: B_def basis_cells_def distinct_product)
  have inB: "B ! i \<in> set B" if "i < s" for i
    using that by (simp add: s_def)
  have form: "f i x b = bilinear_eval m n (ref_vec C (B ! i)) (\<lambda>i. x $ \<rho> i) (\<lambda>j. b $ \<kappa> j)"
    if "i < s" for i x b
  proof -
    have "B ! i \<in> set (basis_cells m n C)"
      using inB[OF that] by (simp add: B_def)
    then show ?thesis
      using that
      by (simp add: f_def cells_form_def display_forms_def bilinear_eval_ref_vec[OF wf d]
          s_def B_def)
  qed
  have reindex: "(\<Sum>i<s. h (B ! i)) = (\<Sum>p\<in>set B. h p)" for h :: "grid_cell \<Rightarrow> real"
    by (rule sum.reindex_bij_betw, rule bij_betw_nth[OF dB]) (simp_all add: s_def)
  have "independent_forms s f"
    unfolding independent_forms_def
  proof (intro allI impI)
    fix c j
    assume c: "\<forall>x b. (\<Sum>i<s. c i * f i x b) = 0" and j: "j < s"
    obtain p q where pq: "B ! j = (p, q)"
      by (metis surj_pair)
    have p: "p < m" and q: "q < n" and free: "map_of C (p, q) = None"
      using inB[OF j] pq by (auto simp: B_def basis_cells_def)
    have "f i (axis (\<rho> p) 1) (axis (\<kappa> q) 1) = (if i = j then 1 else 0)" if i: "i < s" for i
    proof -
      have "f i (axis (\<rho> p) 1) (axis (\<kappa> q) 1)
          = bilinear_eval m n (ref_vec C (B ! i)) (unit_coord p) (unit_coord q)"
        unfolding form[OF i]
        using p q bij_betw_imp_inj_on[OF \<rho>] bij_betw_imp_inj_on[OF \<kappa>]
        by (intro bilinear_eval_cong) (auto simp: axis_def unit_coord_def inj_on_eq_iff)
      also have "\<dots> = (if B ! i = B ! j then 1 else 0)"
        using p q free pq by (simp add: bilinear_eval_unit_coord ref_vec_def represented_by_def)
      finally show ?thesis
        using dB i j by (simp add: nth_eq_iff_index_eq s_def)
    qed
    then have "(\<Sum>i<s. c i * f i (axis (\<rho> p) 1) (axis (\<kappa> q) 1)) = (\<Sum>i<s. if i = j then c i else 0)"
      by (intro sum.cong) auto
    then show "c j = 0"
      using c j by simp
  qed
  moreover have "(\<Sum>k<K. u k x b * u k y c) = (\<Sum>i<s. f i x b * f i y c)"
    if u: "\<forall>k<K. bilinear (u k)" and sq: "\<forall>x b. (\<Sum>k<K. (u k x b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2)"
    for u x b y c
  proof -
    define v where "v k a = u k (axis (\<rho> (fst a)) 1) (axis (\<kappa> (snd a)) 1)" for k a
    have uv: "u k x b = bilinear_eval m n (v k) (\<lambda>i. x $ \<rho> i) (\<lambda>j. b $ \<kappa> j)"
      if "k < K" for k x b
      unfolding v_def[abs_def] using u that by (intro bilinear_coordinates \<rho> \<kappa>) blast
    have same: "(\<Sum>k<K. (bilinear_eval m n (v k) x' y')\<^sup>2) = display_form m n C x' y'" for x' y'
    proof -
      define X :: "real^'m" where "X = (\<chi> a. x' (the_inv_into {..<m} \<rho> a))"
      define Y :: "real^'n" where "Y = (\<chi> a. y' (the_inv_into {..<n} \<kappa> a))"
      have X: "X $ \<rho> i = x' i" if "i < m" for i
        using that by (simp add: X_def the_inv_into_f_f[OF bij_betw_imp_inj_on[OF \<rho>]])
      have Y: "Y $ \<kappa> j = y' j" if "j < n" for j
        using that by (simp add: Y_def the_inv_into_f_f[OF bij_betw_imp_inj_on[OF \<kappa>]])
      have eq: "bilinear_eval m n h x' y' = bilinear_eval m n h (\<lambda>i. X $ \<rho> i) (\<lambda>j. Y $ \<kappa> j)" for h
        by (rule bilinear_eval_cong) (simp_all add: X Y)
      have "(\<Sum>k<K. (bilinear_eval m n (v k) x' y')\<^sup>2) = (\<Sum>k<K. (u k X Y)\<^sup>2)"
        by (simp add: eq uv)
      also have "\<dots> = (\<Sum>i<s. (bilinear_eval m n (ref_vec C (B ! i)) x' y')\<^sup>2)"
        using sq by (simp add: form eq)
      also have "\<dots> = display_form m n C x' y'"
        unfolding display_form_def B_def[symmetric] by (rule reindex)
      finally show ?thesis .
    qed
    let ?x = "\<lambda>i. x $ \<rho> i" and ?b = "\<lambda>j. b $ \<kappa> j"
    let ?y = "\<lambda>i. y $ \<rho> i" and ?c = "\<lambda>j. c $ \<kappa> j"
    have "(\<Sum>k<K. u k x b * u k y c)
        = (\<Sum>k<K. bilinear_eval m n (v k) ?x ?b * bilinear_eval m n (v k) ?y ?c)"
      by (simp add: uv)
    also have "\<dots> = (\<Sum>p\<in>set B. bilinear_eval m n (ref_vec C p) ?x ?b
        * bilinear_eval m n (ref_vec C p) ?y ?c)"
      unfolding sum_bilinear_eval_product B_def
      by (intro sum.cong refl) (simp only: full_check_inner[OF check same])
    also have "\<dots> = (\<Sum>i<s. f i x b * f i y c)"
      unfolding reindex[symmetric] by (simp add: form)
    finally show ?thesis .
  qed
  ultimately show ?thesis
    unfolding unique_gram_def len f_def[abs_def] by blast
qed

end
