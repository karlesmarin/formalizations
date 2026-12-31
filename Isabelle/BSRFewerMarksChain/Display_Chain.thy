(*  Title:      Display_Chain.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   A checked local chain on a display bounds from below the number of squares of its form.
*)

section \<open>Local chains and lower bounds for the length of biquadratic sums of squares\<close>

theory Display_Chain
  imports Complex_Main
begin

text \<open>A display on an \<open>m \<times> n\<close> grid is a list of components: a centre cell with its list of leaves. A component
without leaves is a hole. Every cell that is not a centre is a basis cell, and it carries one bilinear form:
the sum of the monomials of the cell itself and of the centre it is attached to, if any. The display
form is the sum of the squares of these bilinear forms.

A local chain is a list of deductions on the inner products of the coefficient vectors. The main theorem says that,
if a chain passes an executable check, then every representation of the display form as a sum of \<open>r\<close> squares of
bilinear forms has \<open>r\<close> at least equal to the number of basis cells. The deduction rule is the local rule of
Ouyang, Qi and Yu for extended displays.\<close>

type_synonym grid_cell = "nat \<times> nat"
type_synonym display = "(grid_cell \<times> grid_cell list) list"
type_synonym rectangle = "nat \<times> nat \<times> nat \<times> nat"

subsection \<open>The executable check\<close>

definition represented_by :: "display \<Rightarrow> grid_cell \<Rightarrow> grid_cell list" where
  "represented_by C a = (case map_of C a of None \<Rightarrow> [a] | Some L \<Rightarrow> L)"

definition basis_cells :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> grid_cell list" where
  "basis_cells m n C = filter (\<lambda>a. map_of C a = None) (List.product [0..<m] [0..<n])"

fun rectangle_of :: "grid_cell \<Rightarrow> grid_cell \<Rightarrow> rectangle" where
  "rectangle_of (i, j) (k, l) = (min i k, max i k, min j l, max j l)"

definition known_zero :: "rectangle list \<Rightarrow> grid_cell \<Rightarrow> grid_cell \<Rightarrow> bool" where
  "known_zero Z a b \<longleftrightarrow> fst a = fst b \<or> snd a = snd b \<or> rectangle_of a b \<in> set Z"

definition in_grid :: "nat \<Rightarrow> nat \<Rightarrow> grid_cell \<Rightarrow> bool" where
  "in_grid m n a \<longleftrightarrow> fst a < m \<and> snd a < n"

datatype chain_step = Activate grid_cell | Mark_Zero grid_cell grid_cell grid_cell

fun chain_run :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> chain_step list \<Rightarrow> grid_cell list \<Rightarrow> rectangle list \<Rightarrow> rectangle list option" where
  "chain_run m n C [] A Z = Some Z"
| "chain_run m n C (Activate c # ps) A Z =
    (case map_of C c of None \<Rightarrow> None
     | Some L \<Rightarrow> if \<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). known_zero Z a b then chain_run m n C ps (c # A) Z else None)"
| "chain_run m n C (Mark_Zero x b c # ps) A Z =
    (case map_of C c of None \<Rightarrow> None
     | Some L \<Rightarrow> if c \<in> set A \<and> x \<in> set (c # L) \<and> in_grid m n b \<and> (\<forall>y \<in> set (c # L). y = x \<or> known_zero Z y b)
        then chain_run m n C ps A (rectangle_of x b # Z) else None)"

definition wf_display :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> bool" where
  "wf_display m n C \<longleftrightarrow>
    (\<forall>(c, L) \<in> set C. in_grid m n c \<and> (\<forall>l \<in> set L. in_grid m n l \<and> map_of C l = None))"

definition chain_check :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> chain_step list \<Rightarrow> bool" where
  "chain_check m n C ps \<longleftrightarrow> wf_display m n C \<and>
    (case chain_run m n C ps [] [] of None \<Rightarrow> False
     | Some Z \<Rightarrow> \<forall>a \<in> set (basis_cells m n C). \<forall>b \<in> set (basis_cells m n C). known_zero Z a b)"

subsection \<open>Bilinear forms and polarization\<close>

definition bilinear_eval :: "nat \<Rightarrow> nat \<Rightarrow> (grid_cell \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "bilinear_eval m n f x y = (\<Sum>i<m. \<Sum>j<n. f (i, j) * x i * y j)"

definition unit_coord :: "nat \<Rightarrow> nat \<Rightarrow> real" where
  "unit_coord i = (\<lambda>k. if k = i then 1 else 0)"

lemma bilinear_eval_add_left: "bilinear_eval m n f (\<lambda>i. x i + x' i) y = bilinear_eval m n f x y + bilinear_eval m n f x' y"
  by (simp add: bilinear_eval_def algebra_simps sum.distrib)

lemma bilinear_eval_add_right: "bilinear_eval m n f x (\<lambda>j. y j + y' j) = bilinear_eval m n f x y + bilinear_eval m n f x y'"
  by (simp add: bilinear_eval_def algebra_simps sum.distrib)

lemma bilinear_eval_unit_coord:
  assumes "i < m" and "j < n"
  shows "bilinear_eval m n f (unit_coord i) (unit_coord j) = f (i, j)"
proof -
  have "bilinear_eval m n f (unit_coord i) (unit_coord j) = (\<Sum>i'<m. \<Sum>j'<n. if j' = j then (if i' = i then f (i, j) else 0) else 0)"
    unfolding bilinear_eval_def unit_coord_def by (intro sum.cong refl) auto
  then show ?thesis
    using assms by simp
qed

lemma polarization_four_terms:
  fixes a b c d :: real
  shows "(a + b + (c + d))\<^sup>2 - (a + c)\<^sup>2 - (b + d)\<^sup>2 - (a + b)\<^sup>2 - (c + d)\<^sup>2 + a\<^sup>2 + b\<^sup>2 + c\<^sup>2 + d\<^sup>2
    = 2 * (a * d + b * c)"
  by (simp add: power2_eq_square algebra_simps)

definition coeff_inner :: "'k set \<Rightarrow> ('k \<Rightarrow> grid_cell \<Rightarrow> real) \<Rightarrow> grid_cell \<Rightarrow> grid_cell \<Rightarrow> real" where
  "coeff_inner K f a b = (\<Sum>k\<in>K. f k a * f k b)"

lemma pol_of_form:
  fixes f :: "'k \<Rightarrow> grid_cell \<Rightarrow> real"
  assumes "i < m" "k < m" "j < n" "l < n"
    and Q: "\<And>x y. Q x y = (\<Sum>h\<in>K. (bilinear_eval m n (f h) x y)\<^sup>2)"
  shows "2 * (coeff_inner K f (i, j) (k, l) + coeff_inner K f (i, l) (k, j)) =
    Q (\<lambda>t. unit_coord i t + unit_coord k t) (\<lambda>t. unit_coord j t + unit_coord l t)
    - Q (\<lambda>t. unit_coord i t + unit_coord k t) (unit_coord j) - Q (\<lambda>t. unit_coord i t + unit_coord k t) (unit_coord l)
    - Q (unit_coord i) (\<lambda>t. unit_coord j t + unit_coord l t) - Q (unit_coord k) (\<lambda>t. unit_coord j t + unit_coord l t)
    + Q (unit_coord i) (unit_coord j) + Q (unit_coord i) (unit_coord l) + Q (unit_coord k) (unit_coord j) + Q (unit_coord k) (unit_coord l)"
proof -
  have "2 * (coeff_inner K f (i, j) (k, l) + coeff_inner K f (i, l) (k, j)) =
      (\<Sum>h\<in>K. 2 * (f h (i, j) * f h (k, l) + f h (i, l) * f h (k, j)))"
    unfolding coeff_inner_def by (simp add: sum.distrib sum_distrib_left algebra_simps)
  also have "\<dots> = (\<Sum>h\<in>K.
      (f h (i, j) + f h (i, l) + (f h (k, j) + f h (k, l)))\<^sup>2 - (f h (i, j) + f h (k, j))\<^sup>2
      - (f h (i, l) + f h (k, l))\<^sup>2 - (f h (i, j) + f h (i, l))\<^sup>2 - (f h (k, j) + f h (k, l))\<^sup>2
      + (f h (i, j))\<^sup>2 + (f h (i, l))\<^sup>2 + (f h (k, j))\<^sup>2 + (f h (k, l))\<^sup>2)"
    by (rule sum.cong[OF refl]) (simp only: polarization_four_terms)
  finally show ?thesis
    unfolding Q bilinear_eval_add_left bilinear_eval_add_right
    by (simp add: bilinear_eval_unit_coord assms(1-4) sum.distrib sum_subtractf)
qed

subsection \<open>Soundness\<close>

definition ref_vec :: "display \<Rightarrow> grid_cell \<Rightarrow> grid_cell \<Rightarrow> real" where
  "ref_vec C p a = (if p \<in> set (represented_by C a) then 1 else 0)"

lemma square_expand:
  fixes f :: "'k \<Rightarrow> 'c \<Rightarrow> real"
  shows "(\<Sum>k\<in>K. (f k c - (\<Sum>l\<in>S. f k l))\<^sup>2) =
    (\<Sum>k\<in>K. f k c * f k c) - 2 * (\<Sum>l\<in>S. \<Sum>k\<in>K. f k c * f k l) + (\<Sum>l\<in>S. \<Sum>l'\<in>S. \<Sum>k\<in>K. f k l * f k l')"
proof -
  have "(\<Sum>k\<in>K. (f k c - (\<Sum>l\<in>S. f k l))\<^sup>2) =
      (\<Sum>k\<in>K. f k c * f k c - 2 * (\<Sum>l\<in>S. f k c * f k l) + (\<Sum>l\<in>S. \<Sum>l'\<in>S. f k l * f k l'))"
  proof (rule sum.cong[OF refl])
    fix k
    have p: "(\<Sum>l\<in>S. \<Sum>l'\<in>S. f k l * f k l') = (\<Sum>l\<in>S. f k l) * (\<Sum>l\<in>S. f k l)"
      by (rule sum_product[symmetric])
    have q: "(\<Sum>l\<in>S. f k c * f k l) = f k c * (\<Sum>l\<in>S. f k l)"
      by (rule sum_distrib_left[symmetric])
    show "(f k c - (\<Sum>l\<in>S. f k l))\<^sup>2 =
        f k c * f k c - 2 * (\<Sum>l\<in>S. f k c * f k l) + (\<Sum>l\<in>S. \<Sum>l'\<in>S. f k l * f k l')"
      unfolding p q by (simp add: power2_eq_square left_diff_distrib right_diff_distrib)
  qed
  also have "\<dots> = (\<Sum>k\<in>K. f k c * f k c) - 2 * (\<Sum>k\<in>K. \<Sum>l\<in>S. f k c * f k l)
      + (\<Sum>k\<in>K. \<Sum>l\<in>S. \<Sum>l'\<in>S. f k l * f k l')"
    by (simp only: sum.distrib sum_subtractf sum_distrib_left)
  also have "(\<Sum>k\<in>K. \<Sum>l\<in>S. f k c * f k l) = (\<Sum>l\<in>S. \<Sum>k\<in>K. f k c * f k l)"
    by (rule sum.swap)
  also have "(\<Sum>k\<in>K. \<Sum>l\<in>S. \<Sum>l'\<in>S. f k l * f k l') = (\<Sum>l\<in>S. \<Sum>k\<in>K. \<Sum>l'\<in>S. f k l * f k l')"
    by (rule sum.swap)
  also have "\<dots> = (\<Sum>l\<in>S. \<Sum>l'\<in>S. \<Sum>k\<in>K. f k l * f k l')"
    by (rule sum.cong[OF refl], rule sum.swap)
  finally show ?thesis .
qed

locale display_representation =
  fixes m n r :: nat and C :: display and v :: "nat \<Rightarrow> grid_cell \<Rightarrow> real"
  assumes wf: "wf_display m n C"
    and same: "\<And>x y. (\<Sum>k<r. (bilinear_eval m n (v k) x y)\<^sup>2) = (\<Sum>p\<in>set (basis_cells m n C). (bilinear_eval m n (ref_vec C p) x y)\<^sup>2)"
begin

definition gram_diff :: "grid_cell \<Rightarrow> grid_cell \<Rightarrow> real" where
  "gram_diff a b = coeff_inner {..<r} v a b - coeff_inner (set (basis_cells m n C)) (ref_vec C) a b"

lemma D_sym: "gram_diff a b = gram_diff b a"
  unfolding gram_diff_def coeff_inner_def by (simp add: mult.commute)

lemma D_skew:
  assumes "i < m" "k < m" "j < n" "l < n"
  shows "gram_diff (i, j) (k, l) = - gram_diff (i, l) (k, j)"
proof -
  let ?Q = "\<lambda>x y. \<Sum>k<r. (bilinear_eval m n (v k) x y)\<^sup>2"
  note 1 = pol_of_form[OF assms, where Q = ?Q and K = "{..<r}" and f = v, OF refl]
  note 2 = pol_of_form[OF assms, where Q = ?Q and K = "set (basis_cells m n C)" and f = "ref_vec C", OF same]
  have "2 * (coeff_inner {..<r} v (i, j) (k, l) + coeff_inner {..<r} v (i, l) (k, j)) =
      2 * (coeff_inner (set (basis_cells m n C)) (ref_vec C) (i, j) (k, l) + coeff_inner (set (basis_cells m n C)) (ref_vec C) (i, l) (k, j))"
    by (rule trans[OF 1 2[symmetric]])
  then show ?thesis
    unfolding gram_diff_def by simp
qed

lemma D_line:
  assumes "in_grid m n a" "in_grid m n b" "fst a = fst b \<or> snd a = snd b"
  shows "gram_diff a b = 0"
proof -
  obtain i j k l where ab: "a = (i, j)" "b = (k, l)"
    by (metis surj_pair)
  have "i < m" "k < m" "j < n" "l < n"
    using assms ab by (auto simp: in_grid_def)
  note s = D_skew[OF this]
  from assms(3) ab consider "i = k" | "j = l"
    by auto
  then show ?thesis
  proof cases
    case 1
    then show ?thesis
      using s D_sym[of "(i, l)" "(i, j)"] ab by simp
  next
    case 2
    then show ?thesis
      using s ab by simp
  qed
qed

definition sound_marks :: "rectangle list \<Rightarrow> bool" where
  "sound_marks Z \<longleftrightarrow> (\<forall>a b. in_grid m n a \<longrightarrow> in_grid m n b \<longrightarrow> rectangle_of a b \<in> set Z \<longrightarrow> gram_diff a b = 0)"

definition active_centres :: "grid_cell list \<Rightarrow> bool" where
  "active_centres A \<longleftrightarrow> (\<forall>c \<in> set A. \<forall>L. map_of C c = Some L \<longrightarrow> (\<forall>b. gram_diff c b = (\<Sum>l\<in>set L. gram_diff l b)))"

lemma null_D:
  assumes "sound_marks Z" "known_zero Z a b" "in_grid m n a" "in_grid m n b"
  shows "gram_diff a b = 0"
  using assms D_line unfolding sound_marks_def known_zero_def by blast

lemma lab_D:
  assumes "rectangle_of a b = rectangle_of x y" "gram_diff x y = 0" "in_grid m n x" "in_grid m n y"
  shows "gram_diff a b = 0"
proof -
  obtain i j k l where ab: "a = (i, j)" "b = (k, l)"
    by (metis surj_pair)
  obtain i' j' k' l' where xy: "x = (i', j')" "y = (k', l')"
    by (metis surj_pair)
  have r: "i' < m" "k' < m" "j' < n" "l' < n"
    using assms(3,4) xy by (auto simp: in_grid_def)
  have rows: "(i = i' \<and> k = k') \<or> (i = k' \<and> k = i')"
    using assms(1) ab xy by (auto simp: min_def max_def split: if_splits)
  have cols: "(j = j' \<and> l = l') \<or> (j = l' \<and> l = j')"
    using assms(1) ab xy by (auto simp: min_def max_def split: if_splits)
  have z1: "gram_diff (i', j') (k', l') = 0"
    using assms(2) xy by simp
  then have z2: "gram_diff (i', l') (k', j') = 0"
    using D_skew[OF r] by simp
  show ?thesis
    using rows cols ab z1 z2 D_sym[of "(k', l')" "(i', j')"] D_sym[of "(k', j')" "(i', l')"] by auto
qed

lemma leaves_in_grid:
  assumes "map_of C c = Some L"
  shows "in_grid m n c" and "\<And>l. l \<in> set L \<Longrightarrow> in_grid m n l" and "\<And>l. l \<in> set L \<Longrightarrow> map_of C l = None"
  using map_of_SomeD[OF assms] wf unfolding wf_display_def by auto

lemma ref_centre:
  assumes "map_of C c = Some L"
  shows "ref_vec C p c = (\<Sum>l\<in>set L. ref_vec C p l)"
proof -
  have "(\<Sum>l\<in>set L. ref_vec C p l) = (\<Sum>l\<in>set L. if l = p then 1 else 0)"
    by (rule sum.cong) (use leaves_in_grid(3)[OF assms] in \<open>auto simp: ref_vec_def represented_by_def\<close>)
  then show ?thesis
    using assms by (simp add: ref_vec_def represented_by_def)
qed

lemma pol_centre:
  assumes "\<And>k. k \<in> K \<Longrightarrow> f k c = (\<Sum>l\<in>S. f k l)"
  shows "coeff_inner K f c b = (\<Sum>l\<in>S. coeff_inner K f l b)"
proof -
  have "coeff_inner K f c b = (\<Sum>k\<in>K. \<Sum>l\<in>S. f k l * f k b)"
    unfolding coeff_inner_def by (rule sum.cong[OF refl]) (simp add: assms sum_distrib_right)
  then show ?thesis
    unfolding coeff_inner_def by (simp add: sum.swap[of _ S K])
qed

lemma activation:
  assumes c: "map_of C c = Some L"
    and z: "\<And>a b. a \<in> set (c # L) \<Longrightarrow> b \<in> set (c # L) \<Longrightarrow> gram_diff a b = 0"
  shows "gram_diff c b = (\<Sum>l\<in>set L. gram_diff l b)"
proof -
  let ?B = "set (basis_cells m n C)"
  have eq: "(\<Sum>k<r. v k a * v k b) = (\<Sum>p\<in>?B. ref_vec C p a * ref_vec C p b)"
    if "a \<in> set (c # L)" "b \<in> set (c # L)" for a b
    using z[OF that] unfolding gram_diff_def coeff_inner_def by simp
  have "(\<Sum>k<r. (v k c - (\<Sum>l\<in>set L. v k l))\<^sup>2) = (\<Sum>p\<in>?B. (ref_vec C p c - (\<Sum>l\<in>set L. ref_vec C p l))\<^sup>2)"
    unfolding square_expand by (simp add: eq)
  also have "\<dots> = 0"
    by (simp add: ref_centre[OF c])
  finally have "\<forall>k\<in>{..<r}. (v k c - (\<Sum>l\<in>set L. v k l))\<^sup>2 = 0"
    by (subst (asm) sum_nonneg_eq_0_iff) auto
  then have "v k c = (\<Sum>l\<in>set L. v k l)" if "k \<in> {..<r}" for k
    using that by simp
  then have "coeff_inner {..<r} v c b = (\<Sum>l\<in>set L. coeff_inner {..<r} v l b)"
    by (rule pol_centre)
  moreover have "coeff_inner ?B (ref_vec C) c b = (\<Sum>l\<in>set L. coeff_inner ?B (ref_vec C) l b)"
    by (rule pol_centre) (rule ref_centre[OF c])
  ultimately show ?thesis
    unfolding gram_diff_def by (simp add: sum_subtractf)
qed

lemma run_sound:
  assumes "chain_run m n C ps A Z = Some Z'" "active_centres A" "sound_marks Z"
  shows "sound_marks Z'"
  using assms
proof (induction ps arbitrary: A Z)
  case Nil
  then show ?case by simp
next
  case (Cons s ps)
  show ?case
  proof (cases s)
    case (Activate c)
    then obtain L where L: "map_of C c = Some L"
      and z: "\<forall>a \<in> set (c # L). \<forall>b \<in> set (c # L). known_zero Z a b"
      and r: "chain_run m n C ps (c # A) Z = Some Z'"
      using Cons.prems(1) by (auto split: option.splits if_splits)
    have ins: "in_grid m n a" if "a \<in> set (c # L)" for a
      using that leaves_in_grid(1)[OF L] leaves_in_grid(2)[OF L, of a] by (cases "a = c") simp_all
    have "gram_diff a b = 0" if "a \<in> set (c # L)" "b \<in> set (c # L)" for a b
      using null_D[OF Cons.prems(3)] z ins that by blast
    then have "\<forall>b. gram_diff c b = (\<Sum>l\<in>set L. gram_diff l b)"
      using activation[OF L] by blast
    then have "active_centres (c # A)"
      using Cons.prems(2) L unfolding active_centres_def by auto
    then show ?thesis
      using Cons.IH[OF r] Cons.prems(3) by blast
  next
    case (Mark_Zero x b c)
    then obtain L where L: "map_of C c = Some L"
      and cA: "c \<in> set A" and x: "x \<in> set (c # L)" and b: "in_grid m n b"
      and z: "\<forall>y \<in> set (c # L). y = x \<or> known_zero Z y b"
      and r: "chain_run m n C ps A (rectangle_of x b # Z) = Some Z'"
      using Cons.prems(1) by (auto split: option.splits if_splits)
    have ins: "in_grid m n a" if "a \<in> set (c # L)" for a
      using that leaves_in_grid(1)[OF L] leaves_in_grid(2)[OF L, of a] by (cases "a = c") simp_all
    have o: "gram_diff y b = 0" if "y \<in> set (c # L)" "y \<noteq> x" for y
      using null_D[OF Cons.prems(3)] z ins b that by blast
    have rel: "gram_diff c b = (\<Sum>l\<in>set L. gram_diff l b)"
      using Cons.prems(2) cA L unfolding active_centres_def by blast
    have cL: "c \<notin> set L"
    proof
      assume "c \<in> set L"
      then have "map_of C c = None"
        by (rule leaves_in_grid(3)[OF L])
      with L show False
        by simp
    qed
    have "gram_diff x b = 0"
    proof (cases "x = c")
      case True
      then have "(\<Sum>l\<in>set L. gram_diff l b) = 0"
        using o cL by (intro sum.neutral) auto
      then show ?thesis
        using rel True by simp
    next
      case False
      then have xL: "x \<in> set L"
        using x by simp
      then have "(\<Sum>l\<in>set L. gram_diff l b) = gram_diff x b + (\<Sum>l\<in>set L - {x}. gram_diff l b)"
        by (simp add: sum.remove)
      also have "(\<Sum>l\<in>set L - {x}. gram_diff l b) = 0"
        using o by (intro sum.neutral) auto
      finally show ?thesis
        using rel o[of c] False by simp
    qed
    then have "sound_marks (rectangle_of x b # Z)"
      using Cons.prems(3) lab_D[of _ _ x b] ins[OF x] b unfolding sound_marks_def by auto
    then show ?thesis
      using Cons.IH[OF r] Cons.prems(2) by blast
  qed
qed

end

subsection \<open>Orthonormal vectors\<close>

lemma orthonormal_card_le:
  fixes v :: "nat \<Rightarrow> 'c \<Rightarrow> real"
  assumes fin: "finite B"
    and on: "\<And>a b. a \<in> B \<Longrightarrow> b \<in> B \<Longrightarrow> (\<Sum>k<r. v k a * v k b) = (if a = b then 1 else 0)"
  shows "card B \<le> r"
proof -
  have col: "(\<Sum>a\<in>B. v h a * v h a) \<le> 1" if "h < r" for h
  proof -
    let ?s = "\<Sum>a\<in>B. v h a * v h a"
    define u where "u k = (\<Sum>a\<in>B. v h a * v k a)" for k
    have "(\<Sum>k<r. (u k)\<^sup>2) = (\<Sum>k<r. \<Sum>a\<in>B. \<Sum>b\<in>B. (v h a * v h b) * (v k a * v k b))"
      unfolding u_def power2_eq_square by (simp add: sum_product algebra_simps)
    also have "\<dots> = (\<Sum>a\<in>B. \<Sum>k<r. \<Sum>b\<in>B. (v h a * v h b) * (v k a * v k b))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>a\<in>B. \<Sum>b\<in>B. \<Sum>k<r. (v h a * v h b) * (v k a * v k b))"
      by (rule sum.cong[OF refl], rule sum.swap)
    also have "\<dots> = (\<Sum>a\<in>B. \<Sum>b\<in>B. if a = b then v h a * v h b else 0)"
      by (intro sum.cong refl) (simp add: sum_distrib_left[symmetric] on)
    also have "\<dots> = ?s"
      using fin by simp
    finally have total: "(\<Sum>k<r. (u k)\<^sup>2) = ?s" .
    have "(u h)\<^sup>2 \<le> (\<Sum>k<r. (u k)\<^sup>2)"
      using that by (intro member_le_sum) auto
    then have le: "?s * ?s \<le> ?s"
      using total by (simp add: u_def power2_eq_square)
    show ?thesis
    proof (rule ccontr)
      assume "\<not> ?s \<le> 1"
      then have "?s * 1 < ?s * ?s"
        by (intro mult_strict_left_mono) auto
      then show False
        using le by simp
    qed
  qed
  have "real (card B) = (\<Sum>a\<in>B. \<Sum>k<r. v k a * v k a)"
    using on by simp
  also have "\<dots> = (\<Sum>k<r. \<Sum>a\<in>B. v k a * v k a)"
    by (rule sum.swap)
  also have "\<dots> \<le> (\<Sum>k<r. 1)"
    by (rule sum_mono) (use col in auto)
  finally show ?thesis
    by simp
qed

subsection \<open>The main theorem\<close>

definition display_form :: "nat \<Rightarrow> nat \<Rightarrow> display \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "display_form m n C x y = (\<Sum>p\<in>set (basis_cells m n C). (bilinear_eval m n (ref_vec C p) x y)\<^sup>2)"

subsection \<open>The display form written out\<close>

definition centres_of :: "display \<Rightarrow> grid_cell \<Rightarrow> grid_cell list" where
  "centres_of C p = map fst (filter (\<lambda>(c, L). p \<in> set L) C)"

lemma bilinear_eval_ref_vec:
  assumes wf: "wf_display m n C" and d: "distinct (map fst C)" and p: "p \<in> set (basis_cells m n C)"
  shows "bilinear_eval m n (ref_vec C p) x y = x (fst p) * y (snd p) + (\<Sum>a\<leftarrow>centres_of C p. x (fst a) * y (snd a))"
proof -
  let ?g = "\<lambda>a. x (fst a) * y (snd a)"
  let ?A = "{..<m} \<times> {..<n}"
  let ?S = "insert p (set (centres_of C p))"
  have mem: "a \<in> set (centres_of C p) \<longleftrightarrow> (\<exists>L. map_of C a = Some L \<and> p \<in> set L)" for a
    unfolding map_of_eq_Some_iff[OF d] centres_of_def by force
  have pn: "map_of C p = None"
    using p by (simp add: basis_cells_def)
  have pA: "p \<in> ?A"
    by (cases p) (use p in \<open>auto simp: basis_cells_def\<close>)
  have "a \<in> ?A" if "a \<in> set (centres_of C p)" for a
  proof -
    obtain L where "map_of C a = Some L"
      using \<open>a \<in> set (centres_of C p)\<close> mem by blast
    then have "in_grid m n a"
      using map_of_SomeD wf unfolding wf_display_def by fast
    then show ?thesis
      by (cases a) (simp add: in_grid_def)
  qed
  with pA have sub: "?S \<subseteq> ?A"
    by blast
  have fin: "finite ?A"
    by simp
  have iff: "p \<in> set (represented_by C a) \<longleftrightarrow> a \<in> ?S" for a
    using mem[of a] pn by (cases "map_of C a") (auto simp: represented_by_def)
  have "bilinear_eval m n (ref_vec C p) x y = (\<Sum>a\<in>?A. ref_vec C p a * x (fst a) * y (snd a))"
    unfolding bilinear_eval_def by (simp add: sum.cartesian_product case_prod_unfold)
  also have "\<dots> = (\<Sum>a\<in>?A. if a \<in> ?S then ?g a else 0)"
    by (rule sum.cong[OF refl]) (simp only: ref_vec_def iff mult_1 mult_zero_left split: if_split, simp)
  also have "\<dots> = sum ?g (?A \<inter> ?S)"
    by (rule sum.inter_restrict[OF fin, symmetric])
  also have "\<dots> = sum ?g ?S"
    by (simp only: Int_absorb1[OF sub])
  also have "\<dots> = ?g p + sum ?g (set (centres_of C p))"
    by (rule sum.insert) (simp_all add: mem pn)
  also have "sum ?g (set (centres_of C p)) = (\<Sum>a\<leftarrow>centres_of C p. ?g a)"
    by (rule sum.distinct_set_conv_list) (simp add: centres_of_def distinct_map_filter d)
  finally show ?thesis .
qed

lemma display_form_list:
  assumes "wf_display m n C" and "distinct (map fst C)"
  shows "display_form m n C x y =
    (\<Sum>p\<leftarrow>basis_cells m n C. (x (fst p) * y (snd p) + (\<Sum>a\<leftarrow>centres_of C p. x (fst a) * y (snd a)))\<^sup>2)"
proof -
  have "distinct (basis_cells m n C)"
    by (simp add: basis_cells_def distinct_product)
  then have "display_form m n C x y = (\<Sum>p\<leftarrow>basis_cells m n C. (bilinear_eval m n (ref_vec C p) x y)\<^sup>2)"
    unfolding display_form_def by (rule sum.distinct_set_conv_list)
  also have "\<dots> = (\<Sum>p\<leftarrow>basis_cells m n C. (x (fst p) * y (snd p) + (\<Sum>a\<leftarrow>centres_of C p. x (fst a) * y (snd a)))\<^sup>2)"
    by (intro arg_cong[where f = sum_list] map_cong refl) (simp add: bilinear_eval_ref_vec[OF assms])
  finally show ?thesis .
qed

theorem chain_lower_bound:
  fixes b :: "nat \<Rightarrow> grid_cell \<Rightarrow> real"
  assumes ch: "chain_check m n C ps"
    and sq: "\<And>x y. (\<Sum>k<r. (\<Sum>i<m. \<Sum>j<n. b k (i, j) * x i * y j)\<^sup>2) = display_form m n C x y"
  shows "length (basis_cells m n C) \<le> r"
proof -
  let ?B = "set (basis_cells m n C)"
  interpret display_representation m n r C b
    using ch sq by unfold_locales (simp_all add: chain_check_def display_form_def bilinear_eval_def)
  obtain Z where Z: "chain_run m n C ps [] [] = Some Z" "\<forall>a\<in>?B. \<forall>c\<in>?B. known_zero Z a c"
    using ch unfolding chain_check_def by (auto split: option.splits)
  have "sound_marks Z"
    by (rule run_sound[OF Z(1)]) (simp_all add: active_centres_def sound_marks_def)
  then have d: "gram_diff a c = 0" if "a \<in> ?B" "c \<in> ?B" for a c
    using null_D[of Z a c] Z(2) that by (auto simp: basis_cells_def in_grid_def)
  have rf: "ref_vec C p a = (if p = a then 1 else 0)" if "a \<in> ?B" for p a
    using that by (auto simp: ref_vec_def represented_by_def basis_cells_def)
  have on: "(\<Sum>k<r. b k a * b k c) = (if a = c then 1 else 0)" if "a \<in> ?B" "c \<in> ?B" for a c
  proof -
    have "(\<Sum>k<r. b k a * b k c) = (\<Sum>p\<in>?B. ref_vec C p a * ref_vec C p c)"
      using d[OF that] unfolding gram_diff_def coeff_inner_def by simp
    also have "\<dots> = (\<Sum>p\<in>?B. if p = a then (if a = c then 1 else 0) else 0)"
      by (rule sum.cong) (use that in \<open>auto simp: rf\<close>)
    also have "\<dots> = (if a = c then 1 else 0)"
      using that by simp
    finally show ?thesis .
  qed
  have "card ?B \<le> r"
    by (rule orthonormal_card_le[where v = b, OF finite_set on])
  moreover have "distinct (basis_cells m n C)"
    by (simp add: basis_cells_def distinct_product)
  ultimately show ?thesis
    by (simp add: distinct_card)
qed

end
