(*  Title:      Ident_Check.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   An executable check that a display on the reference table of the 6 by 6 grid can be written with fewer
   squares, and the proof that a check that passes gives the shorter sum of squares of bilinear forms.
*)

section \<open>Certificates that shorten a display\<close>

theory Ident_Check
  imports "Display_Reductions.Display_Reductions"
begin

paragraph \<open>Idea.\<close>

text \<open>A display on the table of 16 marked cells has one square \<open>z\<^sub>c\<^sup>2\<close> for each marked cell and one square
  \<open>(z\<^sub>a + z\<^sub>b)\<^sup>2\<close> for each union \<open>(a, b)\<close>, where \<open>z\<^sub>c = x\<^sub>i y\<^sub>j\<close> for the cell \<open>c = 6i + j\<close>. It can be written with
  one square fewer in two ways. If the pairwise products of its forms are linearly dependent, one square is
  saved (the quadratic relation of \<open>Display_Reductions\<close>, in an index type with as many elements as forms). If
  the sum of the squares equals, up to a positive factor, a sum of fewer squares of other forms with integer
  coefficients, the same sum is the shorter one. Both are polynomial identities in the monomials
  \<open>x\<^sub>i x\<^sub>k y\<^sub>j y\<^sub>l\<close>. The identity is checked by a function that gathers the coefficients of each monomial, and a
  theorem says that what the function accepts is true. No identity is proved one by one.\<close>

paragraph \<open>Scope.\<close>

text \<open>Nothing here depends on \<open>6 \<times> 6\<close> beyond the marked cells and the way a cell number is split into a row and a
  column. The theorems hold for any maps \<open>\<rho>\<close> and \<open>\<kappa>\<close> from the row and column numbers into the index types of the
  vectors, so they do not ask that they be bijections. This is NOT yet \<open>z\<^sub>2M(6,6) \<le> 25\<close>: it only says that a
  display shortens.\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a certificate of a third kind, neither a dependency of products nor a shorter sum of squares with
  integer coefficients, that shortens a display on this table?\<close>

subsection \<open>Forms, monomials and polynomials\<close>

type_synonym lf = "(nat \<times> int) list"
type_synonym mono = "nat \<times> nat \<times> nat \<times> nat"
type_synonym poly = "(mono \<times> int) list"

datatype cert = Scaled nat "(nat \<times> lf) list" | Dep "(nat \<times> nat \<times> int) list"

text \<open>The marked cells of the reference table, as \<open>6i + j\<close>. Rows: 111000, 100110, 100001, 010101, 010010,
  001011.\<close>

definition P_ref :: "nat list" where
  "P_ref = [0, 1, 2, 6, 9, 10, 12, 17, 19, 21, 23, 25, 28, 32, 34, 35]"

text \<open>The forms of the display, as lists of cells with integer coefficients: one for each marked cell and one
  for each union.\<close>

definition forms :: "(nat \<times> nat) list \<Rightarrow> lf list" where
  "forms A = map (\<lambda>c. [(c, 1)]) P_ref @ map (\<lambda>(a, b). [(a, 1), (b, 1)]) A"

definition cellv :: "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "cellv \<rho> \<kappa> c x y = x $ \<rho> (c div 6) * y $ \<kappa> (c mod 6)"

definition lfv :: "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> lf \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "lfv \<rho> \<kappa> f x y = sum_list (map (\<lambda>(c, a). real_of_int a * cellv \<rho> \<kappa> c x y) f)"

definition mval :: "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> mono \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "mval \<rho> \<kappa> m x y = (case m of (i, k, j, l) \<Rightarrow> x $ \<rho> i * x $ \<rho> k * y $ \<kappa> j * y $ \<kappa> l)"

definition peval :: "(nat \<Rightarrow> 'm::finite) \<Rightarrow> (nat \<Rightarrow> 'n::finite) \<Rightarrow> poly \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real" where
  "peval \<rho> \<kappa> P x y = sum_list (map (\<lambda>(m, c). real_of_int c * mval \<rho> \<kappa> m x y) P)"

text \<open>The monomial of the product of two cells has its row numbers and its column numbers in increasing order.\<close>

definition mk_mono :: "nat \<Rightarrow> nat \<Rightarrow> mono" where
  "mk_mono c c' = (min (c div 6) (c' div 6), max (c div 6) (c' div 6),
                   min (c mod 6) (c' mod 6), max (c mod 6) (c' mod 6))"

definition prodp :: "lf \<Rightarrow> lf \<Rightarrow> poly" where
  "prodp f g = concat (map (\<lambda>p. map (\<lambda>q. (mk_mono (fst p) (fst q), snd p * snd q)) g) f)"

definition scale :: "int \<Rightarrow> poly \<Rightarrow> poly" where
  "scale w P = map (\<lambda>(m, c). (m, w * c)) P"

fun add_term :: "mono \<times> int \<Rightarrow> poly \<Rightarrow> poly" where
  "add_term t [] = [t]"
| "add_term (m, c) ((m', c') # r) = (if m = m' then (m, c + c') # r else (m', c') # add_term (m, c) r)"

definition normp :: "poly \<Rightarrow> poly" where
  "normp P = foldr add_term P []"

text \<open>A polynomial is zero if all the coefficients of its normal form are zero.\<close>

definition zero_poly :: "poly \<Rightarrow> bool" where
  "zero_poly P = list_all (\<lambda>(m, c). c = 0) (normp P)"

subsection \<open>The check\<close>

definition sq_sum :: "lf list \<Rightarrow> poly" where
  "sq_sum Fs = concat (map (\<lambda>f. prodp f f) Fs)"

text \<open>Scaled certificate: \<open>d\<close> times the sum of the squares of the forms equals the sum of \<open>w\<close> times the square
  of \<open>q\<close> over the pairs \<open>(w, q)\<close> of \<open>Q\<close>, and \<open>Q\<close> has fewer terms than the display.\<close>

definition chk_scaled :: "(nat \<times> nat) list \<Rightarrow> nat \<Rightarrow> (nat \<times> lf) list \<Rightarrow> bool" where
  "chk_scaled A d Q =
    (0 < d \<and> list_all (\<lambda>(w, q). 0 < w) Q \<and> length Q < length (forms A) \<and>
     zero_poly (scale (int d) (sq_sum (forms A)) @
                scale (- 1) (concat (map (\<lambda>(w, q). scale (int w) (prodp q q)) Q))))"

text \<open>Dependency certificate: a nonempty list of triples \<open>(i, j, w)\<close> with \<open>i \<le> j\<close>, different pairs and
  \<open>w \<noteq> 0\<close>, such that the sum of \<open>w\<close> times the product of the forms \<open>i\<close> and \<open>j\<close> is zero.\<close>

definition chk_dep :: "(nat \<times> nat) list \<Rightarrow> (nat \<times> nat \<times> int) list \<Rightarrow> bool" where
  "chk_dep A cs =
    (let Fs = forms A in
     cs \<noteq> [] \<and> list_all (\<lambda>(i, j, w). i \<le> j \<and> j < length Fs \<and> w \<noteq> 0) cs \<and>
     distinct (map (\<lambda>(i, j, w). (i, j)) cs) \<and>
     zero_poly (concat (map (\<lambda>(i, j, w). scale w (prodp (Fs ! i) (Fs ! j))) cs)))"

definition chk_ident :: "(nat \<times> nat) list \<times> cert \<Rightarrow> bool" where
  "chk_ident z =
    (case z of (A, ce) \<Rightarrow>
      distinct A \<and> length A \<le> 8 \<and> list_all (\<lambda>(a, b). a < 36 \<and> b < 36) A \<and>
      (case ce of Scaled d Q \<Rightarrow> chk_scaled A d Q | Dep cs \<Rightarrow> chk_dep A cs))"

subsection \<open>The polynomial evaluates to the forms\<close>

lemma peval_Nil [simp]: "peval \<rho> \<kappa> [] x y = 0"
  unfolding peval_def by simp

lemma peval_Cons [simp]: "peval \<rho> \<kappa> ((m, c) # P) x y = real_of_int c * mval \<rho> \<kappa> m x y + peval \<rho> \<kappa> P x y"
  unfolding peval_def by simp

lemma peval_Cons2 [simp]:
  "peval \<rho> \<kappa> (p # P) x y = real_of_int (snd p) * mval \<rho> \<kappa> (fst p) x y + peval \<rho> \<kappa> P x y"
  by (cases p) simp

lemma peval_append: "peval \<rho> \<kappa> (P @ Q) x y = peval \<rho> \<kappa> P x y + peval \<rho> \<kappa> Q x y"
  by (induction P) (simp_all add: algebra_simps)

lemma peval_concat: "peval \<rho> \<kappa> (concat Ps) x y = sum_list (map (\<lambda>P. peval \<rho> \<kappa> P x y) Ps)"
  by (induction Ps) (simp_all add: peval_append)

lemma scale_Nil [simp]: "scale w [] = []"
  unfolding scale_def by simp

lemma scale_Cons [simp]: "scale w (a # P) = (fst a, w * snd a) # scale w P"
  unfolding scale_def by (cases a) simp

lemma peval_scale: "peval \<rho> \<kappa> (scale w P) x y = real_of_int w * peval \<rho> \<kappa> P x y"
  by (induction P) (simp_all add: algebra_simps)

lemma mval_mk: "mval \<rho> \<kappa> (mk_mono c c') x y = cellv \<rho> \<kappa> c x y * cellv \<rho> \<kappa> c' x y"
  unfolding mval_def mk_mono_def cellv_def
  by (cases "c div 6 \<le> c' div 6"; cases "c mod 6 \<le> c' mod 6") (simp_all add: min_def max_def algebra_simps)

lemma lfv_Nil [simp]: "lfv \<rho> \<kappa> [] x y = 0"
  unfolding lfv_def by simp

lemma lfv_Cons [simp]:
  "lfv \<rho> \<kappa> (q # f) x y = real_of_int (snd q) * cellv \<rho> \<kappa> (fst q) x y + lfv \<rho> \<kappa> f x y"
  unfolding lfv_def by (cases q) simp

lemma prodp_Nil [simp]: "prodp [] g = []"
  unfolding prodp_def by simp

lemma prodp_Cons:
  "prodp (q # f) g = map (\<lambda>q'. (mk_mono (fst q) (fst q'), snd q * snd q')) g @ prodp f g"
  unfolding prodp_def by simp

lemma peval_row:
  "peval \<rho> \<kappa> (map (\<lambda>q'. (mk_mono c (fst q'), a * snd q')) g) x y =
     real_of_int a * (cellv \<rho> \<kappa> c x y * lfv \<rho> \<kappa> g x y)"
  by (induction g) (simp_all add: mval_mk algebra_simps)

text \<open>The polynomial of a product is the product of the values. Reason: each pair of cells gives the
  monomial of the product of the cells, with the product of the coefficients.\<close>

lemma peval_prodp: "peval \<rho> \<kappa> (prodp f g) x y = lfv \<rho> \<kappa> f x y * lfv \<rho> \<kappa> g x y"
  by (induction f) (simp_all add: prodp_Cons peval_append peval_row algebra_simps)

lemma peval_add_term: "peval \<rho> \<kappa> (add_term t P) x y = peval \<rho> \<kappa> [t] x y + peval \<rho> \<kappa> P x y"
proof (induction P arbitrary: t)
  case Nil
  then show ?case
    by simp
next
  case (Cons p P)
  obtain m c where t: "t = (m, c)"
    by (cases t)
  obtain m' c' where p: "p = (m', c')"
    by (cases p)
  show ?case
    using Cons unfolding t p by (cases "m = m'") (simp_all add: algebra_simps)
qed

lemma peval_normp: "peval \<rho> \<kappa> (normp P) x y = peval \<rho> \<kappa> P x y"
  unfolding normp_def by (induction P) (simp_all add: peval_add_term)

lemma peval_zero_coeffs: "list_all (\<lambda>(m, c). c = 0) P \<Longrightarrow> peval \<rho> \<kappa> P x y = 0"
  by (induction P) (auto simp: list_all_iff)

text \<open>A polynomial accepted as zero vanishes at every point. Reason: the normal form has the same value and all
  its coefficients are zero.\<close>

lemma zero_poly_eval: "zero_poly P \<Longrightarrow> peval \<rho> \<kappa> P x y = 0"
  unfolding zero_poly_def using peval_zero_coeffs[of "normp P" \<rho> \<kappa> x y] peval_normp[of \<rho> \<kappa> P x y] by simp

lemma peval_sq_sum:
  "peval \<rho> \<kappa> (sq_sum Fs) x y = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs)"
  unfolding sq_sum_def peval_concat
  by (induction Fs) (simp_all add: peval_prodp power2_eq_square)

subsection \<open>Bilinearity\<close>

lemma bilinear_comb:
  fixes f g :: "'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes f: "bilinear f" and g: "bilinear g"
  shows "bilinear (\<lambda>x y. a * f x y + b * g x y)"
proof -
  have fy: "\<And>x. linear (\<lambda>y. f x y)" and fx: "\<And>y. linear (\<lambda>x. f x y)"
    and gy: "\<And>x. linear (\<lambda>y. g x y)" and gx: "\<And>y. linear (\<lambda>x. g x y)"
    using f g unfolding bilinear_def by simp_all
  show ?thesis
    unfolding bilinear_def
  proof (intro conjI allI)
    fix x
    show "linear (\<lambda>y. a * f x y + b * g x y)"
      by (rule linearI) (simp_all add: linear_add[OF fy] linear_add[OF gy] linear_scale[OF fy]
          linear_scale[OF gy] algebra_simps real_scaleR_def)
  next
    fix y
    show "linear (\<lambda>x. a * f x y + b * g x y)"
      by (rule linearI) (simp_all add: linear_add[OF fx] linear_add[OF gx] linear_scale[OF fx]
          linear_scale[OF gx] algebra_simps real_scaleR_def)
  qed
qed

lemma bilinear_zero: "bilinear (\<lambda>(x :: 'a::real_vector) (y :: 'b::real_vector). (0 :: real))"
  unfolding bilinear_def by (simp add: linear_zero)

lemma bilinear_cellv:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  shows "bilinear (cellv \<rho> \<kappa> c :: real^'m \<Rightarrow> real^'n \<Rightarrow> real)"
  unfolding bilinear_def cellv_def
proof (intro conjI allI)
  fix x :: "real^'m"
  show "linear (\<lambda>y :: real^'n. x $ \<rho> (c div 6) * y $ \<kappa> (c mod 6))"
    by (rule linearI) (simp_all add: algebra_simps real_scaleR_def)
next
  fix y :: "real^'n"
  show "linear (\<lambda>x :: real^'m. x $ \<rho> (c div 6) * y $ \<kappa> (c mod 6))"
    by (rule linearI) (simp_all add: algebra_simps real_scaleR_def)
qed

lemma bilinear_lfv:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  shows "bilinear (lfv \<rho> \<kappa> f :: real^'m \<Rightarrow> real^'n \<Rightarrow> real)"
proof (induction f)
  case Nil
  show ?case
    unfolding lfv_def using bilinear_zero by simp
next
  case (Cons p f)
  obtain c a where p: "p = (c, a)"
    by (cases p)
  have "lfv \<rho> \<kappa> (p # f) = (\<lambda>x y. real_of_int a * cellv \<rho> \<kappa> c x y + 1 * lfv \<rho> \<kappa> f x y)"
    unfolding p lfv_def by (rule ext)+ simp
  then show ?case
    using bilinear_comb[OF bilinear_cellv[of \<rho> \<kappa> c] Cons, where a = "real_of_int a" and b = 1] by simp
qed

lemma bilinear_sumfun:
  fixes h :: "'c \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes "finite S" and "\<And>a. a \<in> S \<Longrightarrow> bilinear (h a)"
  shows "bilinear (\<lambda>x y. \<Sum>a\<in>S. c a * h a x y)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  show ?case
    using bilinear_zero by simp
next
  case (insert p S)
  have "(\<lambda>x y. \<Sum>a\<in>insert p S. c a * h a x y) = (\<lambda>x y. c p * h p x y + 1 * (\<Sum>a\<in>S. c a * h a x y))"
    using insert.hyps by (intro ext) simp
  then show ?case
    using bilinear_comb[OF insert.prems(1)[of p] insert.IH, where a = "c p" and b = 1] insert.prems by simp
qed

subsection \<open>A scaled certificate shortens the display\<close>

text \<open>If \<open>d\<close> times the sum of the squares of the forms is the sum of \<open>w\<close> times squares of other forms, fewer in
  number, then the sum of the squares of the forms is a sum of squares of bilinear forms with one square fewer.
  Reason: the square root of \<open>w / d\<close> times each form works, and zero forms fill the remaining places.\<close>

lemma scaled_reduction:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes ok: "chk_scaled A d Q"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<length (forms A) - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)))"
proof -
  have d: "0 < d" and wq: "\<forall>x\<in>set Q. 0 < fst x" and len: "length Q < length (forms A)"
    and z: "zero_poly (scale (int d) (sq_sum (forms A)) @
        scale (- 1) (concat (map (\<lambda>(w, q). scale (int w) (prodp q q)) Q)))"
    using ok unfolding chk_scaled_def list_all_iff by (auto simp: case_prod_beta)
  have w: "\<And>t. t < length Q \<Longrightarrow> 0 < fst (Q ! t)"
    using wq nth_mem by blast
  have sumQ: "peval \<rho> \<kappa> (concat (map (\<lambda>(w, q). scale (int w) (prodp q q)) Q)) x y =
      sum_list (map (\<lambda>(w, q). real w * (lfv \<rho> \<kappa> q x y)\<^sup>2) Q)" for x y
    by (induction Q) (simp_all add: peval_append peval_scale peval_prodp power2_eq_square split: prod.splits)
  have id: "real d * sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)) =
      sum_list (map (\<lambda>(w, q). real w * (lfv \<rho> \<kappa> q x y)\<^sup>2) Q)" for x y
  proof -
    have "0 = peval \<rho> \<kappa> (scale (int d) (sq_sum (forms A)) @
        scale (- 1) (concat (map (\<lambda>(w, q). scale (int w) (prodp q q)) Q))) x y"
      using zero_poly_eval[OF z] by simp
    also have "\<dots> = real d * sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)) -
        sum_list (map (\<lambda>(w, q). real w * (lfv \<rho> \<kappa> q x y)\<^sup>2) Q)"
      unfolding peval_append peval_scale peval_sq_sum sumQ by simp
    finally show ?thesis
      by simp
  qed
  define g where "g t x y = (if t < length Q then sqrt (real (fst (Q ! t)) / real d) * lfv \<rho> \<kappa> (snd (Q ! t)) x y
      else 0)" for t x y
  have bil: "bilinear (g t)" for t
  proof (cases "t < length Q")
    case True
    have "g t = (\<lambda>x y. sqrt (real (fst (Q ! t)) / real d) * lfv \<rho> \<kappa> (snd (Q ! t)) x y +
        0 * lfv \<rho> \<kappa> (snd (Q ! t)) x y)"
      using True unfolding g_def by (intro ext) simp
    then show ?thesis
      using bilinear_comb[OF bilinear_lfv[of \<rho> \<kappa> "snd (Q ! t)"] bilinear_lfv[of \<rho> \<kappa> "snd (Q ! t)"],
          where a = "sqrt (real (fst (Q ! t)) / real d)" and b = 0] by simp
  next
    case False
    then have "g t = (\<lambda>x y. 0)"
      unfolding g_def by (intro ext) simp
    then show ?thesis
      using bilinear_zero by simp
  qed
  have main: "(\<Sum>t<length (forms A) - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A))" for x y
  proof -
    have "(\<Sum>t<length (forms A) - 1. (g t x y)\<^sup>2) = (\<Sum>t<length Q. (g t x y)\<^sup>2)"
      using len by (intro sum.mono_neutral_right) (auto simp: g_def)
    also have "\<dots> = (\<Sum>t<length Q. real (fst (Q ! t)) / real d * (lfv \<rho> \<kappa> (snd (Q ! t)) x y)\<^sup>2)"
    proof (rule sum.cong)
      fix t
      assume "t \<in> {..<length Q}"
      then have t: "t < length Q"
        by simp
      have "0 \<le> real (fst (Q ! t)) / real d"
        by simp
      then show "(g t x y)\<^sup>2 = real (fst (Q ! t)) / real d * (lfv \<rho> \<kappa> (snd (Q ! t)) x y)\<^sup>2"
        unfolding g_def using t by (simp add: power_mult_distrib)
    qed simp
    also have "\<dots> = (1 / real d) * sum_list (map (\<lambda>(w, q). real w * (lfv \<rho> \<kappa> q x y)\<^sup>2) Q)"
    proof -
      have "sum_list (map (\<lambda>(w, q). real w * (lfv \<rho> \<kappa> q x y)\<^sup>2) Q) =
          (\<Sum>t<length Q. real (fst (Q ! t)) * (lfv \<rho> \<kappa> (snd (Q ! t)) x y)\<^sup>2)"
        by (subst sum_list_sum_nth) (simp add: atLeast0LessThan case_prod_beta)
      then show ?thesis
        by (simp add: sum_distrib_left field_simps)
    qed
    also have "\<dots> = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A))"
      using id[of x y] d by (simp add: field_simps)
    finally show ?thesis .
  qed
  show ?thesis
    using bil main by blast
qed

subsection \<open>A dependency of products shortens the display\<close>

text \<open>A quadratic form with a sum of matrices is the sum of the quadratic forms.\<close>

lemma quad_sum:
  fixes M :: "'p \<Rightarrow> 'k::finite \<Rightarrow> 'k \<Rightarrow> real"
  assumes "finite S"
  shows "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. (\<Sum>p\<in>S. M p a b) * v a * v b) =
      (\<Sum>p\<in>S. \<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. M p a b * v a * v b)"
  using assms
proof (induction S rule: finite_induct)
  case empty
  then show ?case
    by simp
next
  case (insert p S)
  then show ?case
    by (simp add: sum.distrib distrib_right)
qed

text \<open>The index type \<open>'k\<close> has as many elements as the display has forms. Reason: the quadratic relation among
  the values of the forms is the one that \<open>sum_squares_one_quadratic_relation\<close> uses, with the symmetric matrix
  that puts half of each weight on each of the two orders of the pair.\<close>

lemma dep_gen:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite" and Fs :: "lf list"
    and cs :: "(nat \<times> nat \<times> int) list"
  assumes card: "CARD('k::finite) = length Fs"
    and ne: "cs \<noteq> []" and can: "\<forall>(i, j, w)\<in>set cs. i \<le> j \<and> j < length Fs \<and> w \<noteq> 0"
    and dist: "distinct (map (\<lambda>(i, j, w). (i, j)) cs)"
    and dep: "\<And>x y. sum_list (map (\<lambda>(i, j, w). real_of_int w *
        (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y)) cs) = 0"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<length Fs - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs))"
proof -
  define n where "n = length Fs"
  obtain e where e0: "bij_betw e {0..<CARD('k)} (UNIV :: 'k set)"
    using ex_bij_betw_nat_finite[of "UNIV :: 'k set"] by auto
  then have e: "bij_betw e {0..<n} (UNIV :: 'k set)"
    using card unfolding n_def by simp
  have inj: "inj_on e {0..<n}"
    by (rule bij_betw_imp_inj_on[OF e])
  define \<iota> where "\<iota> = inv_into {0..<n} e"
  have \<iota>e: "\<iota> (e i) = i" if "i < n" for i
    unfolding \<iota>_def using inv_into_f_f[OF inj] that by simp
  define l where "l a x y = lfv \<rho> \<kappa> (Fs ! \<iota> a) x y" for a x y
  have l_bil: "bilinear (l a)" for a
    unfolding l_def using bilinear_lfv by blast
  have l_e: "l (e i) x y = lfv \<rho> \<kappa> (Fs ! i) x y" if "i < n" for i x y
    unfolding l_def using \<iota>e[OF that] by simp
  have dcs: "distinct cs" and injp: "inj_on (\<lambda>(i, j, w). (i, j)) (set cs)"
    using dist by (simp_all add: distinct_map)
  have can': "\<And>i j w. (i, j, w) \<in> set cs \<Longrightarrow> i \<le> j \<and> j < n \<and> w \<noteq> 0"
    using can unfolding n_def by auto
  text \<open>The symmetric matrix of the relation.\<close>
  define \<delta> :: "nat \<Rightarrow> nat \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real" where
    "\<delta> i j a b = (if e i = a \<and> e j = b then 1 else 0)" for i j a b
  define M :: "nat \<times> nat \<times> int \<Rightarrow> 'k \<Rightarrow> 'k \<Rightarrow> real" where
    "M p a b = real_of_int (snd (snd p)) * (\<delta> (fst p) (fst (snd p)) a b + \<delta> (fst (snd p)) (fst p) a b) / 2"
    for p a b
  define A :: "'k \<Rightarrow> 'k \<Rightarrow> real" where "A a b = (\<Sum>p\<in>set cs. M p a b)" for a b
  have sym: "A a b = A b a" for a b
  proof -
    have "M p a b = M p b a" for p
      unfolding M_def \<delta>_def by (auto simp: conj_commute add.commute)
    then show ?thesis
      unfolding A_def by simp
  qed
  have pick: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<delta> i j a b * v a * v b) = v (e i) * v (e j)" for i j and v :: "'k \<Rightarrow> real"
  proof -
    have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<delta> i j a b * v a * v b) =
        (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. if b = e j then (if a = e i then v a * v b else 0) else 0)"
      by (intro sum.cong refl) (auto simp: \<delta>_def)
    then show ?thesis
      by simp
  qed
  have quad_one: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. M p a b * v a * v b) =
      real_of_int (snd (snd p)) * (v (e (fst p)) * v (e (fst (snd p))))" for p and v :: "'k \<Rightarrow> real"
  proof -
    let ?i = "fst p" and ?j = "fst (snd p)" and ?w = "real_of_int (snd (snd p))"
    have point: "M p a b * v a * v b = ?w / 2 * (\<delta> ?i ?j a b * v a * v b) + ?w / 2 * (\<delta> ?j ?i a b * v a * v b)" for a b
      unfolding M_def by (simp add: field_simps)
    have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. M p a b * v a * v b) =
        ?w / 2 * (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<delta> ?i ?j a b * v a * v b) +
        ?w / 2 * (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. \<delta> ?j ?i a b * v a * v b)"
      unfolding point by (simp only: sum.distrib sum_distrib_left)
    also have "\<dots> = ?w * (v (e ?i) * v (e ?j))"
      unfolding pick by (simp add: algebra_simps)
    finally show ?thesis .
  qed
  have quad: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A a b * v a * v b) =
      (\<Sum>p\<in>set cs. real_of_int (snd (snd p)) * (v (e (fst p)) * v (e (fst (snd p)))))" for v :: "'k \<Rightarrow> real"
    unfolding A_def quad_sum[OF finite_set] quad_one by simp
  obtain i0 j0 w0 rest where cs0: "cs = (i0, j0, w0) # rest"
    using ne by (cases cs) (auto simp: prod_eq_iff)
  have p0: "(i0, j0, w0) \<in> set cs"
    unfolding cs0 by simp
  have nz: "A (e i0) (e j0) \<noteq> 0"
  proof -
    have c0: "i0 \<le> j0" "j0 < n" "w0 \<noteq> 0"
      using can'[OF p0] by simp_all
    have Mval: "M p (e i0) (e j0) = (if p = (i0, j0, w0) then real_of_int w0 * (if i0 = j0 then 1 else 1 / 2) else 0)"
      if p: "p \<in> set cs" for p
    proof -
      obtain i j w where pp: "p = (i, j, w)"
        by (cases p) auto
      have ij: "i \<le> j" "j < n" "i < n"
        using can'[of i j w] p pp by simp_all
      have ei: "(e i = e i0) = (i = i0)" and ej: "(e j = e j0) = (j = j0)"
        and ej': "(e j = e i0) = (j = i0)" and ei': "(e i = e j0) = (i = j0)"
        using inj ij c0 unfolding inj_on_def by auto
      show ?thesis
      proof (cases "p = (i0, j0, w0)")
        case True
        then show ?thesis
          unfolding M_def \<delta>_def pp using c0 ei ej ej' ei' by (auto simp: field_simps)
      next
        case False
        have "(i, j) \<noteq> (i0, j0)"
          using False injp p p0 pp unfolding inj_on_def by force
        moreover have "\<not> (j = i0 \<and> i = j0)"
        proof
          assume "j = i0 \<and> i = j0"
          then have "i = j" "i0 = j0"
            using ij(1) c0(1) by auto
          then show False
            using \<open>(i, j) \<noteq> (i0, j0)\<close> \<open>j = i0 \<and> i = j0\<close> by simp
        qed
        ultimately have "\<not> (i = i0 \<and> j = j0)" "\<not> (j = i0 \<and> i = j0)"
          by simp_all
        then have "\<delta> i j (e i0) (e j0) = 0" "\<delta> j i (e i0) (e j0) = 0"
          unfolding \<delta>_def ei ej ej' ei' by simp_all
        then have "M p (e i0) (e j0) = 0"
          unfolding M_def pp by simp
        then show ?thesis
          using False by simp
      qed
    qed
    have "A (e i0) (e j0) = (\<Sum>p\<in>set cs. if p = (i0, j0, w0) then real_of_int w0 * (if i0 = j0 then 1 else 1 / 2) else 0)"
      unfolding A_def by (rule sum.cong[OF refl]) (use Mval in auto)
    also have "\<dots> = real_of_int w0 * (if i0 = j0 then 1 else 1 / 2)"
      using p0 by (simp add: sum.delta)
    finally show ?thesis
      using c0(3) by simp
  qed
  obtain T where T: "\<And>v. (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A a b * v a * v b) = 0 \<Longrightarrow>
      (\<Sum>a\<in>UNIV. (v a)\<^sup>2) = (\<Sum>t<CARD('k) - 1. (\<Sum>a\<in>UNIV. T t a * v a)\<^sup>2)"
    using sum_squares_one_quadratic_relation[where A = A, OF sym nz] by blast
  define g where "g t x y = (\<Sum>a\<in>UNIV. T t a * l a x y)" for t x y
  have bil: "bilinear (g t)" for t
  proof -
    have "g t = (\<lambda>x y. \<Sum>a\<in>UNIV. T t a * l a x y)"
      by (intro ext) (simp only: g_def)
    moreover have "bilinear (\<lambda>x y. \<Sum>a\<in>UNIV. T t a * l a x y)"
      by (rule bilinear_sumfun) (simp_all add: l_bil)
    ultimately show ?thesis
      by simp
  qed
  have rel: "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A a b * l a x y * l b x y) = 0" for x y
  proof -
    have "(\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. A a b * l a x y * l b x y) =
        (\<Sum>p\<in>set cs. real_of_int (snd (snd p)) * (l (e (fst p)) x y * l (e (fst (snd p))) x y))"
      using quad[of "\<lambda>a. l a x y"] by simp
    also have "\<dots> = sum_list (map (\<lambda>(i, j, w). real_of_int w *
        (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y)) cs)"
    proof -
      have "(\<Sum>p\<in>set cs. real_of_int (snd (snd p)) * (l (e (fst p)) x y * l (e (fst (snd p))) x y)) =
          sum_list (map (\<lambda>p. real_of_int (snd (snd p)) * (l (e (fst p)) x y * l (e (fst (snd p))) x y)) cs)"
        by (rule sum.distinct_set_conv_list[OF dcs])
      also have "\<dots> = sum_list (map (\<lambda>(i, j, w). real_of_int w *
          (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y)) cs)"
      proof (rule arg_cong[where f = sum_list], rule map_cong[OF refl])
        fix p
        assume p: "p \<in> set cs"
        obtain i j w where pp: "p = (i, j, w)"
          by (cases p) auto
        have "i < n" "j < n"
          using can'[of i j w] p pp by simp_all
        then show "real_of_int (snd (snd p)) * (l (e (fst p)) x y * l (e (fst (snd p))) x y) =
            (case p of (i, j, w) \<Rightarrow> real_of_int w * (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y))"
          by (simp add: pp l_e)
      qed
      finally show ?thesis .
    qed
    finally show ?thesis
      using dep by simp
  qed
  have "\<forall>x y. (\<Sum>t<length Fs - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs)"
  proof (intro allI)
    fix x y
    have "(\<Sum>a\<in>UNIV. (l a x y)\<^sup>2) = (\<Sum>t<CARD('k) - 1. (\<Sum>a\<in>UNIV. T t a * l a x y)\<^sup>2)"
      using T[of "\<lambda>a. l a x y"] rel by simp
    moreover have "(\<Sum>a\<in>UNIV. (l a x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs)"
    proof -
      have "(\<Sum>a\<in>UNIV. (l a x y)\<^sup>2) = (\<Sum>i\<in>{0..<n}. (l (e i) x y)\<^sup>2)"
        by (rule sum.reindex_bij_betw[OF e, symmetric])
      also have "\<dots> = (\<Sum>i\<in>{0..<n}. (lfv \<rho> \<kappa> (Fs ! i) x y)\<^sup>2)"
        by (rule sum.cong[OF refl]) (simp add: l_e)
      also have "\<dots> = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs)"
        unfolding n_def by (subst sum_list_sum_nth) (simp add: atLeast0LessThan)
      finally show ?thesis .
    qed
    ultimately show "(\<Sum>t<length Fs - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) Fs)"
      unfolding g_def using card by simp
  qed
  with bil show ?thesis
    by blast
qed

text \<open>A dependency certificate that passes the check gives the shorter sum. Reason: the number of forms is
  16 plus the number of unions, which is at most 24, and \<open>dep_gen\<close> is used with the index type of that size.\<close>

lemma dep_reduction:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes ok: "chk_dep A cs" and A8: "length A \<le> 8"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<length (forms A) - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)))"
proof -
  define Fs where "Fs = forms A"
  have ne: "cs \<noteq> []" and can: "\<forall>(i, j, w)\<in>set cs. i \<le> j \<and> j < length Fs \<and> w \<noteq> 0"
    and dist: "distinct (map (\<lambda>(i, j, w). (i, j)) cs)"
    and z: "zero_poly (concat (map (\<lambda>(i, j, w). scale w (prodp (Fs ! i) (Fs ! j))) cs))"
    using ok unfolding chk_dep_def Fs_def Let_def list_all_iff by auto
  have dep: "sum_list (map (\<lambda>(i, j, w). real_of_int w *
      (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y)) cs) = 0" for x y
  proof -
    have "peval \<rho> \<kappa> (concat (map (\<lambda>(i, j, w). scale w (prodp (Fs ! i) (Fs ! j))) cs)) x y =
        sum_list (map (\<lambda>(i, j, w). real_of_int w * (lfv \<rho> \<kappa> (Fs ! i) x y * lfv \<rho> \<kappa> (Fs ! j) x y)) cs)"
      by (induction cs) (simp_all add: peval_append peval_scale peval_prodp split: prod.splits)
    then show ?thesis
      using zero_poly_eval[OF z, where \<rho> = \<rho> and \<kappa> = \<kappa> and x = x and y = y] by simp
  qed
  have len: "length Fs = 16 + length A"
    unfolding Fs_def forms_def P_ref_def by simp
  have n: "length Fs = 16 \<or> length Fs = 17 \<or> length Fs = 18 \<or> length Fs = 19 \<or> length Fs = 20 \<or>
      length Fs = 21 \<or> length Fs = 22 \<or> length Fs = 23 \<or> length Fs = 24"
    using len A8 by linarith
  show ?thesis
    using n
  proof (elim disjE)
    assume h: "length Fs = 16"
    show ?thesis
      using dep_gen[where 'k = "16", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 17"
    show ?thesis
      using dep_gen[where 'k = "17", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 18"
    show ?thesis
      using dep_gen[where 'k = "18", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 19"
    show ?thesis
      using dep_gen[where 'k = "19", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 20"
    show ?thesis
      using dep_gen[where 'k = "20", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 21"
    show ?thesis
      using dep_gen[where 'k = "21", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 22"
    show ?thesis
      using dep_gen[where 'k = "22", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 23"
    show ?thesis
      using dep_gen[where 'k = "23", OF _ ne can dist dep] h by (simp add: Fs_def)
  next
    assume h: "length Fs = 24"
    show ?thesis
      using dep_gen[where 'k = "24", OF _ ne can dist dep] h by (simp add: Fs_def)
  qed
qed

subsection \<open>The general theorem\<close>

text \<open>An identity that passes the check shortens the display. Reason: it is either a scaled certificate or a
  dependency of products, and each has its own theorem above.\<close>

theorem ident_shortens:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes ok: "chk_ident (A, ce)"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<length (forms A) - 1. (g t x y)\<^sup>2) = sum_list (map (\<lambda>f. (lfv \<rho> \<kappa> f x y)\<^sup>2) (forms A)))"
proof (cases ce)
  case (Scaled d Q)
  then show ?thesis
    using ok scaled_reduction[of A d Q \<rho> \<kappa>] unfolding chk_ident_def by simp
next
  case (Dep cs)
  then show ?thesis
    using ok dep_reduction[of A cs \<rho> \<kappa>] unfolding chk_ident_def by simp
qed

end
