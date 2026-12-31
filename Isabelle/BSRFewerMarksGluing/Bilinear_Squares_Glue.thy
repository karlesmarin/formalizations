(*  Title:      Bilinear_Squares_Glue.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Gluing sums of squares of bilinear forms in disjoint x variables: the number of squares is
   at least the sum of the lengths of the blocks.
*)

section \<open>Gluing sums of squares of bilinear forms\<close>

theory Bilinear_Squares_Glue
  imports "HOL-Analysis.Analysis"
begin

paragraph \<open>Idea.\<close>

text \<open>In a representation of the whole sum, uniqueness of the Gram matrix fixes the part that belongs to each block. The part that mixes two blocks is a combination of products of their forms that vanishes identically, so independence of the products makes it zero. The blocks then occupy mutually orthogonal spaces, and their dimensions add up.\<close>

paragraph \<open>Scope.\<close>

text \<open>Both hypotheses are sufficient. Neither is shown to be necessary, and the theorem does not produce the change of variables that makes the products independent.\<close>

paragraph \<open>Open.\<close>

text \<open>For which blocks does a linear map \<open>A\<close> with \<open>A (A b) = 0\<close> exist whose twist makes the products of two copies independent? We can test a given \<open>A\<close>, but we have no criterion for its existence.\<close>

text \<open>
  Blocks of bilinear forms in separate \<open>x\<close> variables and common variables \<open>b\<close> are added. If
  each block has a unique Gram matrix and the products of the forms of any two blocks are
  linearly independent, then every representation of the sum as a sum of squares of bilinear
  forms has at least as many terms as there are forms in all blocks together.

  The case of two blocks without any change of the variables \<open>b\<close>, for displays with five
  columns, is Lemma 9.1 of Ouyang, Qi and Yu, arXiv:2611.13858. It is not claimed here as new.
\<close>

subsection \<open>Hypotheses\<close>

definition independent_forms ::
  "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> bool" where
  "independent_forms s f \<longleftrightarrow>
     (\<forall>c. (\<forall>x b. (\<Sum>i<s. c i * f i x b) = 0) \<longrightarrow> (\<forall>i<s. c i = 0))"

text \<open>Uniqueness of the Gram matrix, with respect to representations by \<open>K\<close> squares: every
  such representation has the same Gram kernel as the given one.\<close>

definition unique_gram ::
  "nat \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real) \<Rightarrow> bool" where
  "unique_gram K s f \<longleftrightarrow> independent_forms s f \<and>
     (\<forall>u. (\<forall>k<K. bilinear (u k)) \<and> (\<forall>x b. (\<Sum>k<K. (u k x b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2))
        \<longrightarrow> (\<forall>x b y c. (\<Sum>k<K. u k x b * u k y c) = (\<Sum>i<s. f i x b * f i y c)))"

text \<open>Independence of the products of the forms of two blocks.\<close>

definition cross_independent ::
  "nat \<Rightarrow> (nat \<Rightarrow> 'a \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> (nat \<Rightarrow> 'c \<Rightarrow> 'b \<Rightarrow> real) \<Rightarrow> bool" where
  "cross_independent s f t g \<longleftrightarrow>
     (\<forall>C. (\<forall>x z b. (\<Sum>i<s. \<Sum>j<t. C i j * (f i x b * g j z b)) = 0)
        \<longrightarrow> (\<forall>i<s. \<forall>j<t. C i j = 0))"

subsection \<open>Two facts on finite families of real functions\<close>

text \<open>Finitely many linearly independent functions have dual functionals that are finite combinations of evaluations.
  Reason: a function outside the span of the others is separated from them at finitely many points.\<close>

lemma dual_functionals:
  fixes g :: "'i \<Rightarrow> 'w \<Rightarrow> real"
  assumes "finite I"
    and "\<And>c. (\<And>w. (\<Sum>i\<in>I. c i * g i w) = 0) \<Longrightarrow> \<forall>i\<in>I. c i = 0"
  shows "\<exists>T \<alpha>. finite T \<and>
      (\<forall>i\<in>I. \<forall>j\<in>I. (\<Sum>w\<in>T. \<alpha> i w * g j w) = (if i = j then 1 else 0))"
  using assms
proof (induction I rule: finite_induct)
  case empty
  then show ?case
    by auto
next
  case (insert a I)
  have "\<forall>i\<in>I. c i = 0" if c: "\<And>w. (\<Sum>i\<in>I. c i * g i w) = 0" for c
  proof -
    have "(\<Sum>i\<in>insert a I. (c(a := 0)) i * g i w) = 0" for w
    proof -
      have "(\<Sum>i\<in>I. (c(a := 0)) i * g i w) = (\<Sum>i\<in>I. c i * g i w)"
        using insert.hyps by (intro sum.cong) auto
      then show ?thesis
        using insert.hyps c by simp
    qed
    then have "\<forall>i\<in>insert a I. (c(a := 0)) i = 0"
      by (rule insert.prems)
    then show ?thesis
      using insert.hyps by (metis fun_upd_apply insertCI)
  qed
  then obtain T \<alpha> where T: "finite T"
    and dual: "\<And>i j. i \<in> I \<Longrightarrow> j \<in> I \<Longrightarrow> (\<Sum>w\<in>T. \<alpha> i w * g j w) = (if i = j then 1 else 0)"
    using insert.IH by blast
  define D where "D i h = (\<Sum>w\<in>T. \<alpha> i w * h w)" for i and h :: "'w \<Rightarrow> real"
  define r where "r w = g a w - (\<Sum>i\<in>I. D i (g a) * g i w)" for w
  have "\<exists>w0. r w0 \<noteq> 0"
  proof (rule ccontr)
    assume "\<nexists>w0. r w0 \<noteq> 0"
    then have r0: "r w = 0" for w
      by blast
    define c where "c i = (if i = a then 1 else - D i (g a))" for i
    have "(\<Sum>i\<in>insert a I. c i * g i w) = 0" for w
    proof -
      have "(\<Sum>i\<in>I. c i * g i w) = (\<Sum>i\<in>I. - (D i (g a) * g i w))"
        using insert.hyps by (intro sum.cong) (auto simp: c_def)
      then show ?thesis
        using insert.hyps r0[of w] by (simp add: c_def r_def sum_negf)
    qed
    then have "\<forall>i\<in>insert a I. c i = 0"
      by (rule insert.prems)
    then show False
      by (simp add: c_def)
  qed
  then obtain w0 where w0: "r w0 \<noteq> 0"
    by blast
  define T' where "T' = insert w0 T"
  define E where "E h = (h w0 - (\<Sum>i\<in>I. D i h * g i w0)) / r w0" for h
  define \<beta> where "\<beta> w =
      ((if w = w0 then 1 else 0) - (\<Sum>i\<in>I. (if w \<in> T then \<alpha> i w else 0) * g i w0)) / r w0" for w
  define \<gamma> where
    "\<gamma> i w = (if i = a then \<beta> w else (if w \<in> T then \<alpha> i w else 0) - D i (g a) * \<beta> w)" for i w
  have T': "finite T'"
    using T by (simp add: T'_def)
  have D': "(\<Sum>w\<in>T'. (if w \<in> T then \<alpha> i w else 0) * h w) = D i h" for i h
  proof -
    have "(\<Sum>w\<in>T'. (if w \<in> T then \<alpha> i w else 0) * h w)
        = (\<Sum>w\<in>T. (if w \<in> T then \<alpha> i w else 0) * h w)"
      using T' by (intro sum.mono_neutral_right) (auto simp: T'_def)
    then show ?thesis
      by (simp add: D_def)
  qed
  have E': "(\<Sum>w\<in>T'. \<beta> w * h w) = E h" for h
  proof -
    have "(\<Sum>w\<in>T'. \<beta> w * h w)
        = (\<Sum>w\<in>T'. ((if w = w0 then h w else 0)
            - (\<Sum>i\<in>I. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))) / r w0)"
    proof (rule sum.cong[OF refl])
      fix w
      have "(\<Sum>i\<in>I. (if w \<in> T then \<alpha> i w else 0) * g i w0) * h w
          = (\<Sum>i\<in>I. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))"
        unfolding sum_distrib_right by (simp add: mult_ac)
      then show "\<beta> w * h w = ((if w = w0 then h w else 0)
          - (\<Sum>i\<in>I. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))) / r w0"
        by (simp add: \<beta>_def left_diff_distrib diff_divide_distrib)
    qed
    also have "\<dots> = ((\<Sum>w\<in>T'. (if w = w0 then h w else 0))
          - (\<Sum>w\<in>T'. \<Sum>i\<in>I. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))) / r w0"
      by (simp only: sum_divide_distrib[symmetric] sum_subtractf)
    also have "(\<Sum>w\<in>T'. (if w = w0 then h w else 0)) = h w0"
      using T' by (simp add: T'_def)
    also have "(\<Sum>w\<in>T'. \<Sum>i\<in>I. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))
        = (\<Sum>i\<in>I. \<Sum>w\<in>T'. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>i\<in>I. D i h * g i w0)"
    proof (rule sum.cong[OF refl])
      fix i
      show "(\<Sum>w\<in>T'. g i w0 * ((if w \<in> T then \<alpha> i w else 0) * h w)) = D i h * g i w0"
        unfolding sum_distrib_left[symmetric] D' by (rule mult.commute)
    qed
    finally show ?thesis
      by (simp add: E_def)
  qed
  have E_old: "E (g j) = 0" if "j \<in> I" for j
  proof -
    have "(\<Sum>i\<in>I. D i (g j) * g i w0) = (\<Sum>i\<in>I. if i = j then g i w0 else 0)"
      using that by (intro sum.cong) (auto simp: D_def dual)
    then show ?thesis
      using that insert.hyps by (simp add: E_def)
  qed
  have E_new: "E (g a) = 1"
    using w0 by (simp add: E_def r_def)
  have \<gamma>: "(\<Sum>w\<in>T'. \<gamma> i w * h w) = (if i = a then E h else D i h - D i (g a) * E h)" for i h
  proof (cases "i = a")
    case True
    then show ?thesis
      by (simp add: \<gamma>_def E')
  next
    case False
    have "(\<Sum>w\<in>T'. \<gamma> i w * h w)
        = (\<Sum>w\<in>T'. (if w \<in> T then \<alpha> i w else 0) * h w) - D i (g a) * (\<Sum>w\<in>T'. \<beta> w * h w)"
      unfolding sum_distrib_left sum_subtractf[symmetric]
      using False by (intro sum.cong) (auto simp: \<gamma>_def algebra_simps)
    then show ?thesis
      using False by (simp add: D' E')
  qed
  have "(\<Sum>w\<in>T'. \<gamma> i w * g j w) = (if i = j then 1 else 0)"
    if i: "i \<in> insert a I" and j: "j \<in> insert a I" for i j
  proof (cases "i = a")
    case True
    then show ?thesis
      using j E_old E_new insert.hyps by (auto simp: \<gamma>)
  next
    case False
    then have iI: "i \<in> I"
      using i by simp
    show ?thesis
    proof (cases "j = a")
      case True
      then show ?thesis
        using False E_new by (simp add: \<gamma>)
    next
      case ja: False
      then have jI: "j \<in> I"
        using j by simp
      have "D i (g j) = (if i = j then 1 else 0)"
        unfolding D_def by (rule dual[OF iI jI])
      then show ?thesis
        using False E_old[OF jI] by (simp add: \<gamma>)
    qed
  qed
  then show ?case
    using T' by blast
qed

text \<open>There are at most \<open>card P\<close> linearly independent functions on a finite set \<open>P\<close>.
  Reason: such functions are vectors with \<open>card P\<close> coordinates.\<close>

lemma card_independent_functions:
  fixes e :: "'i \<Rightarrow> 'p \<Rightarrow> real"
  assumes "finite P" "finite I"
    and "\<And>d. (\<And>p. p \<in> P \<Longrightarrow> (\<Sum>i\<in>I. d i * e i p) = 0) \<Longrightarrow> \<forall>i\<in>I. d i = 0"
  shows "card I \<le> card P"
  using assms
proof (induction P arbitrary: I e rule: finite_induct)
  case empty
  have "\<forall>i\<in>I. (1::real) = 0"
    by (rule empty.prems(2)) simp
  then have "I = {}"
    by auto
  then show ?case
    by simp
next
  case (insert p P)
  show ?case
  proof (cases "\<forall>i\<in>I. e i p = 0")
    case True
    have "card I \<le> card P"
    proof (rule insert.IH[OF insert.prems(1)])
      fix d assume d: "\<And>q. q \<in> P \<Longrightarrow> (\<Sum>i\<in>I. d i * e i q) = 0"
      show "\<forall>i\<in>I. d i = 0"
      proof (rule insert.prems(2))
        fix q assume "q \<in> insert p P"
        then show "(\<Sum>i\<in>I. d i * e i q) = 0"
          using d True by auto
      qed
    qed
    then show ?thesis
      using insert.hyps by simp
  next
    case False
    then obtain a where a: "a \<in> I" "e a p \<noteq> 0"
      by blast
    define e' where "e' i q = e i q - e i p / e a p * e a q" for i q
    have "card (I - {a}) \<le> card P"
    proof (rule insert.IH)
      show "finite (I - {a})"
        using insert.prems(1) by simp
      fix d assume d: "\<And>q. q \<in> P \<Longrightarrow> (\<Sum>i\<in>I - {a}. d i * e' i q) = 0"
      define m where "m = (\<Sum>i\<in>I - {a}. d i * e i p) / e a p"
      define d' where "d' = d(a := - m)"
      have split: "(\<Sum>i\<in>I. d' i * e i q) = (\<Sum>i\<in>I - {a}. d i * e i q) - m * e a q" for q
      proof -
        have "(\<Sum>i\<in>I - {a}. d' i * e i q) = (\<Sum>i\<in>I - {a}. d i * e i q)"
          by (intro sum.cong) (auto simp: d'_def)
        then show ?thesis
          using sum.remove[OF insert.prems(1) a(1), of "\<lambda>i. d' i * e i q"]
          by (simp add: d'_def)
      qed
      have e': "(\<Sum>i\<in>I - {a}. d i * e' i q) = (\<Sum>i\<in>I - {a}. d i * e i q) - m * e a q" for q
        unfolding m_def sum_divide_distrib sum_distrib_right sum_subtractf[symmetric]
        by (intro sum.cong) (auto simp: e'_def algebra_simps)
      have "\<forall>i\<in>I. d' i = 0"
      proof (rule insert.prems(2))
        fix q assume q: "q \<in> insert p P"
        show "(\<Sum>i\<in>I. d' i * e i q) = 0"
        proof (cases "q = p")
          case True
          then show ?thesis
            using a by (simp add: split m_def)
        next
          case False
          then have "q \<in> P"
            using q by simp
          then show ?thesis
            using d[of q] by (simp add: split e')
        qed
      qed
      then have zero: "d' i = 0" if "i \<in> I" for i
        using that by blast
      show "\<forall>i\<in>I - {a}. d i = 0"
      proof
        fix i assume "i \<in> I - {a}"
        then show "d i = 0"
          using zero[of i] by (simp add: d'_def)
      qed
    qed
    moreover have "card I = Suc (card (I - {a}))"
      using card.remove[OF insert.prems(1) a(1)] .
    ultimately show ?thesis
      using insert.hyps by simp
  qed
qed

subsection \<open>The coefficients of a block\<close>

text \<open>Two families with the same Gram kernel differ by a matrix with orthonormal columns,
  provided the second family is linearly independent.
  Reason: the dual functionals of \<open>f\<close>, applied to \<open>u\<close>, define the matrix \<open>Q\<close>. Equality of the kernels makes the sum of the squares of \<open>u k w - (\<Sum>i<s. Q k i * f i w)\<close> zero and makes the columns of \<open>Q\<close> orthonormal. Independence of \<open>f\<close> is what provides the functionals.\<close>

lemma orthonormal_coefficients:
  fixes f u :: "nat \<Rightarrow> 'w \<Rightarrow> real"
  assumes indep: "\<And>c. (\<And>w. (\<Sum>i<s. c i * f i w) = 0) \<Longrightarrow> \<forall>i<s. c i = 0"
    and kernel: "\<And>v w. (\<Sum>k<K. u k v * u k w) = (\<Sum>i<s. f i v * f i w)"
  shows "\<exists>Q. (\<forall>k<K. \<forall>w. u k w = (\<Sum>i<s. Q k i * f i w)) \<and>
      (\<forall>i<s. \<forall>j<s. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0))"
proof -
  have "\<exists>T \<alpha>. finite T \<and>
      (\<forall>i\<in>{..<s}. \<forall>j\<in>{..<s}. (\<Sum>w\<in>T. \<alpha> i w * f j w) = (if i = j then 1 else 0))"
    by (rule dual_functionals) (use indep in auto)
  then obtain T \<alpha> where T: "finite T"
    and dual: "\<And>i j. i < s \<Longrightarrow> j < s \<Longrightarrow> (\<Sum>w\<in>T. \<alpha> i w * f j w) = (if i = j then 1 else 0)"
    by auto
  define Q where "Q k i = (\<Sum>w\<in>T. \<alpha> i w * u k w)" for k i
  have uQ: "(\<Sum>k<K. u k v * Q k i) = f i v" if i: "i < s" for v i
  proof -
    have "(\<Sum>k<K. u k v * Q k i) = (\<Sum>w\<in>T. \<alpha> i w * (\<Sum>k<K. u k v * u k w))"
      unfolding Q_def sum_distrib_left by (subst sum.swap) (simp add: mult_ac)
    also have "\<dots> = (\<Sum>w\<in>T. \<Sum>j<s. f j v * (\<alpha> i w * f j w))"
      by (simp add: kernel sum_distrib_left mult_ac)
    also have "\<dots> = (\<Sum>j<s. f j v * (\<Sum>w\<in>T. \<alpha> i w * f j w))"
      unfolding sum_distrib_left by (rule sum.swap)
    also have "\<dots> = (\<Sum>j<s. if i = j then f j v else 0)"
      using i by (intro sum.cong) (auto simp: dual)
    finally show ?thesis
      using i by simp
  qed
  have QQ: "(\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0)" if i: "i < s" and j: "j < s" for i j
  proof -
    have "(\<Sum>k<K. Q k i * Q k j) = (\<Sum>k<K. \<Sum>w\<in>T. \<alpha> i w * (u k w * Q k j))"
      unfolding Q_def[of _ i] sum_distrib_right by (simp add: mult_ac)
    also have "\<dots> = (\<Sum>w\<in>T. \<alpha> i w * (\<Sum>k<K. u k w * Q k j))"
      unfolding sum_distrib_left by (rule sum.swap)
    also have "\<dots> = (\<Sum>w\<in>T. \<alpha> i w * f j w)"
      using j by (simp add: uQ)
    finally show ?thesis
      using i j by (simp add: dual)
  qed
  have "u k w = (\<Sum>i<s. Q k i * f i w)" if k: "k < K" for k w
  proof -
    define h where "h k = (\<Sum>i<s. Q k i * f i w)" for k
    have uh: "(\<Sum>k<K. u k w * h k) = (\<Sum>i<s. f i w * f i w)"
    proof -
      have "(\<Sum>k<K. u k w * h k) = (\<Sum>i<s. f i w * (\<Sum>k<K. u k w * Q k i))"
        unfolding h_def sum_distrib_left by (subst sum.swap) (simp add: mult_ac)
      then show ?thesis
        by (simp add: uQ)
    qed
    have hQ: "(\<Sum>k<K. h k * Q k i) = f i w" if i: "i < s" for i
    proof -
      have "(\<Sum>k<K. h k * Q k i) = (\<Sum>k<K. \<Sum>j<s. f j w * (Q k j * Q k i))"
        unfolding h_def sum_distrib_right by (simp add: mult_ac)
      also have "\<dots> = (\<Sum>j<s. f j w * (\<Sum>k<K. Q k j * Q k i))"
        unfolding sum_distrib_left by (rule sum.swap)
      also have "\<dots> = (\<Sum>j<s. if j = i then f j w else 0)"
        using i by (intro sum.cong) (auto simp: QQ)
      finally show ?thesis
        using i by simp
    qed
    have hh: "(\<Sum>k<K. h k * h k) = (\<Sum>i<s. f i w * f i w)"
    proof -
      have "(\<Sum>k<K. h k * h k) = (\<Sum>k<K. \<Sum>i<s. f i w * (h k * Q k i))"
      proof (rule sum.cong[OF refl])
        fix k
        have "h k * h k = h k * (\<Sum>i<s. Q k i * f i w)"
          by (simp add: h_def)
        then show "h k * h k = (\<Sum>i<s. f i w * (h k * Q k i))"
          by (simp add: sum_distrib_left mult_ac)
      qed
      also have "\<dots> = (\<Sum>i<s. f i w * (\<Sum>k<K. h k * Q k i))"
        unfolding sum_distrib_left by (rule sum.swap)
      also have "\<dots> = (\<Sum>i<s. f i w * f i w)"
        by (simp add: hQ)
      finally show ?thesis .
    qed
    have "(\<Sum>k<K. (u k w - h k)\<^sup>2)
        = (\<Sum>k<K. u k w * u k w) - 2 * (\<Sum>k<K. u k w * h k) + (\<Sum>k<K. h k * h k)"
      by (simp add: power2_eq_square algebra_simps sum.distrib sum_subtractf sum_distrib_left)
    also have "\<dots> = 0"
      by (simp add: kernel uh hh)
    finally have "(\<Sum>k<K. (u k w - h k)\<^sup>2) = 0" .
    then have "\<forall>k\<in>{..<K}. (u k w - h k)\<^sup>2 = 0"
      by (subst (asm) sum_nonneg_eq_0_iff) auto
    then show ?thesis
      using k by (simp add: h_def)
  qed
  then show ?thesis
    using QQ by blast
qed

text \<open>Every representation of a block with a unique Gram matrix comes from a matrix with orthonormal columns.
  Reason: uniqueness gives equality of the Gram kernels, and the previous lemma applies.\<close>

lemma block_coefficients:
  fixes f u :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes gram: "unique_gram K s f"
    and u: "\<And>k. k < K \<Longrightarrow> bilinear (u k)"
    and sq: "\<And>x b. (\<Sum>k<K. (u k x b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2)"
  shows "\<exists>Q. (\<forall>k<K. \<forall>x b. u k x b = (\<Sum>i<s. Q k i * f i x b)) \<and>
      (\<forall>i<s. \<forall>j<s. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0))"
proof -
  have "\<exists>Q. (\<forall>k<K. \<forall>w. case_prod (u k) w = (\<Sum>i<s. Q k i * case_prod (f i) w)) \<and>
      (\<forall>i<s. \<forall>j<s. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0))"
  proof (rule orthonormal_coefficients)
    fix c assume c: "\<And>w. (\<Sum>i<s. c i * case_prod (f i) w) = 0"
    have "(\<Sum>i<s. c i * f i x b) = 0" for x b
      using c[of "(x, b)"] by simp
    then show "\<forall>i<s. c i = 0"
      using gram unfolding unique_gram_def independent_forms_def by blast
  next
    fix v w :: "'a \<times> 'b"
    have "\<forall>x b y c. (\<Sum>k<K. u k x b * u k y c) = (\<Sum>i<s. f i x b * f i y c)"
      using gram u sq unfolding unique_gram_def by blast
    then show "(\<Sum>k<K. case_prod (u k) v * case_prod (u k) w)
        = (\<Sum>i<s. case_prod (f i) v * case_prod (f i) w)"
      by (simp add: case_prod_unfold)
  qed
  then show ?thesis
    by simp
qed

text \<open>If the mixed part of two blocks vanishes, the columns of their coefficient matrices are orthogonal.
  Reason: the mixed part is a combination of the products \<open>f i x b * g j z b\<close> whose coefficients are the inner products of the columns, and the products are independent. This is the only place where independence of the products is used.\<close>

lemma cross_coefficients_zero:
  assumes cross: "cross_independent s f t g"
    and u: "\<And>k x b. k < K \<Longrightarrow> u k x b = (\<Sum>i<s. Q k i * f i x b)"
    and v: "\<And>k z b. k < K \<Longrightarrow> v k z b = (\<Sum>j<t. R k j * g j z b)"
    and orth: "\<And>x z b. (\<Sum>k<K. u k x b * v k z b) = (0::real)"
    and ij: "i < s" "j < t"
  shows "(\<Sum>k<K. Q k i * R k j) = 0"
proof -
  have "(\<Sum>i<s. \<Sum>j<t. (\<Sum>k<K. Q k i * R k j) * (f i x b * g j z b)) = 0" for x z b
  proof -
    have "(\<Sum>k<K. u k x b * v k z b)
        = (\<Sum>k<K. \<Sum>i<s. \<Sum>j<t. Q k i * R k j * (f i x b * g j z b))"
      by (intro sum.cong) (auto simp: u v sum_product mult_ac)
    also have "\<dots> = (\<Sum>i<s. \<Sum>k<K. \<Sum>j<t. Q k i * R k j * (f i x b * g j z b))"
      by (rule sum.swap)
    also have "\<dots> = (\<Sum>i<s. \<Sum>j<t. (\<Sum>k<K. Q k i * R k j) * (f i x b * g j z b))"
      unfolding sum_distrib_right by (intro sum.cong refl sum.swap)
    finally show ?thesis
      by (simp add: orth)
  qed
  then show ?thesis
    using cross ij unfolding cross_independent_def
    by (elim allE[of _ "\<lambda>i j. \<Sum>k<K. Q k i * R k j"]) blast
qed

text \<open>Blocks of orthonormal columns that are mutually orthogonal fit into \<open>real^K\<close>.
  Reason: all the columns together are orthonormal, hence independent, and there are \<open>\<Sum>p<m. s p\<close> of them with \<open>K\<close> coordinates each.\<close>

lemma orthonormal_blocks_length:
  fixes Q :: "nat \<Rightarrow> nat \<Rightarrow> nat \<Rightarrow> real"
  assumes orth: "\<And>p q i j. p < m \<Longrightarrow> q < m \<Longrightarrow> i < s p \<Longrightarrow> j < s q \<Longrightarrow>
      (\<Sum>k<K. Q p k i * Q q k j) = (if p = q \<and> i = j then 1 else 0)"
  shows "(\<Sum>p<m. s p) \<le> K"
proof -
  define I where "I = (SIGMA p:{..<m}. {..<s p})"
  define e where "e z k = Q (fst z) k (snd z)" for z k
  have I: "finite I"
    by (simp add: I_def)
  have "card I \<le> card {..<K}"
  proof (rule card_independent_functions[OF finite_lessThan I])
    fix d assume d: "\<And>k. k \<in> {..<K} \<Longrightarrow> (\<Sum>z\<in>I. d z * e z k) = 0"
    show "\<forall>z\<in>I. d z = 0"
    proof
      fix y assume y: "y \<in> I"
      have "0 = (\<Sum>k<K. (\<Sum>z\<in>I. d z * e z k) * e y k)"
        using d by simp
      also have "\<dots> = (\<Sum>k<K. \<Sum>z\<in>I. d z * (e z k * e y k))"
        unfolding sum_distrib_right by (simp add: mult_ac)
      also have "\<dots> = (\<Sum>z\<in>I. d z * (\<Sum>k<K. e z k * e y k))"
        unfolding sum_distrib_left by (rule sum.swap)
      also have "\<dots> = (\<Sum>z\<in>I. if z = y then d z else 0)"
      proof (rule sum.cong[OF refl])
        fix z assume "z \<in> I"
        then have "(\<Sum>k<K. e z k * e y k) = (if fst z = fst y \<and> snd z = snd y then 1 else 0)"
          unfolding e_def using y by (intro orth) (auto simp: I_def)
        then show "d z * (\<Sum>k<K. e z k * e y k) = (if z = y then d z else 0)"
          by (simp add: prod_eq_iff)
      qed
      also have "\<dots> = d y"
        using y I by simp
      finally show "d y = 0"
        by simp
    qed
  qed
  then show ?thesis
    by (simp add: I_def)
qed

subsection \<open>Restrictions of a bilinear form\<close>

text \<open>A linear map in the first argument keeps a form bilinear.
  Reason: a composition of linear maps is linear.\<close>

lemma bilinear_compose_first:
  assumes w: "bilinear w" and e: "linear e"
  shows "bilinear (\<lambda>x. w (e x))"
proof -
  have "linear (\<lambda>x. w (e x) b)" for b
    using linear_compose[OF e, of "\<lambda>z. w z b"] w by (simp add: bilinear_def o_def)
  then show ?thesis
    using w by (simp add: bilinear_def)
qed

subsection \<open>The gluing theorems\<close>

text \<open>Any number of blocks. The blocks live on the space \<open>'a\<close> and are placed into the space
  \<open>'z\<close> of the glued forms by the linear maps \<open>e p\<close>.
  Reason: hypothesis \<open>one\<close> gives orthonormal columns for each block. Hypotheses \<open>one\<close> and \<open>two\<close> together say that the mixed part of two blocks vanishes, so the columns of different blocks are orthogonal. All of them fit into \<open>K\<close> coordinates.\<close>

theorem bilinear_squares_glue_blocks:
  fixes f :: "nat \<Rightarrow> nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
    and w :: "nat \<Rightarrow> 'z::real_vector \<Rightarrow> 'b \<Rightarrow> real"
    and e :: "nat \<Rightarrow> 'a \<Rightarrow> 'z"
  assumes w: "\<And>k. k < K \<Longrightarrow> bilinear (w k)"
    and e: "\<And>p. p < m \<Longrightarrow> linear (e p)"
    and one: "\<And>p x b. p < m \<Longrightarrow> (\<Sum>k<K. (w k (e p x) b)\<^sup>2) = (\<Sum>i<s p. (f p i x b)\<^sup>2)"
    and two: "\<And>p q x z b. p < m \<Longrightarrow> q < m \<Longrightarrow> p \<noteq> q \<Longrightarrow>
      (\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2) = (\<Sum>i<s p. (f p i x b)\<^sup>2) + (\<Sum>i<s q. (f q i z b)\<^sup>2)"
    and gram: "\<And>p. p < m \<Longrightarrow> unique_gram K (s p) (f p)"
    and cross: "\<And>p q. p < m \<Longrightarrow> q < m \<Longrightarrow> p \<noteq> q \<Longrightarrow> cross_independent (s p) (f p) (s q) (f q)"
  shows "(\<Sum>p<m. s p) \<le> K"
proof -
  define u where "u p k x b = w k (e p x) b" for p k x b
  have "\<forall>p\<in>{..<m}. \<exists>Q. (\<forall>k<K. \<forall>x b. u p k x b = (\<Sum>i<s p. Q k i * f p i x b)) \<and>
      (\<forall>i<s p. \<forall>j<s p. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0))"
  proof
    fix p assume "p \<in> {..<m}"
    then have p: "p < m"
      by simp
    show "\<exists>Q. (\<forall>k<K. \<forall>x b. u p k x b = (\<Sum>i<s p. Q k i * f p i x b)) \<and>
        (\<forall>i<s p. \<forall>j<s p. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0))"
    proof (rule block_coefficients[OF gram[OF p]])
      show "bilinear (u p k)" if "k < K" for k
        unfolding u_def[abs_def] by (rule bilinear_compose_first[OF w[OF that] e[OF p]])
      show "(\<Sum>k<K. (u p k x b)\<^sup>2) = (\<Sum>i<s p. (f p i x b)\<^sup>2)" for x b
        unfolding u_def by (rule one[OF p])
    qed
  qed
  then obtain Q where Q: "\<forall>p\<in>{..<m}.
      (\<forall>k<K. \<forall>x b. u p k x b = (\<Sum>i<s p. Q p k i * f p i x b)) \<and>
      (\<forall>i<s p. \<forall>j<s p. (\<Sum>k<K. Q p k i * Q p k j) = (if i = j then 1 else 0))"
    by (rule bchoice[THEN exE])
  have orth: "(\<Sum>k<K. u p k x b * u q k z b) = 0"
    if p: "p < m" and q: "q < m" and pq: "p \<noteq> q" for p q x z b
  proof -
    have add: "w k (e p x + e q z) b = u p k x b + u q k z b" if "k < K" for k
      using w[OF that] by (simp add: u_def bilinear_ladd)
    have "(\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2)
        = (\<Sum>k<K. (u p k x b)\<^sup>2) + (\<Sum>k<K. (u q k z b)\<^sup>2) + 2 * (\<Sum>k<K. u p k x b * u q k z b)"
      by (simp add: add power2_sum sum.distrib sum_distrib_left mult_ac)
    then show ?thesis
      using two[OF p q pq] one[OF p] one[OF q] by (simp add: u_def)
  qed
  show ?thesis
  proof (rule orthonormal_blocks_length)
    fix p q i j assume p: "p < m" and q: "q < m" and i: "i < s p" and j: "j < s q"
    show "(\<Sum>k<K. Q p k i * Q q k j) = (if p = q \<and> i = j then 1 else 0)"
    proof (cases "p = q")
      case True
      then show ?thesis
        using Q p i j by simp
    next
      case False
      have "(\<Sum>k<K. Q p k i * Q q k j) = 0"
      proof (rule cross_coefficients_zero[OF cross[OF p q False], where u = "u p" and v = "u q"])
        show "u p k x b = (\<Sum>i<s p. Q p k i * f p i x b)" if "k < K" for k x b
          using Q p that by simp
        show "u q k z b = (\<Sum>j<s q. Q q k j * f q j z b)" if "k < K" for k z b
          using Q q that by simp
        show "(\<Sum>k<K. u p k x b * u q k z b) = 0" for x z b
          by (rule orth[OF p q False])
      qed (use i j in auto)
      then show ?thesis
        using False by simp
    qed
  qed
qed

text \<open>Two blocks on two different spaces.
  Reason: the argument is that of the previous theorem, with \<open>x = 0\<close> or \<open>z = 0\<close> giving each block.\<close>

theorem bilinear_squares_glue_two:
  fixes f :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
    and g :: "nat \<Rightarrow> 'c::real_vector \<Rightarrow> 'b \<Rightarrow> real"
    and w :: "nat \<Rightarrow> 'a \<times> 'c \<Rightarrow> 'b \<Rightarrow> real"
  assumes w: "\<And>k. k < K \<Longrightarrow> bilinear (w k)"
    and sq: "\<And>x z b. (\<Sum>k<K. (w k (x, z) b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2) + (\<Sum>j<t. (g j z b)\<^sup>2)"
    and gf: "unique_gram K s f" and gg: "unique_gram K t g"
    and cross: "cross_independent s f t g"
  shows "s + t \<le> K"
proof -
  define u where "u k x b = w k (x, 0) b" for k x b
  define v where "v k z b = w k (0, z) b" for k z b
  have origin: "(\<Sum>i<s. (f i 0 b)\<^sup>2) + (\<Sum>j<t. (g j 0 b)\<^sup>2) = 0" for b
  proof -
    have "w k (0, 0) b = 0" if "k < K" for k
      using bilinear_lzero[OF w[OF that]] by (simp add: zero_prod_def)
    then have "(\<Sum>k<K. (w k (0, 0) b)\<^sup>2) = 0"
      by simp
    then show ?thesis
      by (simp add: sq)
  qed
  have zf: "f i 0 b = 0" if "i < s" for i b
  proof -
    have "(\<Sum>i<s. (f i 0 b)\<^sup>2) = 0"
      using origin[of b] by (simp add: add_nonneg_eq_0_iff sum_nonneg)
    then show ?thesis
      using that by (simp add: sum_nonneg_eq_0_iff)
  qed
  have zg: "g j 0 b = 0" if "j < t" for j b
  proof -
    have "(\<Sum>j<t. (g j 0 b)\<^sup>2) = 0"
      using origin[of b] by (simp add: add_nonneg_eq_0_iff sum_nonneg)
    then show ?thesis
      using that by (simp add: sum_nonneg_eq_0_iff)
  qed
  have squ: "(\<Sum>k<K. (u k x b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2)" for x b
    using sq[of x 0 b] zg by (simp add: u_def)
  have sqv: "(\<Sum>k<K. (v k z b)\<^sup>2) = (\<Sum>j<t. (g j z b)\<^sup>2)" for z b
    using sq[of 0 z b] zf by (simp add: v_def)
  have bu: "bilinear (u k)" if "k < K" for k
  proof -
    have "linear (\<lambda>x::'a. (x, 0::'c))"
      by (intro linearI) auto
    then show ?thesis
      unfolding u_def[abs_def] by (rule bilinear_compose_first[OF w[OF that]])
  qed
  have bv: "bilinear (v k)" if "k < K" for k
  proof -
    have "linear (\<lambda>z::'c. (0::'a, z))"
      by (intro linearI) auto
    then show ?thesis
      unfolding v_def[abs_def] by (rule bilinear_compose_first[OF w[OF that]])
  qed
  have orth: "(\<Sum>k<K. u k x b * v k z b) = 0" for x z b
  proof -
    have add: "w k (x, z) b = u k x b + v k z b" if "k < K" for k
      using bilinear_ladd[OF w[OF that], of "(x, 0)" "(0, z)" b] by (simp add: u_def v_def)
    have "(\<Sum>k<K. (w k (x, z) b)\<^sup>2)
        = (\<Sum>k<K. (u k x b)\<^sup>2) + (\<Sum>k<K. (v k z b)\<^sup>2) + 2 * (\<Sum>k<K. u k x b * v k z b)"
      by (simp add: add power2_sum sum.distrib sum_distrib_left mult_ac)
    then show ?thesis
      by (simp add: sq squ sqv)
  qed
  obtain Q where uQ: "\<forall>k<K. \<forall>x b. u k x b = (\<Sum>i<s. Q k i * f i x b)"
    and QQ: "\<forall>i<s. \<forall>j<s. (\<Sum>k<K. Q k i * Q k j) = (if i = j then 1 else 0)"
    using block_coefficients[OF gf bu squ] by blast
  obtain R where vR: "\<forall>k<K. \<forall>z b. v k z b = (\<Sum>j<t. R k j * g j z b)"
    and RR: "\<forall>i<t. \<forall>j<t. (\<Sum>k<K. R k i * R k j) = (if i = j then 1 else 0)"
    using block_coefficients[OF gg bv sqv] by blast
  have QR: "(\<Sum>k<K. Q k i * R k j) = 0" if "i < s" "j < t" for i j
    by (rule cross_coefficients_zero[OF cross, where u = u and v = v])
      (use uQ vR orth that in auto)
  have RQ: "(\<Sum>k<K. R k j * Q k i) = 0" if "i < s" "j < t" for i j
    using QR[OF that] by (simp add: mult.commute)
  have "(\<Sum>p<2::nat. if p = 0 then s else t) \<le> K"
    by (rule orthonormal_blocks_length[where Q = "\<lambda>p. if p = 0 then Q else R"])
      (auto simp: less_2_cases_iff QQ RR QR RQ)
  then show ?thesis
    by (simp add: numeral_2_eq_2)
qed

subsection \<open>One twist for any number of copies\<close>

definition twist :: "('b \<Rightarrow> 'b::real_vector) \<Rightarrow> real \<Rightarrow> 'b \<Rightarrow> 'b" where
  "twist A \<sigma> b = b + \<sigma> *\<^sub>R A b"

text \<open>A twist is linear.
  Reason: it is the identity plus a multiple of a linear map.\<close>

lemma linear_twist:
  assumes "linear A"
  shows "linear (twist A \<sigma>)"
  unfolding twist_def[abs_def]
  by (intro linear_compose_add linear_ident linear_compose_scale_right assms)

text \<open>Twists compose by adding their parameters.
  Reason: the only other term is a multiple of \<open>A (A b)\<close>, which is zero. In particular every twist is invertible.\<close>

lemma twist_twist:
  assumes A: "linear A" and AA: "\<And>b. A (A b) = 0"
  shows "twist A \<sigma> (twist A \<tau> b) = twist A (\<sigma> + \<tau>) b"
  by (simp add: twist_def linear_add[OF A] linear_scale[OF A] AA scaleR_add_left)

text \<open>Independence of the products is symmetric in the two blocks.
  Reason: transpose the coefficients.\<close>

lemma cross_independent_swap:
  assumes "cross_independent s f t g"
  shows "cross_independent t g s f"
  unfolding cross_independent_def
proof (intro allI impI)
  fix C j i
  assume C: "\<forall>z x b. (\<Sum>j<t. \<Sum>i<s. C j i * (g j z b * f i x b)) = 0" and j: "j < t" and i: "i < s"
  have "(\<Sum>i<s. \<Sum>j<t. C j i * (f i x b * g j z b)) = 0" for x z b
  proof -
    have "(\<Sum>i<s. \<Sum>j<t. C j i * (f i x b * g j z b))
        = (\<Sum>j<t. \<Sum>i<s. C j i * (g j z b * f i x b))"
      by (subst sum.swap) (simp add: mult_ac)
    then show ?thesis
      using C by simp
  qed
  then have "\<forall>i<s. \<forall>j<t. C j i = 0"
    using assms[unfolded cross_independent_def, rule_format, of "\<lambda>i j. C j i"] by blast
  then show "C j i = 0"
    using i j by blast
qed

text \<open>A square matrix has finitely many eigenvalues.
  Reason: eigenvectors for different eigenvalues are independent, and there are at most \<open>card P\<close> independent vectors.\<close>

lemma finite_eigenvalues_on:
  fixes M :: "'p \<Rightarrow> 'p \<Rightarrow> real"
  assumes P: "finite P"
  shows "finite {l. \<exists>c. (\<exists>p\<in>P. c p \<noteq> 0) \<and> (\<forall>p\<in>P. (\<Sum>q\<in>P. M p q * c q) = l * c p)}"
    (is "finite ?E")
proof (rule conjunct1[OF finite_if_finite_subsets_card_bdd[where C = "card P"]])
  fix F assume sub: "F \<subseteq> ?E" and F: "finite F"
  have "\<forall>l\<in>F. \<exists>c. (\<exists>p\<in>P. c p \<noteq> 0) \<and> (\<forall>p\<in>P. (\<Sum>q\<in>P. M p q * c q) = l * c p)"
    using sub by blast
  then obtain c where c: "\<forall>l\<in>F. (\<exists>p\<in>P. c l p \<noteq> 0) \<and> (\<forall>p\<in>P. (\<Sum>q\<in>P. M p q * c l q) = l * c l p)"
    by (rule bchoice[THEN exE])
  have indep: "\<forall>l\<in>G. d l = 0"
    if "finite G" "G \<subseteq> F" "\<And>p. p \<in> P \<Longrightarrow> (\<Sum>l\<in>G. d l * c l p) = 0" for G d
    using that
  proof (induction G arbitrary: d rule: finite_induct)
    case empty
    then show ?case
      by simp
  next
    case (insert \<mu> G)
    have GF: "G \<subseteq> F" and \<mu>: "\<mu> \<in> F"
      using insert.prems(1) by auto
    have split: "d \<mu> * c \<mu> p + (\<Sum>l\<in>G. d l * c l p) = 0" if "p \<in> P" for p
      using insert.prems(2)[OF that] insert.hyps by simp
    have image: "d \<mu> * (\<mu> * c \<mu> p) + (\<Sum>l\<in>G. d l * (l * c l p)) = 0" if p: "p \<in> P" for p
    proof -
      have "(\<Sum>l\<in>insert \<mu> G. d l * (l * c l p))
          = (\<Sum>l\<in>insert \<mu> G. \<Sum>q\<in>P. M p q * (d l * c l q))"
      proof (rule sum.cong[OF refl])
        fix l assume "l \<in> insert \<mu> G"
        then have "(\<Sum>q\<in>P. M p q * c l q) = l * c l p"
          using c p insert.prems(1) by blast
        then have "d l * (l * c l p) = d l * (\<Sum>q\<in>P. M p q * c l q)"
          by simp
        then show "d l * (l * c l p) = (\<Sum>q\<in>P. M p q * (d l * c l q))"
          by (simp add: sum_distrib_left mult_ac)
      qed
      also have "\<dots> = (\<Sum>q\<in>P. M p q * (\<Sum>l\<in>insert \<mu> G. d l * c l q))"
        unfolding sum_distrib_left by (rule sum.swap)
      also have "\<dots> = 0"
        using insert.prems(2) by simp
      finally show ?thesis
        using insert.hyps by simp
    qed
    have "\<forall>l\<in>G. d l * (l - \<mu>) = 0"
    proof (rule insert.IH[OF GF])
      fix p assume p: "p \<in> P"
      have "(\<Sum>l\<in>G. d l * (l - \<mu>) * c l p)
          = (\<Sum>l\<in>G. d l * (l * c l p)) - \<mu> * (\<Sum>l\<in>G. d l * c l p)"
        unfolding sum_distrib_left sum_subtractf[symmetric]
        by (intro sum.cong) (auto simp: algebra_simps)
      moreover have "(\<Sum>l\<in>G. d l * (l * c l p)) = - (d \<mu> * (\<mu> * c \<mu> p))"
        using image[OF p] by linarith
      moreover have "(\<Sum>l\<in>G. d l * c l p) = - (d \<mu> * c \<mu> p)"
        using split[OF p] by linarith
      ultimately show "(\<Sum>l\<in>G. d l * (l - \<mu>) * c l p) = 0"
        by (simp add: mult_ac)
    qed
    then have rest: "\<forall>l\<in>G. d l = 0"
      using insert.hyps by auto
    obtain p where p: "p \<in> P" "c \<mu> p \<noteq> 0"
      using c \<mu> by blast
    have "d \<mu> = 0"
      using split[OF p(1)] rest p(2) by simp
    then show ?case
      using rest by simp
  qed
  show "card F \<le> card P"
    by (rule card_independent_functions[OF P F, where e = c]) (rule indep[OF F subset_refl])
qed

text \<open>If the twist with parameter 1 makes the products independent, then all but finitely many parameters do.
  Reason: the products depend on the parameter \<open>\<sigma>\<close> as a polynomial of degree one. Dual functionals at \<open>\<sigma> = 1\<close> turn the products into a square matrix of the form identity plus \<open>\<sigma> - 1\<close> times a fixed matrix, which is singular only for finitely many \<open>\<sigma>\<close>.\<close>

lemma finite_dependent_twists:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes f: "\<And>i x. i < s \<Longrightarrow> linear (f i x)"
    and one: "cross_independent s f s (\<lambda>j x b. f j x (twist A 1 b))"
  shows "finite {\<sigma>. \<not> cross_independent s f s (\<lambda>j x b. f j x (twist A \<sigma> b))}"
    (is "finite ?S")
proof -
  define P where "P = {..<s} \<times> {..<s}"
  define G where
    "G \<sigma> q = (\<lambda>(x, z, b). f (fst q) x b * f (snd q) z (twist A \<sigma> b))" for \<sigma> q
  define H where "H q = (\<lambda>(x, z, b). f (fst q) x b * f (snd q) z (A b))" for q
  have P: "finite P"
    by (simp add: P_def)
  have G: "G \<sigma> q w = G 1 q w + (\<sigma> - 1) * H q w" if "q \<in> P" for \<sigma> q w
  proof -
    obtain x z b where w: "w = (x, z, b)"
      by (metis prod_cases3)
    have lin: "linear (f (snd q) z)"
      using f that by (auto simp: P_def)
    have "f (snd q) z (twist A \<tau> b) = f (snd q) z b + \<tau> * f (snd q) z (A b)" for \<tau>
      by (simp add: twist_def linear_add[OF lin] linear_scale[OF lin])
    then show ?thesis
      by (simp add: G_def H_def w algebra_simps)
  qed
  have sums: "(\<Sum>i<s. \<Sum>j<s. C i j * (f i x b * f j z (twist A \<sigma> b)))
      = (\<Sum>q\<in>P. C (fst q) (snd q) * G \<sigma> q (x, z, b))" for C x z b \<sigma>
    by (simp add: P_def G_def sum.cartesian_product case_prod_unfold)
  have "\<exists>T \<alpha>. finite T \<and>
      (\<forall>p\<in>P. \<forall>q\<in>P. (\<Sum>w\<in>T. \<alpha> p w * G 1 q w) = (if p = q then 1 else 0))"
  proof (rule dual_functionals[OF P])
    fix c assume c: "\<And>w. (\<Sum>q\<in>P. c q * G 1 q w) = 0"
    have "(\<Sum>i<s. \<Sum>j<s. c (i, j) * (f i x b * f j z (twist A 1 b))) = 0" for x z b
      using c[of "(x, z, b)"] sums[of "\<lambda>i j. c (i, j)" x b z 1] by simp
    then have "\<forall>i<s. \<forall>j<s. c (i, j) = 0"
      using one[unfolded cross_independent_def, rule_format, of "\<lambda>i j. c (i, j)"] by blast
    then show "\<forall>q\<in>P. c q = 0"
      by (auto simp: P_def)
  qed
  then obtain T \<alpha> where
    dual: "\<And>p q. p \<in> P \<Longrightarrow> q \<in> P \<Longrightarrow> (\<Sum>w\<in>T. \<alpha> p w * G 1 q w) = (if p = q then 1 else 0)"
    by blast
  define M where "M p q = (\<Sum>w\<in>T. \<alpha> p w * H q w)" for p q
  define E where
    "E = {l. \<exists>c. (\<exists>p\<in>P. c p \<noteq> 0) \<and> (\<forall>p\<in>P. (\<Sum>q\<in>P. M p q * c q) = l * c p)}"
  have "?S \<subseteq> (\<lambda>l. 1 - 1 / l) ` E"
  proof
    fix \<sigma> assume "\<sigma> \<in> ?S"
    then obtain C i j where
      C: "\<And>x z b. (\<Sum>i<s. \<Sum>j<s. C i j * (f i x b * f j z (twist A \<sigma> b))) = 0"
      and ij: "i < s" "j < s" "C i j \<noteq> 0"
      unfolding cross_independent_def by blast
    define c where "c q = C (fst q) (snd q)" for q
    have nz: "\<exists>p\<in>P. c p \<noteq> 0"
      using ij by (intro bexI[of _ "(i, j)"]) (auto simp: c_def P_def)
    have zero: "(\<Sum>q\<in>P. c q * G \<sigma> q w) = 0" for w
    proof -
      obtain x z b where w: "w = (x, z, b)"
        by (metis prod_cases3)
      show ?thesis
        using C[of x b z] sums[of C x b z \<sigma>] by (simp add: w c_def)
    qed
    have eq: "c p + (\<sigma> - 1) * (\<Sum>q\<in>P. M p q * c q) = 0" if p: "p \<in> P" for p
    proof -
      have "0 = (\<Sum>w\<in>T. \<alpha> p w * (\<Sum>q\<in>P. c q * G \<sigma> q w))"
        by (simp add: zero)
      also have "\<dots> = (\<Sum>w\<in>T. \<Sum>q\<in>P. c q * (\<alpha> p w * G \<sigma> q w))"
        by (simp add: sum_distrib_left mult_ac)
      also have "\<dots> = (\<Sum>q\<in>P. c q * (\<Sum>w\<in>T. \<alpha> p w * G \<sigma> q w))"
        unfolding sum_distrib_left by (rule sum.swap)
      also have "\<dots> = (\<Sum>q\<in>P. (if p = q then c q else 0) + (\<sigma> - 1) * (M p q * c q))"
      proof (rule sum.cong[OF refl])
        fix q assume q: "q \<in> P"
        have "(\<Sum>w\<in>T. \<alpha> p w * G \<sigma> q w)
            = (\<Sum>w\<in>T. \<alpha> p w * G 1 q w + (\<sigma> - 1) * (\<alpha> p w * H q w))"
          by (intro sum.cong refl) (simp add: G[OF q, of \<sigma>] algebra_simps)
        also have "\<dots> = (\<Sum>w\<in>T. \<alpha> p w * G 1 q w) + (\<sigma> - 1) * M p q"
          by (simp add: M_def sum.distrib sum_distrib_left)
        finally have inner: "(\<Sum>w\<in>T. \<alpha> p w * G \<sigma> q w)
            = (if p = q then 1 else 0) + (\<sigma> - 1) * M p q"
          unfolding dual[OF p q] .
        show "c q * (\<Sum>w\<in>T. \<alpha> p w * G \<sigma> q w)
            = (if p = q then c q else 0) + (\<sigma> - 1) * (M p q * c q)"
          unfolding inner by (cases "p = q") (simp_all add: distrib_left mult_ac)
      qed
      also have "\<dots> = c p + (\<sigma> - 1) * (\<Sum>q\<in>P. M p q * c q)"
        using p P by (simp add: sum.distrib sum_distrib_left)
      finally show ?thesis
        by simp
    qed
    have \<sigma>1: "\<sigma> \<noteq> 1"
      using eq nz by force
    have "(\<Sum>q\<in>P. M p q * c q) = 1 / (1 - \<sigma>) * c p" if "p \<in> P" for p
      using eq[OF that] \<sigma>1 by (simp add: field_simps)
    then have "1 / (1 - \<sigma>) \<in> E"
      using nz unfolding E_def by blast
    moreover have "\<sigma> = 1 - 1 / (1 / (1 - \<sigma>))"
      by simp
    ultimately show "\<sigma> \<in> (\<lambda>l. 1 - 1 / l) ` E"
      by (rule rev_image_eqI)
  qed
  moreover have "finite E"
    unfolding E_def by (rule finite_eigenvalues_on[OF P])
  ultimately show ?thesis
    by (meson finite_imageI finite_subset)
qed

text \<open>One twist that works gives pairwise independent products for any number of copies.
  Reason: twisting both copies by the inverse of the first leaves only the difference \<open>(j - i) * N\<close> of the parameters. By symmetry \<open>i < j\<close> can be assumed, and for \<open>N\<close> larger than the finitely many bad parameters no such difference is bad. The condition \<open>A (A b) = 0\<close> is used to reduce two twists to one.\<close>

theorem cross_independent_twisted_copies:
  fixes f :: "nat \<Rightarrow> 'a \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes f: "\<And>i x. i < s \<Longrightarrow> linear (f i x)"
    and A: "linear A" and AA: "\<And>b. A (A b) = 0"
    and one: "cross_independent s f s (\<lambda>j x b. f j x (twist A 1 b))"
  shows "\<exists>N>0. \<forall>i j :: nat. i \<noteq> j \<longrightarrow>
    cross_independent s (\<lambda>k x b. f k x (twist A (real (i * N)) b))
      s (\<lambda>k x b. f k x (twist A (real (j * N)) b))"
proof -
  define S where "S = {\<sigma>. \<not> cross_independent s f s (\<lambda>j x b. f j x (twist A \<sigma> b))}"
  have S: "finite S"
    unfolding S_def by (rule finite_dependent_twists[OF f one])
  obtain N :: nat where N: "Max (insert 0 S) < real N"
    using reals_Archimedean2 by blast
  have "0 \<le> Max (insert 0 S)"
    using S by simp
  then have N0: "0 < N"
    using N by linarith
  have good: "cross_independent s f s (\<lambda>j x b. f j x (twist A \<sigma> b))" if "real N \<le> \<sigma>" for \<sigma>
  proof -
    have "\<sigma> \<notin> S"
    proof
      assume "\<sigma> \<in> S"
      then have "\<sigma> \<le> Max (insert 0 S)"
        using S by simp
      then show False
        using N that by linarith
    qed
    then show ?thesis
      by (simp add: S_def)
  qed
  have less: "cross_independent s (\<lambda>k x b. f k x (twist A (real (i * N)) b))
      s (\<lambda>k x b. f k x (twist A (real (j * N)) b))" if ij: "i < j" for i j
    unfolding cross_independent_def
  proof (intro allI impI)
    fix C k l
    assume C: "\<forall>x z b. (\<Sum>k<s. \<Sum>l<s. C k l * (f k x (twist A (real (i * N)) b)
        * f l z (twist A (real (j * N)) b))) = 0" and k: "k < s" and l: "l < s"
    define \<sigma> where "\<sigma> = real (j * N) - real (i * N)"
    have "1 * N \<le> (j - i) * N"
      using ij by (intro mult_le_mono1) simp
    moreover have "i * N \<le> j * N"
      using ij by simp
    ultimately have "N + i * N \<le> j * N"
      unfolding diff_mult_distrib by linarith
    then have "real (N + i * N) \<le> real (j * N)"
      by (simp only: of_nat_le_iff)
    then have "real N \<le> \<sigma>"
      by (simp add: \<sigma>_def)
    then have ind: "cross_independent s f s (\<lambda>j x b. f j x (twist A \<sigma> b))"
      by (rule good)
    have "(\<Sum>k<s. \<Sum>l<s. C k l * (f k x b * f l z (twist A \<sigma> b))) = 0" for x z b
    proof -
      have "twist A (real (i * N)) (twist A (- real (i * N)) b) = b"
        unfolding twist_twist[OF A AA] by (simp add: twist_def)
      moreover have "twist A (real (j * N)) (twist A (- real (i * N)) b) = twist A \<sigma> b"
        unfolding twist_twist[OF A AA] by (simp add: \<sigma>_def)
      ultimately show ?thesis
        using C[rule_format, of x "twist A (- real (i * N)) b" z] by simp
    qed
    then have "\<forall>k<s. \<forall>l<s. C k l = 0"
      using ind[unfolded cross_independent_def, rule_format, of C] by blast
    then show "C k l = 0"
      using k l by blast
  qed
  show ?thesis
  proof (intro exI[of _ N] conjI allI impI N0)
    fix i j :: nat assume "i \<noteq> j"
    then consider "i < j" | "j < i"
      by linarith
    then show "cross_independent s (\<lambda>k x b. f k x (twist A (real (i * N)) b))
        s (\<lambda>k x b. f k x (twist A (real (j * N)) b))"
    proof cases
      case 1
      then show ?thesis
        by (rule less)
    next
      case 2
      show ?thesis
        by (rule cross_independent_swap[OF less[OF 2]])
    qed
  qed
qed

text \<open>A twist keeps the Gram matrix unique.
  Reason: a twist is invertible, so a representation of the twisted block is twisted back into a representation of the block.\<close>

lemma unique_gram_twist:
  fixes f :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
  assumes gram: "unique_gram K s f" and A: "linear A" and AA: "\<And>b. A (A b) = 0"
  shows "unique_gram K s (\<lambda>i x b. f i x (twist A \<sigma> b))"
  unfolding unique_gram_def
proof (intro conjI allI impI)
  have inv: "twist A \<sigma> (twist A (- \<sigma>) b) = b" "twist A (- \<sigma>) (twist A \<sigma> b) = b" for b
    unfolding twist_twist[OF A AA] by (simp_all add: twist_def)
  show "independent_forms s (\<lambda>i x b. f i x (twist A \<sigma> b))"
    unfolding independent_forms_def
  proof (intro allI impI)
    fix c i
    assume c: "\<forall>x b. (\<Sum>i<s. c i * f i x (twist A \<sigma> b)) = 0" and i: "i < s"
    have "(\<Sum>i<s. c i * f i x b) = 0" for x b
      using c[rule_format, of x "twist A (- \<sigma>) b"] by (simp add: inv)
    then show "c i = 0"
      using gram i unfolding unique_gram_def independent_forms_def by blast
  qed
  fix u x b y c
  assume u: "(\<forall>k<K. bilinear (u k)) \<and>
      (\<forall>x b. (\<Sum>k<K. (u k x b)\<^sup>2) = (\<Sum>i<s. (f i x (twist A \<sigma> b))\<^sup>2))"
  define v where "v k x b = u k x (twist A (- \<sigma>) b)" for k x b
  have "bilinear (v k)" if "k < K" for k
  proof -
    have "linear (\<lambda>b. u k x (twist A (- \<sigma>) b))" for x
      using linear_compose[OF linear_twist[OF A, of "- \<sigma>"], of "u k x"] u that
      by (simp add: bilinear_def o_def)
    then show ?thesis
      using u that by (simp add: bilinear_def v_def)
  qed
  moreover have "(\<Sum>k<K. (v k x b)\<^sup>2) = (\<Sum>i<s. (f i x b)\<^sup>2)" for x b
    using u by (simp add: v_def inv)
  ultimately have "\<forall>x b y c. (\<Sum>k<K. v k x b * v k y c) = (\<Sum>i<s. f i x b * f i y c)"
    using gram unfolding unique_gram_def by blast
  from this[rule_format, of x "twist A \<sigma> b" y "twist A \<sigma> c"]
  show "(\<Sum>k<K. u k x b * u k y c)
      = (\<Sum>i<s. f i x (twist A \<sigma> b) * f i y (twist A \<sigma> c))"
    by (simp add: v_def inv)
qed

text \<open>A single block with a unique Gram matrix and a single twist \<open>id + A\<close> with \<open>A \<circ> A = 0\<close>
  whose products with the block are independent give, for every \<open>m\<close>, a family of \<open>m\<close> twisted
  copies whose glued form needs at least \<open>m * s\<close> squares.
  Reason: twisted copies keep their unique Gram matrix, their products are pairwise independent by the choice of \<open>N\<close>, and the gluing theorem adds the \<open>m\<close> lengths. The number \<open>N\<close> does not depend on \<open>m\<close>.\<close>

theorem bilinear_squares_twisted_copies:
  fixes f :: "nat \<Rightarrow> 'a::real_vector \<Rightarrow> 'b::real_vector \<Rightarrow> real"
    and A :: "'b \<Rightarrow> 'b"
  assumes f: "\<And>i. i < s \<Longrightarrow> bilinear (f i)"
    and A: "linear A" and AA: "\<And>b. A (A b) = 0"
    and one: "cross_independent s f s (\<lambda>j x b. f j x (twist A 1 b))"
  shows "\<exists>N>0. \<forall>m K (w :: nat \<Rightarrow> 'z::real_vector \<Rightarrow> 'b \<Rightarrow> real) (e :: nat \<Rightarrow> 'a \<Rightarrow> 'z).
     unique_gram K s f \<longrightarrow>
     (\<forall>k<K. bilinear (w k)) \<longrightarrow>
     (\<forall>p<m. linear (e p)) \<longrightarrow>
     (\<forall>p<m. \<forall>x b. (\<Sum>k<K. (w k (e p x) b)\<^sup>2) = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)) \<longrightarrow>
     (\<forall>p<m. \<forall>q<m. p \<noteq> q \<longrightarrow> (\<forall>x z b. (\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2)
         = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)
           + (\<Sum>i<s. (f i z (twist A (real (q * N)) b))\<^sup>2))) \<longrightarrow>
     m * s \<le> K"
proof -
  have lin: "linear (f i x)" if "i < s" for i x
    using f[OF that] by (simp add: bilinear_def)
  obtain N where N: "0 < N" and cross: "\<forall>i j :: nat. i \<noteq> j \<longrightarrow>
      cross_independent s (\<lambda>k x b. f k x (twist A (real (i * N)) b))
        s (\<lambda>k x b. f k x (twist A (real (j * N)) b))"
    using cross_independent_twisted_copies[where f = f and s = s, OF lin A AA one] by blast
  show ?thesis
  proof (intro exI[of _ N] conjI allI impI N)
    fix m K and w :: "nat \<Rightarrow> 'z \<Rightarrow> 'b \<Rightarrow> real" and e :: "nat \<Rightarrow> 'a \<Rightarrow> 'z"
    assume gram: "unique_gram K s f"
      and w: "\<forall>k<K. bilinear (w k)"
      and e: "\<forall>p<m. linear (e p)"
      and single: "\<forall>p<m. \<forall>x b. (\<Sum>k<K. (w k (e p x) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)"
      and pair: "\<forall>p<m. \<forall>q<m. p \<noteq> q \<longrightarrow> (\<forall>x z b. (\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)
            + (\<Sum>i<s. (f i z (twist A (real (q * N)) b))\<^sup>2))"
    have "(\<Sum>p<m. s) \<le> K"
    proof (rule bilinear_squares_glue_blocks[where w = w and e = e
          and f = "\<lambda>p i x b. f i x (twist A (real (p * N)) b)"])
      show "bilinear (w k)" if "k < K" for k
        using w that by blast
      show "linear (e p)" if "p < m" for p
        using e that by blast
      show "(\<Sum>k<K. (w k (e p x) b)\<^sup>2) = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)"
        if "p < m" for p x b
        using single that by blast
      show "(\<Sum>k<K. (w k (e p x + e q z) b)\<^sup>2)
          = (\<Sum>i<s. (f i x (twist A (real (p * N)) b))\<^sup>2)
            + (\<Sum>i<s. (f i z (twist A (real (q * N)) b))\<^sup>2)"
        if "p < m" "q < m" "p \<noteq> q" for p q x z b
        using pair that by blast
      show "unique_gram K s (\<lambda>i x b. f i x (twist A (real (p * N)) b))" if "p < m" for p
        by (rule unique_gram_twist[OF gram A AA])
      show "cross_independent s (\<lambda>i x b. f i x (twist A (real (p * N)) b))
          s (\<lambda>i x b. f i x (twist A (real (q * N)) b))" if "p < m" "q < m" "p \<noteq> q" for p q
        using cross that by blast
    qed
    then show "m * s \<le> K"
      by simp
  qed
qed

end
