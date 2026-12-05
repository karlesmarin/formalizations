(*  Title:      No_Extremal_11.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Note: C. Marín, Exact values of the extended second-order Zarankiewicz number z_2M(m,4) for m = 5, 6, 7, Zenodo, doi:10.5281/zenodo.24853141.
*)

theory No_Extremal_11
  imports Pencil_Square_Rat
begin

typedef T11n = "{..<15::nat}" by (rule exI[of _ 0]) simp

instance T11n :: finite
proof
  have "finite (Abs_T11n ` {..<15::nat})" by simp
  moreover have "Abs_T11n ` {..<15::nat} = (UNIV :: T11n set)"
    using type_definition_T11n by (rule type_definition.Abs_image)
  ultimately show "finite (UNIV :: T11n set)" by simp
qed

lemma idx_T11n: "idx Rep_T11n 15"
proof (rule idx.intro)
  have "inj Rep_T11n" by (rule injI) (simp add: Rep_T11n_inject)
  moreover have "range Rep_T11n = {..<15::nat}"
    using type_definition_T11n by (rule type_definition.Rep_range)
  ultimately show "bij_betw Rep_T11n UNIV {..<15::nat}" by (simp add: bij_betw_def)
qed

typedef T11m = "{..<13::nat}" by (rule exI[of _ 0]) simp

instance T11m :: finite
proof
  have "finite (Abs_T11m ` {..<13::nat})" by simp
  moreover have "Abs_T11m ` {..<13::nat} = (UNIV :: T11m set)"
    using type_definition_T11m by (rule type_definition.Abs_image)
  ultimately show "finite (UNIV :: T11m set)" by simp
qed

lemma idx_T11m: "idx Rep_T11m 13"
proof (rule idx.intro)
  have "inj Rep_T11m" by (rule injI) (simp add: Rep_T11m_inject)
  moreover have "range Rep_T11m = {..<13::nat}"
    using type_definition_T11m by (rule type_definition.Rep_range)
  ultimately show "bij_betw Rep_T11m UNIV {..<13::nat}" by (simp add: bij_betw_def)
qed

section \<open>The data\<close>

definition cl :: "nat list" where "cl = [0, 1, 2, 4, 5, 7, 8, 9, 11, 14, 15, 16, 17, 18, 19]"

text \<open>Cell c is the product x_(c div 4) * y_(c mod 4); the row and column indices are tabulated.\<close>

definition xl :: "nat list" where "xl = [0, 0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 4, 4, 4, 4]"

definition yl :: "nat list" where "yl = [0, 1, 2, 0, 1, 3, 0, 1, 3, 2, 3, 0, 1, 2, 3]"

definition gl :: "rat list list" where "gl =
   [[(1), (0), (0), (0), (1/2), (0), (0), (-1/2), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (1), (0), (-1/2), (0), (0), (1/2), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (-1/2), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (1/2), (0), (0)],
    [(1/2), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (1/2), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (1/2), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (1/2), (1), (0)],
    [(-1/2), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (-1/2), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (1/2), (0), (0), (-1/2), (0), (0), (0), (1), (0), (0), (0)],
    [(0), (0), (0), (1/2), (0), (0), (1/2), (0), (0), (0), (0), (0), (1), (1), (0)],
    [(0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (1), (2), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)]]"

definition dl :: "rat list list" where "dl =
   [[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (-1), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (-1), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)],
    [(0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (-1), (0), (0), (0), (0), (0), (0), (-1), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (-1), (0), (0), (-1), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (1), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0)]]"

definition Ll :: "rat list list" where "Ll =
   [[(1), (0), (0), (0), (1/2), (0), (0), (-1/2), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (1), (0), (-1/2), (0), (0), (1/2), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (1), (0), (0), (1/3), (0), (0), (0), (0), (0), (2/3), (0), (0)],
    [(0), (0), (0), (0), (1), (0), (0), (1/3), (0), (0), (0), (2/3), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (1/2), (3/2), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (-1), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (1), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)]]"

definition Rl :: "rat list list" where "Rl =
   [[(1), (0), (0), (0), (-1/2), (0), (0), (2/3), (0), (0), (0), (0), (0)],
    [(0), (1), (0), (1/2), (0), (0), (-2/3), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (1), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (1), (0), (0), (-1/3), (0), (0), (0), (0), (-1/2), (0)],
    [(0), (0), (0), (0), (1), (0), (0), (-1/3), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (-1/2), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)]]"

definition Ql :: "rat list list" where "Ql =
   [[(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (-1), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (1)],
    [(0), (0), (0), (0), (0), (1), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (-1), (0), (0), (1/3), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (-1), (0), (0), (-1), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0), (0)],
    [(0), (0), (0), (1), (0), (0), (2/3), (0), (0), (0), (0), (-1), (0)]]"

definition ddl :: "rat list" where "ddl = [(1), (1), (1), (3/4), (3/4), (1), (2/3), (2/3), (1), (1), (1), (1/2), (1)]"

definition gq :: "nat \<Rightarrow> nat \<Rightarrow> rat" where "gq a b = gl ! a ! b"

definition dq :: "nat \<Rightarrow> nat \<Rightarrow> rat" where "dq a b = dl ! a ! b"

definition Lq :: "nat \<Rightarrow> nat \<Rightarrow> rat" where "Lq a b = Ll ! a ! b"

definition Rq :: "nat \<Rightarrow> nat \<Rightarrow> rat" where "Rq a b = Rl ! a ! b"

definition Qq :: "nat \<Rightarrow> nat \<Rightarrow> rat" where "Qq a b = Ql ! a ! b"

definition ddq :: "nat \<Rightarrow> rat" where "ddq k = ddl ! k"

definition uu :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> nat \<Rightarrow> real" where
  "uu x y a = x (xl ! a) * y (yl ! a)"

lemma cells_ok: "\<forall>a\<in>{..<15}. cl ! a = 4 * xl ! a + yl ! a" unfolding cl_def xl_def yl_def by eval

definition disp :: "(nat \<Rightarrow> real) \<Rightarrow> (nat \<Rightarrow> real) \<Rightarrow> real" where
  "disp x y =
    (x 0 * y 0)^2 +
    (x 0 * y 1)^2 +
    (x 0 * y 2)^2 +
    (x 1 * y 0)^2 +
    (x 1 * y 3)^2 +
    (x 2 * y 1)^2 +
    (x 2 * y 3)^2 +
    (x 3 * y 2)^2 +
    (x 3 * y 3)^2 +
    (x 4 * y 3)^2 +
    (x 1 * y 1 + x 4 * y 0)^2 +
    (x 2 * y 0 + x 4 * y 2)^2 +
    (x 4 * y 1 + x 4 * y 2)^2"

section \<open>Numerical checks on rationals (evaluation)\<close>

lemma chk_G: "\<forall>a\<in>{..<15}. \<forall>b\<in>{..<15}. gq a b = (\<Sum>k\<in>{..<13}. ddq k * Lq k a * Lq k b)"
  unfolding gq_def Lq_def ddq_def gl_def Ll_def ddl_def by eval

lemma chk_pos: "\<forall>k\<in>{..<13}. 0 < ddq k" unfolding ddq_def ddl_def by eval

lemma chk_R: "\<forall>k\<in>{..<13}. \<forall>l\<in>{..<13}. (\<Sum>i\<in>{..<15}. Lq k i * Rq i l) = (if k = l then 1 else 0)"
  unfolding Lq_def Rq_def Ll_def Rl_def by eval

lemma chk_D: "\<forall>a\<in>{..<15}. \<forall>b\<in>{..<15}. dq a b = (\<Sum>k\<in>{..<13}. Qq a k * Lq k b)"
  unfolding dq_def Qq_def Lq_def dl_def Ql_def Ll_def by eval

lemma chk_S: "\<forall>a\<in>{..<15}. \<forall>b\<in>{..<15}. dq a b = dq b a" unfolding dq_def dl_def by eval

lemma chk_NZ: "\<exists>a\<in>{..<15}. \<exists>b\<in>{..<15}. dq a b \<noteq> 0" unfolding dq_def dl_def by eval

section \<open>Polynomial identities in x0..x4, y0..y3\<close>

text \<open>u_a = x_(c_a div 4) * y_(c_a mod 4); the Gram form of G1 equals the display (sum of the squares of the forms).\<close>

text \<open>Only the non-zero entries are expanded: the list of their positions is checked (by evaluation) to be
  distinct, in range, and to contain every non-zero entry.\<close>

definition nzg :: "(nat \<times> nat) list" where "nzg = [(0, 0), (0, 4), (0, 7), (1, 1), (1, 3), (1, 6), (2, 2), (3, 1), (3, 3), (3, 12), (4, 0), (4, 4), (4, 11), (5, 5), (6, 1), (6, 6), (6, 12), (6, 13), (7, 0), (7, 7), (7, 11), (8, 8), (9, 9), (10, 10), (11, 4), (11, 7), (11, 11), (12, 3), (12, 6), (12, 12), (12, 13), (13, 6), (13, 12), (13, 13), (14, 14)]"

lemma nzg_dist: "distinct nzg" unfolding nzg_def by eval

lemma nzg_bnd: "\<forall>p\<in>set nzg. fst p < 15 \<and> snd p < 15" unfolding nzg_def by eval

lemma nzg_zero: "\<forall>a\<in>{..<15}. \<forall>c\<in>{..<15}. (a, c) \<notin> set nzg \<longrightarrow> gq a c = 0"
  unfolding nzg_def gq_def gl_def by eval

lemma sparse_g: "(\<Sum>a<15. \<Sum>c<15. real_of_rat (gq a c) * uu x y a * uu x y c)
    = sum_list (map (\<lambda>p. real_of_rat (gq (fst p) (snd p)) * uu x y (fst p) * uu x y (snd p)) nzg)"
proof (rule sum_sparse[where h = "\<lambda>a c. real_of_rat (gq a c) * uu x y a * uu x y c"])
  show "distinct nzg" by (rule nzg_dist)
  show "\<forall>p\<in>set nzg. fst p < 15 \<and> snd p < 15" by (rule nzg_bnd)
  show "\<forall>a\<in>{..<15}. \<forall>c\<in>{..<15}. (a, c) \<notin> set nzg \<longrightarrow> real_of_rat (gq a c) * uu x y a * uu x y c = 0"
    using nzg_zero by auto
qed

definition nzd :: "(nat \<times> nat) list" where "nzd = [(3, 14), (4, 8), (5, 7), (5, 11), (6, 14), (7, 5), (8, 4), (8, 11), (11, 5), (11, 8), (14, 3), (14, 6)]"

lemma nzd_dist: "distinct nzd" unfolding nzd_def by eval

lemma nzd_bnd: "\<forall>p\<in>set nzd. fst p < 15 \<and> snd p < 15" unfolding nzd_def by eval

lemma nzd_zero: "\<forall>a\<in>{..<15}. \<forall>c\<in>{..<15}. (a, c) \<notin> set nzd \<longrightarrow> dq a c = 0"
  unfolding nzd_def dq_def dl_def by eval

lemma sparse_d: "(\<Sum>a<15. \<Sum>c<15. real_of_rat (dq a c) * uu x y a * uu x y c)
    = sum_list (map (\<lambda>p. real_of_rat (dq (fst p) (snd p)) * uu x y (fst p) * uu x y (snd p)) nzd)"
proof (rule sum_sparse[where h = "\<lambda>a c. real_of_rat (dq a c) * uu x y a * uu x y c"])
  show "distinct nzd" by (rule nzd_dist)
  show "\<forall>p\<in>set nzd. fst p < 15 \<and> snd p < 15" by (rule nzd_bnd)
  show "\<forall>a\<in>{..<15}. \<forall>c\<in>{..<15}. (a, c) \<notin> set nzd \<longrightarrow> real_of_rat (dq a c) * uu x y a * uu x y c = 0"
    using nzd_zero by auto
qed

lemma form_G: "(\<Sum>a<15. \<Sum>c<15. real_of_rat (gq a c) * uu x y a * uu x y c) = disp x y"
  by (subst sparse_g) (simp add: nzg_def gq_def gl_def disp_def uu_def xl_def yl_def of_rat_divide of_rat_minus power2_eq_square algebra_simps)

lemma form_D: "(\<Sum>a<15. \<Sum>c<15. real_of_rat (dq a c) * uu x y a * uu x y c) = 0"
  by (subst sparse_d) (simp add: nzd_def dq_def dl_def uu_def xl_def yl_def of_rat_divide of_rat_minus power2_eq_square algebra_simps)

section \<open>The conclusion\<close>

text \<open>The display of 13 forms is a sum of 12 squares of bilinear forms (real combinations of the u_c).\<close>

theorem display_11_reducible:
  "\<exists>b::nat \<Rightarrow> nat \<Rightarrow> real. \<forall>x y. disp x y = (\<Sum>k<12. (\<Sum>i<15. b k i * uu x y i)^2)"
proof -
  obtain s b where H: "\<And>w. (\<Sum>a<15. \<Sum>c<15. (real_of_rat (gq a c) + s * real_of_rat (dq a c)) * w a * w c)
      = (\<Sum>k<(13::nat) - 1. (\<Sum>i<15. b k i * w i)^2)"
    using pencil_square_rat[OF idx_T11n idx_T11m chk_G chk_pos chk_R chk_D chk_S chk_NZ] by blast
  show ?thesis
  proof (rule exI[of _ b], rule allI, rule allI)
    fix x y :: "nat \<Rightarrow> real"
    have "(\<Sum>a<15. \<Sum>c<15. (real_of_rat (gq a c) + s * real_of_rat (dq a c)) * uu x y a * uu x y c)
        = (\<Sum>a<15. \<Sum>c<15. real_of_rat (gq a c) * uu x y a * uu x y c)
          + s * (\<Sum>a<15. \<Sum>c<15. real_of_rat (dq a c) * uu x y a * uu x y c)"
      by (simp add: algebra_simps sum.distrib sum_distrib_left)
    also have "\<dots> = disp x y" by (simp add: form_G form_D)
    finally show "disp x y = (\<Sum>k<12. (\<Sum>i<15. b k i * uu x y i)^2)" using H[of "uu x y"] by simp
  qed
qed

lemma pivots_at_most_forms: "13 \<le> (13::nat)" by simp

end
