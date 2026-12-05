(*  Title:      Pencil_Square_Reduction.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    From a rank drop to one square fewer.  Let G = L^T E L be a Gram matrix factored through an m-dimensional
    space (L is m x n, E positive semidefinite, L has a right inverse R), and let D be symmetric, non-zero and
    factored as D = Q L (so that the kernel of G is contained in the kernel of D).  Then for some real s the
    quadratic form of G + s D is a sum of card m - 1 squares of linear forms.
*)

theory Pencil_Square_Reduction
  imports Pencil_Kernel_Form SOS_Product_Relation
begin

lemma psd_qf_sandwich:
  fixes L :: "real^'n^'m" and E :: "real^'m^'m"
  shows "Pencil_Rank_Drop.qf (transpose L ** E ** L) w = Pencil_Rank_Drop.qf E (L *v w)"
proof -
  have "inner w ((transpose L ** E ** L) *v w) = inner w (transpose L *v (E *v (L *v w)))"
    by (simp add: matrix_vector_mul_assoc[symmetric])
  also have "transpose L *v (E *v (L *v w)) = (E *v (L *v w)) v* L" by simp
  also have "inner w ((E *v (L *v w)) v* L) = inner ((E *v (L *v w)) v* L) w" by (rule inner_commute)
  also have "\<dots> = inner (E *v (L *v w)) (L *v w)" by (rule dot_lmul_matrix)
  also have "\<dots> = inner (L *v w) (E *v (L *v w))" by (rule inner_commute)
  finally show ?thesis by (simp add: Pencil_Rank_Drop.qf_def)
qed

lemma qf_fun_matrix:
  fixes C :: "real^'m^'m"
  shows "SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) y y = Pencil_Rank_Drop.qf C (\<chi> a. y a)"
proof -
  have "Pencil_Rank_Drop.qf C (\<chi> a. y a) = (\<Sum>a\<in>UNIV. y a * (\<Sum>b\<in>UNIV. C $ a $ b * y b))"
    by (simp add: Pencil_Rank_Drop.qf_def inner_vec_def matrix_vector_mult_def)
  also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>b\<in>UNIV. C $ a $ b * y a * y b)"
    by (simp add: sum_distrib_left algebra_simps)
  finally show ?thesis by (simp add: SOS_Product_Relation.qf_def)
qed

theorem pencil_square_reduction:
  fixes G D :: "real^'n^'n" and L :: "real^'n^'m" and R :: "real^'m^'n" and Q :: "real^'m^'n"
    and E' :: "real^'m^'m"
  assumes hG: "G = transpose L ** E' ** L" and symE: "transpose E' = E'" and pdE: "pdef E'"
    and hR: "L ** R = mat 1" and hD: "D = Q ** L" and sD: "transpose D = D" and nz: "D \<noteq> 0"
  shows "\<exists>s B. \<forall>w. Pencil_Rank_Drop.qf (G + s *\<^sub>R D) w
      = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>i\<in>UNIV. B k i * w $ i)^2)"
proof -
  have sG: "transpose G = G"
    by (simp add: hG matrix_transpose_mul symE matrix_mul_assoc)
  have qG: "Pencil_Rank_Drop.qf G w = Pencil_Rank_Drop.qf E' (L *v w)" for w
    unfolding hG by (rule psd_qf_sandwich)
  have pG: "psd G"
    unfolding psd_def
  proof
    fix w :: "real^'n"
    show "0 \<le> Pencil_Rank_Drop.qf G w"
    proof (cases "L *v w = 0")
      case True
      then have "Pencil_Rank_Drop.qf E' (L *v w) = 0" by (simp add: Pencil_Rank_Drop.qf_def)
      then show ?thesis by (simp add: qG)
    next
      case False
      then have "0 < Pencil_Rank_Drop.qf E' (L *v w)" using pdE unfolding pdef_def by blast
      then show ?thesis by (simp add: qG)
    qed
  qed
  have kerL0: "G *v w = 0 \<and> D *v w = 0" if "L *v w = 0" for w
    using that by (simp add: hG hD matrix_vector_mul_assoc[symmetric])
  have kerD: "D *v w = 0" if "G *v w = 0" for w
  proof (rule ccontr)
    assume nD: "D *v w \<noteq> 0"
    have "L *v w \<noteq> 0" using kerL0 nD by blast
    then have "0 < Pencil_Rank_Drop.qf E' (L *v w)" using pdE unfolding pdef_def by blast
    moreover have "Pencil_Rank_Drop.qf E' (L *v w) = 0" using qG[of w] that by (simp add: Pencil_Rank_Drop.qf_def)
    ultimately show False by simp
  qed
  obtain s v where psdS0: "psd (G + s *\<^sub>R D)" and kv0: "(G + s *\<^sub>R D) *v v = 0" and Gv: "G *v v \<noteq> 0"
    using pencil_kernel_form[OF sG sD pG nz kerD] by blast
  define G' where "G' = G + s *\<^sub>R D"
  have psdS: "psd G'" and kv: "G' *v v = 0" using psdS0 kv0 by (simp_all add: G'_def)
  have sG': "transpose G' = G'" unfolding G'_def
    by (simp add: transpose_add_pl transpose_scaleR_pl sG sD)
  have kerG': "G' *v z = 0" if "L *v z = 0" for z
    using kerL0[OF that] unfolding G'_def
    by (simp add: matrix_vector_mult_add_rdistrib scaleR_matrix_vector_assoc[symmetric])
  have proj: "G' *v w = G' *v (R *v (L *v w))" for w
  proof -
    have "L *v (w - R *v (L *v w)) = 0"
      by (simp add: matrix_vector_mult_diff_distrib matrix_vector_mul_assoc matrix_mul_assoc hR)
    then have "G' *v (w - R *v (L *v w)) = 0" by (rule kerG')
    then show ?thesis by (simp add: matrix_vector_mult_diff_distrib)
  qed
  define C where "C = transpose R ** G' ** R"
  have qC: "Pencil_Rank_Drop.qf C y = Pencil_Rank_Drop.qf G' (R *v y)" for y
    unfolding C_def by (rule psd_qf_sandwich)
  have sC: "transpose C = C" unfolding C_def
    by (simp add: matrix_transpose_mul sG' matrix_mul_assoc)
  define y0 where "y0 = L *v v"
  have y0ne: "y0 \<noteq> 0"
  proof
    assume "y0 = 0"
    then have "L *v v = 0" by (simp add: y0_def)
    then have "G *v v = 0" using kerL0 by blast
    then show False using Gv by simp
  qed
  have Cy0: "C *v y0 = 0"
  proof -
    have "G' *v (R *v y0) = G' *v v" using proj[of v] by (simp add: y0_def)
    then show ?thesis using kv unfolding C_def
      by (simp add: matrix_vector_mul_assoc[symmetric])
  qed
  have symf: "\<And>a b. C $ a $ b = C $ b $ a"
  proof -
    fix a b :: 'm
    have "C $ b $ a = transpose C $ a $ b" by (simp add: transpose_def)
    then show "C $ a $ b = C $ b $ a" using sC by simp
  qed
  have psdf: "\<And>y. 0 \<le> SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) y y"
  proof -
    fix y :: "'m \<Rightarrow> real"
    have "0 \<le> Pencil_Rank_Drop.qf G' (R *v (\<chi> a. y a))"
      using psdS unfolding psd_def by blast
    then show "0 \<le> SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) y y"
      by (simp add: qf_fun_matrix qC)
  qed
  obtain j where uj: "y0 $ j \<noteq> 0" using y0ne by (auto simp: vec_eq_iff)
  have zf: "SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) (\<lambda>a. y0 $ a) (\<lambda>a. y0 $ a) = 0"
  proof -
    have "(\<chi> a. y0 $ a) = y0" by simp
    then show ?thesis by (simp add: qf_fun_matrix Pencil_Rank_Drop.qf_def Cy0)
  qed
  obtain B' where B': "\<And>y. SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) y y
      = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>a\<in>UNIV. B' k a * y a)^2)"
    using kernel_reduction[where u = "\<lambda>a. y0 $ a" and j = j, OF symf psdf _ zf] uj by blast
  define B where "B = (\<lambda>k i. \<Sum>a\<in>UNIV. B' k a * L $ a $ i)"
  show ?thesis
  proof (rule exI[of _ s], rule exI[of _ B], rule allI)
    fix w :: "real^'n"
    have "Pencil_Rank_Drop.qf (G + s *\<^sub>R D) w = Pencil_Rank_Drop.qf G' w" by (simp add: G'_def)
    also have "\<dots> = Pencil_Rank_Drop.qf G' (R *v (L *v w))"
    proof -
      define z where "z = R *v (L *v w)"
      have "Pencil_Rank_Drop.qf G' w = inner w (G' *v z)" by (simp add: Pencil_Rank_Drop.qf_def proj[of w] z_def)
      also have "\<dots> = inner z (G' *v w)" by (rule sym_inner[OF sG'])
      also have "\<dots> = inner z (G' *v z)" by (simp add: proj[of w] z_def)
      finally have "Pencil_Rank_Drop.qf G' w = Pencil_Rank_Drop.qf G' z" by (simp add: Pencil_Rank_Drop.qf_def)
      then show ?thesis by (simp add: z_def)
    qed
    also have "\<dots> = Pencil_Rank_Drop.qf C (L *v w)" by (simp add: qC)
    also have "\<dots> = SOS_Product_Relation.qf UNIV (\<lambda>a b. C $ a $ b) (\<lambda>a. (L *v w) $ a) (\<lambda>a. (L *v w) $ a)"
      by (simp add: qf_fun_matrix)
    also have "\<dots> = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>a\<in>UNIV. B' k a * (L *v w) $ a)^2)" by (rule B')
    also have "\<dots> = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>i\<in>UNIV. B k i * w $ i)^2)"
    proof (rule sum.cong, rule refl)
      fix k :: nat
      assume "k \<in> {..<card (UNIV :: 'm set) - 1}"
      have "(\<Sum>i\<in>UNIV. B k i * w $ i) = (\<Sum>i\<in>UNIV. \<Sum>a\<in>UNIV. B' k a * L $ a $ i * w $ i)"
        by (simp add: B_def sum_distrib_right)
      also have "\<dots> = (\<Sum>a\<in>UNIV. \<Sum>i\<in>UNIV. B' k a * L $ a $ i * w $ i)" by (rule sum.swap)
      also have "\<dots> = (\<Sum>a\<in>UNIV. B' k a * (L *v w) $ a)"
        by (simp add: matrix_vector_mult_def sum_distrib_left mult.assoc)
      finally show "(\<Sum>a\<in>UNIV. B' k a * (L *v w) $ a)^2 = (\<Sum>i\<in>UNIV. B k i * w $ i)^2" by simp
    qed
    finally show "Pencil_Rank_Drop.qf (G + s *\<^sub>R D) w
      = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>i\<in>UNIV. B k i * w $ i)^2)" .
  qed
qed

end
