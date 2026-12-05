(*  Title:      Pencil_Square_Nat.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    The reduction of Pencil_Square_Reduction restated with matrices given as functions on {..<n}, so that the
    numerical hypotheses (an LDL factorisation, a right inverse, a factorisation of D through L) can be checked
    entry by entry on explicit rational tables.
*)

theory Pencil_Square_Nat
  imports Pencil_Square_Reduction
begin

locale idx =
  fixes r :: "'a::finite \<Rightarrow> nat" and n :: nat
  assumes bij: "bij_betw r UNIV {..<n}"
begin

lemma sum_idx: "(\<Sum>i\<in>UNIV. f (r i)) = (\<Sum>k<n. f k)"
  by (rule sum.reindex_bij_betw[OF bij])

lemma card_idx: "card (UNIV :: 'a set) = n"
  using bij_betw_same_card[OF bij] by simp

lemma inj_idx: "r i = r j \<longleftrightarrow> i = j"
  using bij by (auto simp: bij_betw_def inj_def)

lemma lt_idx: "r i < n"
  using bij by (auto simp: bij_betw_def)

lemma ex_idx: "k < n \<Longrightarrow> \<exists>i. r i = k"
proof -
  assume k: "k < n"
  have "r ` UNIV = {..<n}" using bij by (simp add: bij_betw_def)
  then have "k \<in> r ` UNIV" using k by simp
  then show ?thesis by (auto simp: image_def eq_commute)
qed

end

lemma qf_sums:
  fixes M :: "real^'n^'n"
  shows "Pencil_Rank_Drop.qf M w = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. M $ i $ j * w $ i * w $ j)"
proof -
  have "Pencil_Rank_Drop.qf M w = (\<Sum>i\<in>UNIV. w $ i * (\<Sum>j\<in>UNIV. M $ i $ j * w $ j))"
    by (simp add: Pencil_Rank_Drop.qf_def inner_vec_def matrix_vector_mult_def)
  then show ?thesis by (simp add: sum_distrib_left algebra_simps)
qed

lemma sum_diag:
  fixes a :: real and b :: "'a::finite \<Rightarrow> real"
  shows "(\<Sum>j\<in>UNIV. (if i = j then a else 0) * b j) = a * b i"
proof -
  have "(\<Sum>j\<in>UNIV. (if i = j then a else 0) * b j) = (\<Sum>j\<in>UNIV. if j = i then a * b i else 0)"
    by (rule sum.cong) auto
  also have "\<dots> = a * b i" by (simp add: sum.delta)
  finally show ?thesis .
qed

lemma qf_diag:
  fixes c :: "'m::finite \<Rightarrow> real" and y :: "real^'m"
  shows "Pencil_Rank_Drop.qf (\<chi> k l. if k = l then c k else 0) y = (\<Sum>k\<in>UNIV. c k * (y $ k)^2)"
proof -
  have "(\<Sum>j\<in>UNIV. (if i = j then c i else 0) * y $ i * y $ j) = c i * (y $ i)^2" for i
  proof -
    have "(\<Sum>j\<in>UNIV. (if i = j then c i else 0) * y $ i * y $ j)
        = (\<Sum>j\<in>UNIV. (if i = j then c i else 0) * (y $ i * y $ j))" by (simp add: mult.assoc)
    also have "\<dots> = c i * (y $ i * y $ i)" by (rule sum_diag[of i "c i" "\<lambda>j. y $ i * y $ j"])
    finally show ?thesis by (simp add: power2_eq_square)
  qed
  then show ?thesis by (simp add: qf_sums)
qed

lemma mm_comp:
  fixes X :: "real^'m^'n" and Y :: "real^'p^'m"
  shows "(X ** Y) $ i $ j = (\<Sum>k\<in>UNIV. X $ i $ k * Y $ k $ j)"
  by (simp add: matrix_matrix_mult_def)

lemma diag_sandwich_comp:
  fixes A :: "real^'n^'m" and c :: "'m::finite \<Rightarrow> real"
  shows "(transpose A ** (\<chi> k l. if k = l then c k else 0) ** A) $ i $ j
      = (\<Sum>k\<in>UNIV. c k * A $ k $ i * A $ k $ j)"
proof -
  have e1: "(transpose A ** (\<chi> k l. if k = l then c k else 0)) $ i $ k = A $ k $ i * c k" for k
  proof -
    have "(transpose A ** (\<chi> k l. if k = l then c k else 0)) $ i $ k
        = (\<Sum>l\<in>UNIV. A $ l $ i * (if l = k then c l else 0))"
      by (simp add: mm_comp transpose_def)
    also have "\<dots> = (\<Sum>l\<in>UNIV. (if l = k then c k * A $ k $ i else 0))"
      by (rule sum.cong) auto
    also have "\<dots> = A $ k $ i * c k" by (simp add: sum.delta mult.commute)
    finally show ?thesis .
  qed
  have "(transpose A ** (\<chi> k l. if k = l then c k else 0) ** A) $ i $ j
      = (\<Sum>k\<in>UNIV. (transpose A ** (\<chi> k l. if k = l then c k else 0)) $ i $ k * A $ k $ j)"
    by (rule mm_comp)
  also have "\<dots> = (\<Sum>k\<in>UNIV. (A $ k $ i * c k) * A $ k $ j)"
    by (rule sum.cong[OF refl]) (simp add: e1)
  finally show ?thesis by (simp add: algebra_simps)
qed

theorem pencil_square_nat:
  fixes rn :: "'n::finite \<Rightarrow> nat" and rm :: "'m::finite \<Rightarrow> nat"
    and g d L R Q :: "nat \<Rightarrow> nat \<Rightarrow> real" and dd :: "nat \<Rightarrow> real"
  assumes in_n: "idx rn n" and in_m: "idx rm m"
    and hG: "\<And>a b. a < n \<Longrightarrow> b < n \<Longrightarrow> g a b = (\<Sum>k<m. dd k * L k a * L k b)"
    and pos: "\<And>k. k < m \<Longrightarrow> 0 < dd k"
    and hR: "\<And>k l. k < m \<Longrightarrow> l < m \<Longrightarrow> (\<Sum>i<n. L k i * R i l) = (if k = l then 1 else 0)"
    and hD: "\<And>a b. a < n \<Longrightarrow> b < n \<Longrightarrow> d a b = (\<Sum>k<m. Q a k * L k b)"
    and sD: "\<And>a b. a < n \<Longrightarrow> b < n \<Longrightarrow> d a b = d b a"
    and nz: "\<exists>a<n. \<exists>b<n. d a b \<noteq> 0"
  shows "\<exists>s b. \<forall>w. (\<Sum>a<n. \<Sum>c<n. (g a c + s * d a c) * w a * w c)
      = (\<Sum>k<m - 1. (\<Sum>i<n. b k i * w i)^2)"
proof -
  interpret N: idx rn n by (rule in_n)
  interpret M: idx rm m by (rule in_m)
  define Lm :: "real^'n^'m" where "Lm = (\<chi> k i. L (rm k) (rn i))"
  define Rm :: "real^'m^'n" where "Rm = (\<chi> i k. R (rn i) (rm k))"
  define Qm :: "real^'m^'n" where "Qm = (\<chi> i k. Q (rn i) (rm k))"
  define Em :: "real^'m^'m" where "Em = (\<chi> k l. if k = l then dd (rm k) else 0)"
  define Gm where "Gm = transpose Lm ** Em ** Lm"
  define Dm where "Dm = Qm ** Lm"
  have Gc: "Gm $ i $ j = g (rn i) (rn j)" for i j
  proof -
    have "Gm $ i $ j = (\<Sum>k\<in>UNIV. dd (rm k) * Lm $ k $ i * Lm $ k $ j)"
      unfolding Gm_def Em_def by (rule diag_sandwich_comp[of Lm "\<lambda>k. dd (rm k)"])
    also have "\<dots> = (\<Sum>k\<in>UNIV. dd (rm k) * L (rm k) (rn i) * L (rm k) (rn j))"
      by (simp add: Lm_def)
    also have "\<dots> = (\<Sum>k<m. dd k * L k (rn i) * L k (rn j))"
      by (rule M.sum_idx[of "\<lambda>k. dd k * L k (rn i) * L k (rn j)"])
    also have "\<dots> = g (rn i) (rn j)" by (rule hG[symmetric]) (simp_all add: N.lt_idx)
    finally show ?thesis .
  qed
  have Dc: "Dm $ i $ j = d (rn i) (rn j)" for i j
  proof -
    have "Dm $ i $ j = (\<Sum>k\<in>UNIV. Q (rn i) (rm k) * L (rm k) (rn j))"
      by (simp add: Dm_def Qm_def Lm_def matrix_matrix_mult_def)
    also have "\<dots> = (\<Sum>k<m. Q (rn i) k * L k (rn j))"
      by (rule M.sum_idx[of "\<lambda>k. Q (rn i) k * L k (rn j)"])
    also have "\<dots> = d (rn i) (rn j)" by (rule hD[symmetric]) (simp_all add: N.lt_idx)
    finally show ?thesis .
  qed
  have symE: "transpose Em = Em" by (simp add: Em_def vec_eq_iff transpose_def)
  have pdE: "pdef Em"
    unfolding pdef_def
  proof (intro allI impI)
    fix y :: "real^'m"
    assume y: "y \<noteq> 0"
    have eq: "Pencil_Rank_Drop.qf Em y = (\<Sum>k\<in>UNIV. dd (rm k) * (y $ k)^2)"
      unfolding Em_def by (rule qf_diag[of "\<lambda>k. dd (rm k)"])
    obtain k0 where k0: "y $ k0 \<noteq> 0" using y by (auto simp: vec_eq_iff)
    have p0: "0 < dd (rm k0)" by (rule pos[OF M.lt_idx])
    have "0 < dd (rm k0) * (y $ k0)^2" using p0 k0 by simp
    moreover have "0 \<le> dd (rm k) * (y $ k)^2" for k
      using pos[OF M.lt_idx[of k]] by (simp add: less_imp_le)
    ultimately have "0 < (\<Sum>k\<in>UNIV. dd (rm k) * (y $ k)^2)"
      by (intro sum_pos2[of UNIV k0]) auto
    then show "0 < Pencil_Rank_Drop.qf Em y" by (simp add: eq)
  qed
  have hRm: "Lm ** Rm = mat 1"
  proof (rule vec_eq_iff[THEN iffD2], rule allI, rule vec_eq_iff[THEN iffD2], rule allI)
    fix k l
    have "(Lm ** Rm) $ k $ l = (\<Sum>i\<in>UNIV. L (rm k) (rn i) * R (rn i) (rm l))"
      by (simp add: Lm_def Rm_def matrix_matrix_mult_def)
    also have "\<dots> = (\<Sum>i<n. L (rm k) i * R i (rm l))"
      by (rule N.sum_idx[of "\<lambda>i. L (rm k) i * R i (rm l)"])
    also have "\<dots> = (if rm k = rm l then 1 else 0)" by (rule hR) (simp_all add: M.lt_idx)
    finally show "(Lm ** Rm) $ k $ l = mat 1 $ k $ l"
      by (simp add: mat_def M.inj_idx)
  qed
  have sDm: "transpose Dm = Dm"
  proof (rule vec_eq_iff[THEN iffD2], rule allI, rule vec_eq_iff[THEN iffD2], rule allI)
    fix i j :: 'n
    have "d (rn j) (rn i) = d (rn i) (rn j)" by (rule sD[OF N.lt_idx N.lt_idx])
    then show "transpose Dm $ i $ j = Dm $ i $ j" by (simp add: transpose_def Dc)
  qed
  have nzm: "Dm \<noteq> 0"
  proof
    assume z: "Dm = 0"
    obtain a b where ab: "a < n" "b < n" "d a b \<noteq> 0" using nz by blast
    obtain i where i: "rn i = a" using N.ex_idx[OF ab(1)] by blast
    obtain j where j: "rn j = b" using N.ex_idx[OF ab(2)] by blast
    have "Dm $ i $ j = d a b" by (simp add: Dc i j)
    then show False using z ab(3) by simp
  qed
  obtain s B where H: "\<And>w. Pencil_Rank_Drop.qf (Gm + s *\<^sub>R Dm) w
      = (\<Sum>k<card (UNIV :: 'm set) - 1. (\<Sum>i\<in>UNIV. B k i * w $ i)^2)"
    using pencil_square_reduction[OF Gm_def symE pdE hRm Dm_def sDm nzm] by blast
  define b where "b = (\<lambda>k a. B k (inv_into UNIV rn a))"
  have invf: "inv_into UNIV rn (rn i) = i" for i
    by (meson N.bij bij_betw_imp_inj_on inv_into_f_f UNIV_I)
  show ?thesis
  proof (rule exI[of _ s], rule exI[of _ b], rule allI)
    fix w :: "nat \<Rightarrow> real"
    define w' :: "real^'n" where "w' = (\<chi> i. w (rn i))"
    have lhs: "(\<Sum>a<n. \<Sum>c<n. (g a c + s * d a c) * w a * w c) = Pencil_Rank_Drop.qf (Gm + s *\<^sub>R Dm) w'"
    proof -
      have "(\<Sum>a<n. \<Sum>c<n. (g a c + s * d a c) * w a * w c)
          = (\<Sum>i\<in>UNIV. \<Sum>c<n. (g (rn i) c + s * d (rn i) c) * w (rn i) * w c)"
        by (rule N.sum_idx[symmetric, of "\<lambda>a. \<Sum>c<n. (g a c + s * d a c) * w a * w c"])
      also have "\<dots> = (\<Sum>i\<in>UNIV. \<Sum>j\<in>UNIV. (g (rn i) (rn j) + s * d (rn i) (rn j)) * w (rn i) * w (rn j))"
      proof (rule sum.cong[OF refl])
        fix i :: 'n
        assume "i \<in> (UNIV :: 'n set)"
        show "(\<Sum>c<n. (g (rn i) c + s * d (rn i) c) * w (rn i) * w c)
            = (\<Sum>j\<in>UNIV. (g (rn i) (rn j) + s * d (rn i) (rn j)) * w (rn i) * w (rn j))"
          by (rule N.sum_idx[symmetric, of "\<lambda>c. (g (rn i) c + s * d (rn i) c) * w (rn i) * w c"])
      qed
      also have "\<dots> = Pencil_Rank_Drop.qf (Gm + s *\<^sub>R Dm) w'"
        by (simp add: qf_sums w'_def Gc Dc)
      finally show ?thesis .
    qed
    have rhs: "(\<Sum>i\<in>UNIV. B k i * w' $ i) = (\<Sum>i<n. b k i * w i)" for k
    proof -
      have "(\<Sum>i<n. b k i * w i) = (\<Sum>i\<in>UNIV. b k (rn i) * w (rn i))"
        by (rule N.sum_idx[symmetric, of "\<lambda>i. b k i * w i"])
      then show ?thesis by (simp add: b_def invf w'_def)
    qed
    show "(\<Sum>a<n. \<Sum>c<n. (g a c + s * d a c) * w a * w c) = (\<Sum>k<m - 1. (\<Sum>i<n. b k i * w i)^2)"
      by (simp add: lhs H M.card_idx rhs)
  qed
qed

end
