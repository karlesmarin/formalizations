(*  Title:      Relation_Bridge.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause
*)

theory Relation_Bridge
  imports SOS_Product_Relation "HOL-Library.Numeral_Type"
begin

text \<open>Bridge from forms indexed by the segment {..<N} of the naturals to the
type-indexed theorem product_relation_reduces. The finite type 'n only serves
to carry the index set; it must have exactly N elements.\<close>

lemma relation_bridge_type:
  fixes g :: "nat \<Rightarrow> 'x \<Rightarrow> real" and C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes N: "CARD('n::finite) = N"
    and sym: "\<And>i l. C i l = C l i"
    and ne: "\<exists>i<N. \<exists>l<N. C i l \<noteq> 0"
    and rel: "\<And>x. (\<Sum>i<N. \<Sum>l<N. C i l * g i x * g l x) = 0"
  shows "\<exists>B. \<forall>x. (\<Sum>i<N. (g i x)^2) = (\<Sum>k<N - 1. (\<Sum>i<N. B k i * g i x)^2)"
proof -
  obtain h where h: "bij_betw h {..<N} (UNIV :: 'n set)"
    using ex_bij_betw_nat_finite[of "UNIV :: 'n set"] N by (auto simp: lessThan_atLeast0)
  have inj: "inj_on h {..<N}" using h by (simp add: bij_betw_def)
  define v where "v = inv_into {..<N} h"
  have vh: "v (h j) = j" if "j < N" for j
    unfolding v_def using inj that by simp
  define f where "f i x = g (v i) x" for i x
  define C' where "C' i l = C (v i) (v l)" for i l
  have reidx: "(\<Sum>i\<in>UNIV. F i) = (\<Sum>j<N. F (h j))" for F :: "'n \<Rightarrow> real"
    using sum.reindex_bij_betw[OF h, of F] by simp
  have sym': "\<And>i l. C' i l = C' l i" unfolding C'_def by (rule sym)
  have ne': "\<exists>i l. C' i l \<noteq> 0"
  proof -
    obtain i l where "i < N" "l < N" "C i l \<noteq> 0" using ne by blast
    hence "C' (h i) (h l) \<noteq> 0" unfolding C'_def by (simp add: vh)
    thus ?thesis by blast
  qed
  have rel': "\<And>x. (\<Sum>i\<in>UNIV. \<Sum>l\<in>UNIV. C' i l * f i x * f l x) = 0"
  proof -
    fix x
    have step: "(\<Sum>l\<in>UNIV. C' (h j) l * f (h j) x * f l x) = (\<Sum>m<N. C j m * g j x * g m x)"
      if jN: "j < N" for j
    proof -
      have "(\<Sum>l\<in>UNIV. C' (h j) l * f (h j) x * f l x)
          = (\<Sum>m<N. C' (h j) (h m) * f (h j) x * f (h m) x)"
        by (rule reidx[of "\<lambda>l. C' (h j) l * f (h j) x * f l x"])
      also have "\<dots> = (\<Sum>m<N. C j m * g j x * g m x)"
      proof (rule sum.cong[OF refl])
        fix m assume "m \<in> {..<N}"
        hence mN: "m < N" by simp
        show "C' (h j) (h m) * f (h j) x * f (h m) x = C j m * g j x * g m x"
          by (simp add: C'_def f_def vh jN mN)
      qed
      finally show ?thesis .
    qed
    have "(\<Sum>i\<in>UNIV. \<Sum>l\<in>UNIV. C' i l * f i x * f l x)
        = (\<Sum>j<N. \<Sum>l\<in>UNIV. C' (h j) l * f (h j) x * f l x)"
      by (rule reidx[of "\<lambda>i. \<Sum>l\<in>UNIV. C' i l * f i x * f l x"])
    also have "\<dots> = (\<Sum>j<N. \<Sum>m<N. C j m * g j x * g m x)"
      by (rule sum.cong[OF refl]) (use step in simp)
    finally have "(\<Sum>i\<in>UNIV. \<Sum>l\<in>UNIV. C' i l * f i x * f l x)
        = (\<Sum>j<N. \<Sum>m<N. C j m * g j x * g m x)" .
    thus "(\<Sum>i\<in>UNIV. \<Sum>l\<in>UNIV. C' i l * f i x * f l x) = 0" using rel by simp
  qed
  obtain B' where B': "\<And>x. (\<Sum>i\<in>UNIV. (f i x)^2)
      = (\<Sum>k<card (UNIV :: 'n set) - 1. (\<Sum>i\<in>UNIV. B' k i * f i x)^2)"
    using product_relation_reduces[where f = f and C = C', OF sym' ne' rel'] by blast
  show ?thesis
  proof (intro exI[where x = "\<lambda>k j. B' k (h j)"] allI)
    fix x
    have fh: "f (h j) x = g j x" if "j < N" for j unfolding f_def using that by (simp add: vh)
    have e1: "(\<Sum>i<N. (g i x)^2) = (\<Sum>i\<in>UNIV. (f i x)^2)"
    proof -
      have "(\<Sum>i\<in>UNIV. (f i x)^2) = (\<Sum>j<N. (f (h j) x)^2)"
        by (rule reidx[of "\<lambda>i. (f i x)^2"])
      also have "\<dots> = (\<Sum>i<N. (g i x)^2)"
        by (rule sum.cong[OF refl]) (simp add: fh)
      finally show ?thesis by simp
    qed
    have e3: "(\<Sum>i\<in>UNIV. B' k i * f i x) = (\<Sum>i<N. B' k (h i) * g i x)" for k
    proof -
      have "(\<Sum>i\<in>UNIV. B' k i * f i x) = (\<Sum>j<N. B' k (h j) * f (h j) x)"
        by (rule reidx[of "\<lambda>i. B' k i * f i x"])
      also have "\<dots> = (\<Sum>i<N. B' k (h i) * g i x)"
        by (rule sum.cong[OF refl]) (simp add: fh)
      finally show ?thesis .
    qed
    have "(\<Sum>i<N. (g i x)^2) = (\<Sum>i\<in>UNIV. (f i x)^2)" by (rule e1)
    also have "\<dots> = (\<Sum>k<N - 1. (\<Sum>i\<in>UNIV. B' k i * f i x)^2)" using B' N by simp
    also have "\<dots> = (\<Sum>k<N - 1. (\<Sum>i<N. B' k (h i) * g i x)^2)" by (simp add: e3)
    finally show "(\<Sum>i<N. (g i x)^2) = (\<Sum>k<N - 1. (\<Sum>i<N. B' k (h i) * g i x)^2)" .
  qed
qed

lemma relation_bridge_11:
  fixes g :: "nat \<Rightarrow> 'x \<Rightarrow> real" and C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes "\<And>i l. C i l = C l i" and "\<exists>i<(11::nat). \<exists>l<(11::nat). C i l \<noteq> 0"
    and "\<And>x. (\<Sum>i<(11::nat). \<Sum>l<(11::nat). C i l * g i x * g l x) = 0"
  shows "\<exists>B. \<forall>x. (\<Sum>i<(11::nat). (g i x)^2)
      = (\<Sum>k<(11::nat) - 1. (\<Sum>i<(11::nat). B k i * g i x)^2)"
  by (rule relation_bridge_type[where 'n = 11]) (use assms in simp_all)

lemma relation_bridge_12:
  fixes g :: "nat \<Rightarrow> 'x \<Rightarrow> real" and C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes "\<And>i l. C i l = C l i" and "\<exists>i<(12::nat). \<exists>l<(12::nat). C i l \<noteq> 0"
    and "\<And>x. (\<Sum>i<(12::nat). \<Sum>l<(12::nat). C i l * g i x * g l x) = 0"
  shows "\<exists>B. \<forall>x. (\<Sum>i<(12::nat). (g i x)^2)
      = (\<Sum>k<(12::nat) - 1. (\<Sum>i<(12::nat). B k i * g i x)^2)"
  by (rule relation_bridge_type[where 'n = 12]) (use assms in simp_all)

lemma relation_bridge_13:
  fixes g :: "nat \<Rightarrow> 'x \<Rightarrow> real" and C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes "\<And>i l. C i l = C l i" and "\<exists>i<(13::nat). \<exists>l<(13::nat). C i l \<noteq> 0"
    and "\<And>x. (\<Sum>i<(13::nat). \<Sum>l<(13::nat). C i l * g i x * g l x) = 0"
  shows "\<exists>B. \<forall>x. (\<Sum>i<(13::nat). (g i x)^2)
      = (\<Sum>k<(13::nat) - 1. (\<Sum>i<(13::nat). B k i * g i x)^2)"
  by (rule relation_bridge_type[where 'n = 13]) (use assms in simp_all)

lemma relation_bridge_14:
  fixes g :: "nat \<Rightarrow> 'x \<Rightarrow> real" and C :: "nat \<Rightarrow> nat \<Rightarrow> real"
  assumes "\<And>i l. C i l = C l i" and "\<exists>i<(14::nat). \<exists>l<(14::nat). C i l \<noteq> 0"
    and "\<And>x. (\<Sum>i<(14::nat). \<Sum>l<(14::nat). C i l * g i x * g l x) = 0"
  shows "\<exists>B. \<forall>x. (\<Sum>i<(14::nat). (g i x)^2)
      = (\<Sum>k<(14::nat) - 1. (\<Sum>i<(14::nat). B k i * g i x)^2)"
  by (rule relation_bridge_type[where 'n = 14]) (use assms in simp_all)

end
