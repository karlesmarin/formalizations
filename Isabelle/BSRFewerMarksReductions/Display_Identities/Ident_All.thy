(*  Title:      Ident_All.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   All the 199 identities pass the check, so every display on the reference table that contains the unions of
   one of them can be written with one square fewer.
*)

section \<open>The 199 identities\<close>

theory Ident_All
  imports Ident_Data Ident_Display
begin

paragraph \<open>Idea.\<close>

text \<open>The check \<open>chk_ident\<close> is a computation with integers. It is run here on the whole list, and the general
  theorem \<open>display_shortens\<close> turns each success into a shorter sum of squares.\<close>

paragraph \<open>Scope.\<close>

text \<open>The table is the reference table with 16 marked cells. This is NOT yet \<open>z\<^sub>2M(6,6) \<le> 25\<close>: it is not shown here
  that every display with 26 squares contains the unions of one of these identities, up to a symmetry.\<close>

paragraph \<open>Open.\<close>

text \<open>Is there a shorter list of identities that is still enough?\<close>

text \<open>All the identities with signs pass the check. Reason: the kernel evaluates the check on the list.\<close>

lemma check_signed: "list_all chk_ident ids_signed"
  unfolding ids_signed_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

text \<open>All the identities with weights pass the check. Reason: the kernel evaluates the check on the list.\<close>

lemma check_weighted: "list_all chk_ident ids_weighted"
  unfolding ids_weighted_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

text \<open>All the dependencies of products pass the check. Reason: the kernel evaluates the check on the list.\<close>

lemma check_dep: "list_all chk_ident ids_dep"
  unfolding ids_dep_def chk_ident_def chk_scaled_def chk_dep_def by code_simp

text \<open>The three lists have 100, 6 and 93 entries. Reason: they are counted.\<close>

lemma length_ids: "length (ids_signed @ ids_weighted @ ids_dep) = 199"
  unfolding ids_signed_def ids_weighted_def ids_dep_def by simp

text \<open>A display on the reference table whose unions contain those of one of the 199 identities is a sum of
  squares of bilinear forms with one square fewer than its number of forms, \<open>16 + #unions\<close>. Reason: the identity
  passes the check, and \<open>display_shortens\<close> applies.\<close>

theorem display_with_identity_shortens:
  fixes \<rho> :: "nat \<Rightarrow> 'm::finite" and \<kappa> :: "nat \<Rightarrow> 'n::finite"
  assumes mem: "(A, ce) \<in> set (ids_signed @ ids_weighted @ ids_dep)" and sub: "set A \<subseteq> U" and fin: "finite U"
  shows "\<exists>g :: nat \<Rightarrow> real^'m \<Rightarrow> real^'n \<Rightarrow> real. (\<forall>t. bilinear (g t)) \<and>
    (\<forall>x y. (\<Sum>t<15 + card U. (g t x y)\<^sup>2) = ref_display \<rho> \<kappa> U x y)"
proof -
  have "chk_ident (A, ce)"
    using mem check_signed check_weighted check_dep unfolding list_all_iff by auto
  then show ?thesis
    by (rule display_shortens[OF _ sub fin])
qed

end
