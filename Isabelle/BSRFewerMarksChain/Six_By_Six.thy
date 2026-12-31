(*  Title:      Six_By_Six.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: a form on the 6 x 6 grid that is not a sum of fewer than 26 squares.
*)

section \<open>A biquadratic form on the $6 \times 6$ grid that needs 26 squares\<close>

theory Six_By_Six
  imports Display_Chain
begin

text \<open>This theory is generated from a display found by a computer search. The proof is the chain, which the
simplifier checks inside the logic.\<close>

definition six_by_six_table :: display where
  "six_by_six_table = [((4, 4), [(0, 3), (0, 4), (3, 0)]), ((3, 4), []), ((5, 4), [(1, 5), (3, 1), (3, 5), (5, 1)]), 
    ((1, 1), []), ((3, 3), [(0, 2), (1, 0), (2, 0), (2, 1)]), ((4, 3), []), 
    ((0, 0), []), ((5, 5), []), ((2, 2), []), 
    ((5, 2), [(2, 3), (4, 5)])]"

definition six_by_six_chain :: "chain_step list" where
  "six_by_six_chain = [Activate (3, 4), Activate (1, 1), Activate (4, 3), Activate (0, 0), 
    Activate (5, 5), Activate (2, 2), Mark_Zero (3, 4) (0, 0) (3, 4), Mark_Zero (3, 4) (0, 1) (3, 4), 
    Mark_Zero (3, 4) (0, 2) (3, 4), Mark_Zero (3, 4) (0, 3) (3, 4), Mark_Zero (3, 4) (0, 5) (3, 4), Mark_Zero (3, 4) (1, 0) (3, 4), 
    Mark_Zero (3, 4) (1, 1) (3, 4), Mark_Zero (3, 4) (1, 2) (3, 4), Mark_Zero (3, 4) (1, 3) (3, 4), Mark_Zero (3, 4) (1, 5) (3, 4), 
    Mark_Zero (3, 4) (2, 0) (3, 4), Mark_Zero (3, 4) (2, 1) (3, 4), Mark_Zero (3, 4) (2, 2) (3, 4), Mark_Zero (3, 4) (2, 3) (3, 4), 
    Mark_Zero (3, 4) (2, 5) (3, 4), Mark_Zero (3, 4) (4, 0) (3, 4), Mark_Zero (3, 4) (4, 1) (3, 4), Mark_Zero (3, 4) (4, 2) (3, 4), 
    Mark_Zero (3, 4) (4, 3) (3, 4), Mark_Zero (3, 4) (4, 5) (3, 4), Mark_Zero (3, 4) (5, 0) (3, 4), Mark_Zero (3, 4) (5, 1) (3, 4), 
    Mark_Zero (3, 4) (5, 2) (3, 4), Mark_Zero (3, 4) (5, 3) (3, 4), Mark_Zero (3, 4) (5, 5) (3, 4), Mark_Zero (1, 1) (0, 0) (1, 1), 
    Mark_Zero (1, 1) (0, 2) (1, 1), Mark_Zero (1, 1) (0, 3) (1, 1), Mark_Zero (1, 1) (0, 4) (1, 1), Mark_Zero (1, 1) (0, 5) (1, 1), 
    Mark_Zero (1, 1) (2, 0) (1, 1), Mark_Zero (1, 1) (2, 2) (1, 1), Mark_Zero (1, 1) (2, 3) (1, 1), Mark_Zero (1, 1) (2, 4) (1, 1), 
    Mark_Zero (1, 1) (2, 5) (1, 1), Mark_Zero (1, 1) (3, 0) (1, 1), Mark_Zero (1, 1) (3, 2) (1, 1), Mark_Zero (1, 1) (3, 3) (1, 1), 
    Mark_Zero (1, 1) (3, 5) (1, 1), Mark_Zero (1, 1) (4, 0) (1, 1), Mark_Zero (1, 1) (4, 2) (1, 1), Mark_Zero (1, 1) (4, 3) (1, 1), 
    Mark_Zero (1, 1) (4, 4) (1, 1), Mark_Zero (1, 1) (4, 5) (1, 1), Mark_Zero (1, 1) (5, 0) (1, 1), Mark_Zero (1, 1) (5, 2) (1, 1), 
    Mark_Zero (1, 1) (5, 3) (1, 1), Mark_Zero (1, 1) (5, 4) (1, 1), Mark_Zero (1, 1) (5, 5) (1, 1), Mark_Zero (4, 3) (0, 0) (4, 3), 
    Mark_Zero (4, 3) (0, 1) (4, 3), Mark_Zero (4, 3) (0, 2) (4, 3), Mark_Zero (4, 3) (0, 4) (4, 3), Mark_Zero (4, 3) (0, 5) (4, 3), 
    Mark_Zero (4, 3) (1, 0) (4, 3), Mark_Zero (4, 3) (1, 2) (4, 3), Mark_Zero (4, 3) (1, 4) (4, 3), Mark_Zero (4, 3) (1, 5) (4, 3), 
    Mark_Zero (4, 3) (2, 0) (4, 3), Mark_Zero (4, 3) (2, 1) (4, 3), Mark_Zero (4, 3) (2, 2) (4, 3), Mark_Zero (4, 3) (2, 4) (4, 3), 
    Mark_Zero (4, 3) (2, 5) (4, 3), Mark_Zero (4, 3) (3, 0) (4, 3), Mark_Zero (4, 3) (3, 1) (4, 3), Mark_Zero (4, 3) (3, 2) (4, 3), 
    Mark_Zero (4, 3) (3, 5) (4, 3), Mark_Zero (4, 3) (5, 0) (4, 3), Mark_Zero (4, 3) (5, 1) (4, 3), Mark_Zero (4, 3) (5, 2) (4, 3), 
    Mark_Zero (4, 3) (5, 4) (4, 3), Mark_Zero (4, 3) (5, 5) (4, 3), Mark_Zero (0, 0) (1, 2) (0, 0), Mark_Zero (0, 0) (1, 3) (0, 0), 
    Mark_Zero (0, 0) (1, 4) (0, 0), Mark_Zero (0, 0) (1, 5) (0, 0), Mark_Zero (0, 0) (2, 1) (0, 0), Mark_Zero (0, 0) (2, 2) (0, 0), 
    Mark_Zero (0, 0) (2, 3) (0, 0), Mark_Zero (0, 0) (2, 4) (0, 0), Mark_Zero (0, 0) (2, 5) (0, 0), Mark_Zero (0, 0) (3, 1) (0, 0), 
    Mark_Zero (0, 0) (3, 2) (0, 0), Mark_Zero (0, 0) (3, 3) (0, 0), Mark_Zero (0, 0) (3, 5) (0, 0), Mark_Zero (0, 0) (4, 1) (0, 0), 
    Mark_Zero (0, 0) (4, 2) (0, 0), Mark_Zero (0, 0) (4, 4) (0, 0), Mark_Zero (0, 0) (4, 5) (0, 0), Mark_Zero (0, 0) (5, 1) (0, 0), 
    Mark_Zero (0, 0) (5, 2) (0, 0), Mark_Zero (0, 0) (5, 3) (0, 0), Mark_Zero (0, 0) (5, 4) (0, 0), Mark_Zero (0, 0) (5, 5) (0, 0), 
    Mark_Zero (5, 5) (0, 1) (5, 5), Mark_Zero (5, 5) (0, 2) (5, 5), Mark_Zero (5, 5) (0, 3) (5, 5), Mark_Zero (5, 5) (0, 4) (5, 5), 
    Mark_Zero (5, 5) (1, 0) (5, 5), Mark_Zero (5, 5) (1, 2) (5, 5), Mark_Zero (5, 5) (1, 3) (5, 5), Mark_Zero (5, 5) (1, 4) (5, 5), 
    Mark_Zero (5, 5) (2, 0) (5, 5), Mark_Zero (5, 5) (2, 1) (5, 5), Mark_Zero (5, 5) (2, 3) (5, 5), Mark_Zero (5, 5) (2, 4) (5, 5), 
    Mark_Zero (5, 5) (3, 0) (5, 5), Mark_Zero (5, 5) (3, 1) (5, 5), Mark_Zero (5, 5) (3, 2) (5, 5), Mark_Zero (5, 5) (3, 3) (5, 5), 
    Mark_Zero (5, 5) (4, 0) (5, 5), Mark_Zero (5, 5) (4, 1) (5, 5), Mark_Zero (5, 5) (4, 2) (5, 5), Mark_Zero (5, 5) (4, 4) (5, 5), 
    Mark_Zero (2, 2) (0, 1) (2, 2), Mark_Zero (2, 2) (0, 3) (2, 2), Mark_Zero (2, 2) (0, 4) (2, 2), Mark_Zero (2, 2) (0, 5) (2, 2), 
    Mark_Zero (2, 2) (1, 0) (2, 2), Mark_Zero (2, 2) (1, 3) (2, 2), Mark_Zero (2, 2) (1, 4) (2, 2), Mark_Zero (2, 2) (1, 5) (2, 2), 
    Mark_Zero (2, 2) (3, 0) (2, 2), Mark_Zero (2, 2) (3, 1) (2, 2), Mark_Zero (2, 2) (3, 3) (2, 2), Mark_Zero (2, 2) (3, 5) (2, 2), 
    Mark_Zero (2, 2) (4, 0) (2, 2), Mark_Zero (2, 2) (4, 1) (2, 2), Mark_Zero (2, 2) (4, 4) (2, 2), Mark_Zero (2, 2) (4, 5) (2, 2), 
    Mark_Zero (2, 2) (5, 0) (2, 2), Mark_Zero (2, 2) (5, 1) (2, 2), Mark_Zero (2, 2) (5, 3) (2, 2), Mark_Zero (2, 2) (5, 4) (2, 2), 
    Activate (4, 4), Activate (5, 4), Activate (5, 2), Mark_Zero (4, 4) (0, 1) (4, 4), 
    Mark_Zero (4, 4) (0, 2) (4, 4), Mark_Zero (4, 4) (0, 5) (4, 4), Mark_Zero (4, 4) (1, 0) (4, 4), Mark_Zero (0, 3) (1, 4) (4, 4), 
    Mark_Zero (4, 4) (2, 0) (4, 4), Mark_Zero (0, 3) (2, 4) (4, 4), Mark_Zero (0, 3) (3, 1) (4, 4), Mark_Zero (0, 3) (3, 2) (4, 4), 
    Mark_Zero (0, 3) (3, 5) (4, 4), Mark_Zero (3, 0) (4, 1) (4, 4), Mark_Zero (3, 0) (4, 2) (4, 4), Mark_Zero (3, 0) (4, 5) (4, 4), 
    Mark_Zero (4, 4) (5, 0) (4, 4), Mark_Zero (0, 3) (5, 4) (4, 4), Mark_Zero (3, 1) (0, 5) (5, 4), Mark_Zero (3, 1) (2, 5) (5, 4), 
    Mark_Zero (3, 1) (4, 5) (5, 4), Mark_Zero (3, 1) (5, 0) (5, 4), Mark_Zero (3, 1) (5, 2) (5, 4), Mark_Zero (3, 1) (5, 3) (5, 4), 
    Mark_Zero (4, 5) (0, 2) (5, 2), Mark_Zero (5, 2) (0, 3) (5, 2), Mark_Zero (5, 2) (0, 4) (5, 2), Mark_Zero (2, 3) (0, 5) (5, 2), 
    Mark_Zero (4, 5) (1, 2) (5, 2), Mark_Zero (5, 2) (1, 3) (5, 2), Mark_Zero (2, 3) (1, 5) (5, 2), Mark_Zero (4, 5) (2, 0) (5, 2), 
    Mark_Zero (4, 5) (2, 1) (5, 2), Mark_Zero (4, 5) (2, 4) (5, 2), Mark_Zero (2, 3) (3, 1) (5, 2), Mark_Zero (4, 5) (3, 2) (5, 2), 
    Mark_Zero (5, 2) (3, 3) (5, 2), Mark_Zero (2, 3) (3, 5) (5, 2), Mark_Zero (5, 2) (4, 0) (5, 2), Mark_Zero (5, 2) (4, 1) (5, 2), 
    Mark_Zero (5, 2) (4, 4) (5, 2), Mark_Zero (2, 3) (5, 0) (5, 2), Mark_Zero (2, 3) (5, 1) (5, 2), Mark_Zero (2, 3) (5, 4) (5, 2), 
    Mark_Zero (3, 0) (1, 3) (4, 4), Mark_Zero (3, 0) (2, 3) (4, 4), Mark_Zero (3, 0) (5, 2) (4, 4), Mark_Zero (3, 0) (5, 3) (4, 4), 
    Mark_Zero (5, 4) (0, 1) (5, 4), Mark_Zero (1, 5) (0, 4) (5, 4), Mark_Zero (5, 4) (2, 1) (5, 4), Mark_Zero (1, 5) (2, 4) (5, 4), 
    Mark_Zero (1, 5) (3, 0) (5, 4), Mark_Zero (1, 5) (3, 2) (5, 4), Mark_Zero (1, 5) (3, 3) (5, 4), Mark_Zero (5, 4) (4, 1) (5, 4), 
    Mark_Zero (3, 1) (4, 2) (5, 4), Mark_Zero (1, 5) (4, 4) (5, 4), Activate (3, 3), Mark_Zero (0, 3) (1, 5) (4, 4), 
    Mark_Zero (0, 3) (5, 1) (4, 4), Mark_Zero (5, 4) (1, 0) (5, 4), Mark_Zero (5, 4) (1, 2) (5, 4), Mark_Zero (5, 4) (1, 3) (5, 4), 
    Mark_Zero (2, 3) (1, 4) (5, 2), Mark_Zero (2, 1) (0, 3) (3, 3), Mark_Zero (2, 1) (0, 4) (3, 3), Mark_Zero (2, 1) (0, 5) (3, 3), 
    Mark_Zero (3, 3) (1, 2) (3, 3), Mark_Zero (1, 0) (2, 3) (3, 3), Mark_Zero (1, 0) (2, 4) (3, 3), Mark_Zero (1, 0) (2, 5) (3, 3), 
    Mark_Zero (2, 1) (3, 0) (3, 3), Mark_Zero (0, 2) (3, 1) (3, 3), Mark_Zero (1, 0) (3, 2) (3, 3), Mark_Zero (2, 1) (4, 0) (3, 3), 
    Mark_Zero (0, 2) (4, 1) (3, 3), Mark_Zero (1, 0) (4, 2) (3, 3), Mark_Zero (2, 1) (4, 4) (3, 3), Mark_Zero (1, 0) (4, 5) (3, 3), 
    Mark_Zero (2, 1) (5, 0) (3, 3), Mark_Zero (0, 2) (5, 1) (3, 3), Mark_Zero (1, 0) (5, 2) (3, 3), Mark_Zero (1, 0) (5, 3) (3, 3), 
    Mark_Zero (2, 0) (5, 4) (3, 3), Mark_Zero (3, 5) (2, 0) (5, 4), Mark_Zero (5, 1) (4, 0) (5, 4), Mark_Zero (4, 5) (0, 1) (5, 2), 
    Mark_Zero (0, 2) (1, 3) (3, 3), Mark_Zero (0, 2) (1, 4) (3, 3), Mark_Zero (0, 2) (1, 5) (3, 3), Mark_Zero (0, 2) (3, 5) (3, 3), 
    Mark_Zero (4, 4) (1, 2) (4, 4), Mark_Zero (0, 4) (2, 5) (4, 4)]"

lemma six_by_six_chain_ok: "chain_check 6 6 six_by_six_table six_by_six_chain"
  by code_simp

lemma six_by_six_basis_table: "basis_cells 6 6 six_by_six_table = [(0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 0), (1, 2), (1, 3), (1, 4), 
    (1, 5), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (3, 0), (3, 1), (3, 2), 
    (3, 5), (4, 0), (4, 1), (4, 2), (4, 5), (5, 0), (5, 1), (5, 3)]"
  by code_simp

lemma six_by_six_table_wf: "wf_display 6 6 six_by_six_table"
  by code_simp

lemma six_by_six_table_distinct: "distinct (map fst six_by_six_table)"
  by code_simp

lemma six_by_six_form_table:
  "display_form 6 6 six_by_six_table x y =
    (x 0 * y 1)\<^sup>2 + (x 0 * y 2 + x 3 * y 3)\<^sup>2 + (x 0 * y 3 + x 4 * y 4)\<^sup>2 + 
    (x 0 * y 4 + x 4 * y 4)\<^sup>2 + (x 0 * y 5)\<^sup>2 + (x 1 * y 0 + x 3 * y 3)\<^sup>2 + 
    (x 1 * y 2)\<^sup>2 + (x 1 * y 3)\<^sup>2 + (x 1 * y 4)\<^sup>2 + 
    (x 1 * y 5 + x 5 * y 4)\<^sup>2 + (x 2 * y 0 + x 3 * y 3)\<^sup>2 + (x 2 * y 1 + x 3 * y 3)\<^sup>2 + 
    (x 2 * y 3 + x 5 * y 2)\<^sup>2 + (x 2 * y 4)\<^sup>2 + (x 2 * y 5)\<^sup>2 + 
    (x 3 * y 0 + x 4 * y 4)\<^sup>2 + (x 3 * y 1 + x 5 * y 4)\<^sup>2 + (x 3 * y 2)\<^sup>2 + 
    (x 3 * y 5 + x 5 * y 4)\<^sup>2 + (x 4 * y 0)\<^sup>2 + (x 4 * y 1)\<^sup>2 + 
    (x 4 * y 2)\<^sup>2 + (x 4 * y 5 + x 5 * y 2)\<^sup>2 + (x 5 * y 0)\<^sup>2 + 
    (x 5 * y 1 + x 5 * y 4)\<^sup>2 + (x 5 * y 3)\<^sup>2"
  unfolding display_form_list[OF six_by_six_table_wf six_by_six_table_distinct] six_by_six_basis_table
  by (simp add: centres_of_def six_by_six_table_def add.assoc)

theorem six_by_six_needs_26_squares:
  fixes b :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> real"
  assumes "\<And>x y. (\<Sum>k<r. (\<Sum>i<6. \<Sum>j<6. b k (i, j) * x i * y j)\<^sup>2) =
    (x 0 * y 1)\<^sup>2 + (x 0 * y 2 + x 3 * y 3)\<^sup>2 + (x 0 * y 3 + x 4 * y 4)\<^sup>2 + 
    (x 0 * y 4 + x 4 * y 4)\<^sup>2 + (x 0 * y 5)\<^sup>2 + (x 1 * y 0 + x 3 * y 3)\<^sup>2 + 
    (x 1 * y 2)\<^sup>2 + (x 1 * y 3)\<^sup>2 + (x 1 * y 4)\<^sup>2 + 
    (x 1 * y 5 + x 5 * y 4)\<^sup>2 + (x 2 * y 0 + x 3 * y 3)\<^sup>2 + (x 2 * y 1 + x 3 * y 3)\<^sup>2 + 
    (x 2 * y 3 + x 5 * y 2)\<^sup>2 + (x 2 * y 4)\<^sup>2 + (x 2 * y 5)\<^sup>2 + 
    (x 3 * y 0 + x 4 * y 4)\<^sup>2 + (x 3 * y 1 + x 5 * y 4)\<^sup>2 + (x 3 * y 2)\<^sup>2 + 
    (x 3 * y 5 + x 5 * y 4)\<^sup>2 + (x 4 * y 0)\<^sup>2 + (x 4 * y 1)\<^sup>2 + 
    (x 4 * y 2)\<^sup>2 + (x 4 * y 5 + x 5 * y 2)\<^sup>2 + (x 5 * y 0)\<^sup>2 + 
    (x 5 * y 1 + x 5 * y 4)\<^sup>2 + (x 5 * y 3)\<^sup>2"
  shows "26 \<le> r"
proof -
  have "length (basis_cells 6 6 six_by_six_table) \<le> r"
    by (rule chain_lower_bound[OF six_by_six_chain_ok]) (rule trans[OF assms six_by_six_form_table[symmetric]])
  then show ?thesis
    by (simp add: six_by_six_basis_table)
qed

end
