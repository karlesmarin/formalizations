(*  Title:      Three_By_Three.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: copies of a block of 6 forms on the 3 x 3 grid.
*)

section \<open>For every $k$, a form on $k$ copies of $\mathbb R^3$ and $\mathbb R^3$ that needs $6 k$ squares\<close>

theory Three_By_Three
  imports Display_Copies
begin

paragraph \<open>Idea.\<close>

text \<open>The 6 forms of the block have only one Gram matrix (a local chain forces every inner product),
  so in any sum of squares each copy takes 6 orthonormal coefficient vectors, and since a twist
  \<open>b + s A b\<close> with \<open>A A = 0\<close> makes the products of two copies independent, these sets are orthogonal.\<close>

paragraph \<open>Scope.\<close>

text \<open>Only these forms are bounded, the size \<open>N\<close> of the twist is shown to exist but not computed,
  nothing follows for blocks without a unique Gram matrix, and no novelty is claimed.\<close>

paragraph \<open>Open.\<close>

text \<open>For which blocks with a unique Gram matrix is there a matrix \<open>A\<close> with \<open>A A = 0\<close> whose
  twist \<open>b + A b\<close> makes the products of the forms with those of the twisted copy independent, and why?
  Here \<open>A\<close> was found by computer search.\<close>

text \<open>This theory is generated from a display and an integer matrix \<open>A\<close> with \<open>A A = 0\<close> found by a
computer search. The two certificates (the local chain and the elimination) are checked by the
simplifier inside the logic. Gluing blocks without a twist is Lemma 9.1 of Ouyang, Qi and Yu,
arXiv:2611.13858, for displays with five columns. Nothing here is claimed as new.\<close>

subsection \<open>The block and its Gram matrix\<close>

definition block33_table :: display where
  "block33_table = [((0, 0), []), ((0, 1), [(1, 0)]), ((1, 1), [(2, 0), (0, 2)])]"

definition block33_chain :: "chain_step list" where
  "block33_chain = [Activate (0, 0), Mark_Zero (0, 0) (1, 1) (0, 0), Mark_Zero (0, 0) (1, 2) (0, 0),
    Mark_Zero (0, 0) (2, 1) (0, 0), Mark_Zero (0, 0) (2, 2) (0, 0), Activate (0, 1),
    Mark_Zero (0, 1) (1, 2) (0, 1), Mark_Zero (1, 0) (2, 1) (0, 1), Activate (1, 1),
    Mark_Zero (2, 0) (1, 2) (1, 1), Mark_Zero (0, 2) (2, 1) (1, 1), Mark_Zero (1, 1) (2, 2) (1, 1)]"

definition block33_cells :: "grid_cell list list" where
  "block33_cells = [[(0, 2), (1, 1)], [(1, 0), (0, 1)], [(1, 2)], [(2, 0), (1, 1)], [(2, 1)], [(2, 2)]]"

definition block33_row :: "nat \<Rightarrow> 3" where
  "block33_row i = [1, 2, 3] ! i"

definition block33_column :: "nat \<Rightarrow> 3" where
  "block33_column j = [1, 2, 3] ! j"

definition block33_block :: "nat \<Rightarrow> real^3 \<Rightarrow> real^3 \<Rightarrow> real" where
  "block33_block i = cells_form block33_row block33_column (block33_cells ! i)"

text \<open>The rows are numbered by a bijection. Reason: the list has no repetition and as many elements as the type.\<close>

lemma block33_row_bij: "bij_betw block33_row {..<3} UNIV"
proof -
  have "card (set ([1, 2, 3] :: 3 list)) = CARD(3)"
    by simp
  then have "set ([1, 2, 3] :: 3 list) = UNIV"
    by (intro card_subset_eq) simp_all
  then show ?thesis
    unfolding block33_row_def[abs_def] by (intro bij_betw_nth) simp_all
qed

text \<open>The columns are numbered by a bijection. Reason: as for the rows.\<close>

lemma block33_column_bij: "bij_betw block33_column {..<3} UNIV"
proof -
  have "card (set ([1, 2, 3] :: 3 list)) = CARD(3)"
    by simp
  then have "set ([1, 2, 3] :: 3 list) = UNIV"
    by (intro card_subset_eq) simp_all
  then show ?thesis
    unfolding block33_column_def[abs_def] by (intro bij_betw_nth) simp_all
qed

text \<open>The local chain forces all the inner products that the check asks for. Reason: the simplifier runs the chain.\<close>

lemma block33_full_check: "full_check 3 3 block33_table block33_chain"
  by code_simp

text \<open>The list of cells above is the list of forms of the display. Reason: evaluation of the definition.\<close>

lemma block33_display_forms: "display_forms 3 3 block33_table = block33_cells"
  by code_simp

text \<open>The number of forms of the block. Reason: evaluation.\<close>

lemma block33_length: "length block33_cells = 6"
  by code_simp

text \<open>The block has a unique Gram matrix. Reason: it passes the check, so the theorem on displays applies.\<close>

lemma block33_unique_gram: "unique_gram K 6 block33_block"
  using unique_gram_display[OF block33_full_check block33_row_bij block33_column_bij, of K]
  unfolding block33_display_forms block33_length block33_block_def[abs_def] .

subsection \<open>The twist and the elimination certificate\<close>

definition block33_matrix :: "int list list" where
  "block33_matrix = [[0, 0, 0], [1, 0, 0], [0, 0, 0]]"

definition block33_syzygies :: "(int \<times> nat \<times> nat \<times> nat) list list" where
  "block33_syzygies = [[(1, 0, 0, 1)], [(1, 0, 0, 2)], [(1, 0, 1, 1)], [(1, 0, 1, 2)], [(1, 0, 2, 2)],
    [(2, 1, 0, 1), (- 1, 0, 1, 1), (- 2, 0, 0, 2)], [(1, 1, 0, 2), (- 1, 0, 1, 2)], [(1, 1, 1, 1)],
    [(2, 1, 1, 2), (- 1, 0, 2, 2)], [(1, 1, 2, 2)], [(2, 2, 0, 1), (- 1, 1, 1, 1)],
    [(2, 2, 0, 2), (- 2, 1, 1, 2), (1, 0, 2, 2)], [(1, 2, 1, 1)], [(1, 2, 1, 2)], [(1, 2, 2, 2)]]"

definition block33_rows :: "(nat \<times> nat) linform list" where
  "block33_rows = [[((1, 0), 1)], [((0, 0), 1)], [((1, 1), 2)], [((0, 1), 1), ((1, 2), 1)], [((0, 2), 2)], [((3, 0), 2)],
    [((0, 1), - 1), ((2, 0), 1)], [((3, 1), 2), ((0, 1), 2)], [((2, 1), 2), ((3, 2), 2)], [((2, 2), 2)],
    [((0, 1), - 2), ((4, 0), 2)], [((2, 1), - 2), ((5, 0), 2)], [((4, 1), 2)], [((5, 1), 1), ((4, 2), 1)],
    [((5, 2), 2)]]"

definition block33_equations :: "(nat \<times> nat) linform list list" where
  "block33_equations =
    [[[((1, 1), 1)], [((0, 1), 1)], [((1, 1), 2)], [((0, 1), 1), ((1, 0), 1)], [((0, 0), 2)], [((3, 1), 2)],
       [((0, 1), - 1), ((2, 1), 1)], [((3, 1), 2), ((0, 1), 2)], [((2, 1), 2), ((3, 0), 2)], [((2, 0), 2)],
       [((0, 1), - 2), ((4, 1), 2)], [((2, 1), - 2), ((5, 1), 2)], [((4, 1), 2)], [((5, 1), 1), ((4, 0), 1)],
       [((5, 0), 2)]],
     [[((1, 0), 1), ((1, 1), 1), ((1, 3), 1)], [((0, 0), 1), ((0, 1), 1), ((0, 3), 1)], [((1, 0), 2), ((1, 3), 2)],
       [((0, 0), 1), ((0, 3), 1), ((1, 2), 1)], [((0, 2), 2)], [((3, 0), 2), ((3, 1), 2), ((3, 3), 2)],
       [((0, 0), - 1), ((0, 3), - 1), ((2, 0), 1), ((2, 1), 1), ((2, 3), 1)],
       [((3, 0), 2), ((3, 3), 2), ((0, 0), 2), ((0, 3), 2)], [((2, 0), 2), ((2, 3), 2), ((3, 2), 2)], [((2, 2), 2)],
       [((0, 0), - 2), ((0, 3), - 2), ((4, 0), 2), ((4, 1), 2), ((4, 3), 2)],
       [((2, 0), - 2), ((2, 3), - 2), ((5, 0), 2), ((5, 1), 2), ((5, 3), 2)], [((4, 0), 2), ((4, 3), 2)],
       [((5, 0), 1), ((5, 3), 1), ((4, 2), 1)], [((5, 2), 2)]],
     [[((1, 3), 1), ((1, 4), 1)], [((0, 3), 1), ((0, 4), 1)], [((1, 4), 2)], [((0, 4), 1), ((1, 5), 1)],
       [((0, 5), 2)], [((3, 3), 2), ((3, 4), 2)], [((0, 4), - 1), ((2, 3), 1), ((2, 4), 1)],
       [((3, 4), 2), ((0, 4), 2)], [((2, 4), 2), ((3, 5), 2)], [((2, 5), 2)],
       [((0, 4), - 2), ((4, 3), 2), ((4, 4), 2)], [((2, 4), - 2), ((5, 3), 2), ((5, 4), 2)], [((4, 4), 2)],
       [((5, 4), 1), ((4, 5), 1)], [((5, 5), 2)]]]"

definition block33_steps0 :: "elim_step list" where
  "block33_steps0 = [((1, 1), [(1, 0, 0)]), ((0, 1), [(1, 0, 1)]), ((0, 0), [(1, 0, 4)]), ((3, 1), [(1, 0, 5)]),
    ((2, 0), [(1, 0, 9)]), ((4, 1), [(1, 0, 12)]), ((5, 0), [(1, 0, 14)]), ((0, 2), [(1, 1, 4)]),
    ((2, 2), [(1, 1, 9)]), ((5, 2), [(1, 1, 14)]), ((1, 4), [(1, 2, 2)]), ((0, 5), [(1, 2, 4)]),
    ((2, 5), [(1, 2, 9)]), ((4, 4), [(1, 2, 12)]), ((5, 5), [(1, 2, 14)]), ((1, 0), [(1, 0, 3)]),
    ((2, 1), [(1, 0, 6)]), ((0, 3), [(1, 1, 1)]), ((1, 3), [(1, 2, 0)]), ((3, 0), [(1, 0, 8)]),
    ((5, 1), [(1, 0, 11)]), ((1, 2), [(1, 1, 3)]), ((2, 3), [(1, 1, 6)]), ((0, 4), [(1, 2, 1)]),
    ((4, 0), [(1, 0, 13)]), ((3, 3), [(1, 1, 5)]), ((3, 2), [(1, 1, 8)]), ((5, 3), [(1, 1, 11)]),
    ((1, 5), [(1, 2, 3)]), ((2, 4), [(1, 2, 6)]), ((3, 4), [(1, 2, 7)]), ((4, 3), [(1, 2, 10)]),
    ((4, 2), [(1, 1, 13)]), ((3, 5), [(1, 2, 8)]), ((5, 4), [(1, 2, 11)]), ((4, 5), [(1, 2, 13)])]"

text \<open>The integer matrix has square zero. Reason: evaluation of its entries.\<close>

lemma block33_matrix_square_zero: "square_zero 3 block33_matrix"
  by code_simp

text \<open>All cells lie in the grid. Reason: evaluation.\<close>

lemma block33_range: "in_range 3 3 block33_cells"
  by code_simp

text \<open>The rows and columns named by the certificate exist. Reason: evaluation.\<close>

lemma block33_syzygies_range: "syzygies_in_range 3 3 block33_syzygies"
  by code_simp

text \<open>The reduced equations of the block are the listed ones. Reason: evaluation of the integer combinations.\<close>

lemma block33_rows_eq: "reduced_rows block33_cells block33_syzygies = block33_rows"
  by code_simp

text \<open>The reduced equations mention only columns of the grid. Reason: evaluation.\<close>

lemma block33_rows_below: "\<forall>L \<in> set block33_rows. columns_below 3 L"
  by code_simp

text \<open>The equations for the twisted copy are the listed ones. Reason: evaluation of the substitution.\<close>

lemma block33_equations_eq:
  "equations block33_cells block33_matrix 3 3 block33_rows = block33_equations"
  by code_simp

text \<open>The elimination reaches all products of two forms. Reason: the simplifier runs all the steps. This says that the products are independent, not why such a matrix exists.\<close>

lemma block33_certifies: "certifies block33_equations (block33_steps0) (length block33_cells)"
  by code_simp

text \<open>The products of the block with its twisted copy are independent. Reason: the certificate is valid and the general theorem applies.\<close>

lemma block33_cross:
  "cross_independent 6 block33_block 6
     (\<lambda>j x b. block33_block j x (twist (twist_matrix block33_column 3 block33_matrix) 1 b))"
  using cross_independent_certificate[OF block33_row_bij block33_column_bij block33_range
      block33_syzygies_range block33_rows_eq block33_rows_below block33_equations_eq block33_certifies]
  unfolding block33_length block33_block_def[abs_def] .

subsection \<open>The theorem\<close>

text \<open>The block written out, so that the statement can be read without the lists. Reason: expand the definitions.\<close>

lemma block33_block_explicit:
  "(\<Sum>i<6. (block33_block i x b)\<^sup>2) =
    (x $ 1 * b $ 3 + x $ 2 * b $ 2)\<^sup>2 +
    (x $ 2 * b $ 1 + x $ 1 * b $ 2)\<^sup>2 +
    (x $ 2 * b $ 3)\<^sup>2 +
    (x $ 3 * b $ 1 + x $ 2 * b $ 2)\<^sup>2 +
    (x $ 3 * b $ 2)\<^sup>2 +
    (x $ 3 * b $ 3)\<^sup>2"
proof -
  have "(\<Sum>i<6. (block33_block i x b)\<^sup>2)
      = (\<Sum>cs\<leftarrow>block33_cells. (cells_form block33_row block33_column cs x b)\<^sup>2)"
    by (simp add: block33_block_def sum_list_sum_nth block33_length atLeast0LessThan)
  then show ?thesis
    by (simp add: block33_cells_def cells_form_def block33_row_def block33_column_def add.assoc)
qed

text \<open>For every finite number of copies there is a twist for which the form of the copies is a sum of 6 squares for each copy and of no fewer. Reason: the block has a unique Gram matrix and its products with the twisted copy are independent, so the theorem on copies applies.\<close>

theorem bilinear_squares_need_6_times_k:
  "\<exists>(T :: real^3 \<Rightarrow> real^3) N. linear T \<and> (\<forall>b. T (T b) = 0) \<and> 0 < N \<and>
     (\<exists>w :: nat \<Rightarrow> real^3^'k::finite \<Rightarrow> real^3 \<Rightarrow> real.
        (\<forall>t < 6 * CARD('k). bilinear (w t)) \<and>
        (\<forall>X b. (\<Sum>t < 6 * CARD('k). (w t X b)\<^sup>2) = copies_form block33_block 6 T N X b)) \<and>
     (\<forall>K (w :: nat \<Rightarrow> real^3^'k \<Rightarrow> real^3 \<Rightarrow> real).
        (\<forall>t<K. bilinear (w t)) \<longrightarrow>
        (\<forall>X b. (\<Sum>t<K. (w t X b)\<^sup>2) = copies_form block33_block 6 T N X b) \<longrightarrow>
        6 * CARD('k) \<le> K)"
proof -
  define T where "T = twist_matrix block33_column 3 block33_matrix"
  have T: "linear T"
    unfolding T_def by (rule linear_twist_matrix)
  have TT: "T (T b) = 0" for b
    unfolding T_def by (rule twist_matrix_square[OF block33_column_bij block33_matrix_square_zero])
  have block: "bilinear (block33_block i)" for i
    unfolding block33_block_def by (rule bilinear_cells_form)
  obtain N where N: "0 < N" and bound: "\<forall>K (w :: nat \<Rightarrow> real^3^'k \<Rightarrow> real^3 \<Rightarrow> real).
      (\<forall>t<K. bilinear (w t)) \<longrightarrow>
      (\<forall>X b. (\<Sum>t<K. (w t X b)\<^sup>2) = copies_form block33_block 6 T N X b) \<longrightarrow>
      6 * CARD('k) \<le> K"
    using copies_need_all_squares[where f = block33_block and s = 6 and T = T,
        OF block block33_unique_gram T TT block33_cross[folded T_def]]
    by blast
  have "\<exists>w :: nat \<Rightarrow> real^3^'k \<Rightarrow> real^3 \<Rightarrow> real.
      (\<forall>t < 6 * CARD('k). bilinear (w t)) \<and>
      (\<forall>X b. (\<Sum>t < 6 * CARD('k). (w t X b)\<^sup>2) = copies_form block33_block 6 T N X b)"
    by (rule copies_form_sum_of_squares[OF block T])
  then show ?thesis
    using T TT N bound by blast
qed

end
