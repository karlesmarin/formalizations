(*  Title:      Seven_By_Six.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: a form on the 7 x 6 grid that is not a sum of fewer than 30 squares.
*)

section \<open>A biquadratic form on the $7 \times 6$ grid that needs 30 squares\<close>

theory Seven_By_Six
  imports Display_Chain_Fast
begin

text \<open>This theory is generated from a display found by a computer search. The proof is the chain, which the
simplifier checks inside the logic.\<close>

definition seven_by_six_table :: display where
  "seven_by_six_table = [((0, 5), []), ((6, 3), [(6, 0)]), ((5, 0), [(4, 4)]), 
    ((2, 2), []), ((6, 4), [(1, 0), (4, 0)]), ((3, 5), [(0, 4), (1, 1)]), 
    ((4, 2), [(2, 1), (2, 3), (3, 2), (3, 3)]), ((5, 2), [(0, 0), (2, 5), (4, 1)]), ((4, 3), []), 
    ((3, 1), []), ((1, 4), []), ((6, 5), [(0, 1), (1, 3), (2, 0), (5, 4)])]"

definition seven_by_six_chain :: "chain_step list" where
  "seven_by_six_chain = [Activate (0, 5), Activate (6, 3), Activate (2, 2), Activate (4, 3), 
    Activate (3, 1), Activate (1, 4), Mark_Zero (0, 5) (1, 0) (0, 5), Mark_Zero (0, 5) (1, 1) (0, 5), 
    Mark_Zero (0, 5) (1, 2) (0, 5), Mark_Zero (0, 5) (1, 3) (0, 5), Mark_Zero (0, 5) (1, 4) (0, 5), Mark_Zero (0, 5) (2, 0) (0, 5), 
    Mark_Zero (0, 5) (2, 1) (0, 5), Mark_Zero (0, 5) (2, 2) (0, 5), Mark_Zero (0, 5) (2, 3) (0, 5), Mark_Zero (0, 5) (2, 4) (0, 5), 
    Mark_Zero (0, 5) (3, 0) (0, 5), Mark_Zero (0, 5) (3, 2) (0, 5), Mark_Zero (0, 5) (3, 3) (0, 5), Mark_Zero (0, 5) (3, 4) (0, 5), 
    Mark_Zero (0, 5) (4, 0) (0, 5), Mark_Zero (0, 5) (4, 1) (0, 5), Mark_Zero (0, 5) (4, 2) (0, 5), Mark_Zero (0, 5) (4, 3) (0, 5), 
    Mark_Zero (0, 5) (4, 4) (0, 5), Mark_Zero (0, 5) (5, 0) (0, 5), Mark_Zero (0, 5) (5, 1) (0, 5), Mark_Zero (0, 5) (5, 2) (0, 5), 
    Mark_Zero (0, 5) (5, 3) (0, 5), Mark_Zero (0, 5) (5, 4) (0, 5), Mark_Zero (0, 5) (6, 0) (0, 5), Mark_Zero (0, 5) (6, 1) (0, 5), 
    Mark_Zero (0, 5) (6, 2) (0, 5), Mark_Zero (0, 5) (6, 3) (0, 5), Mark_Zero (0, 5) (6, 4) (0, 5), Mark_Zero (6, 3) (0, 0) (6, 3), 
    Mark_Zero (6, 3) (1, 0) (6, 3), Mark_Zero (6, 3) (2, 0) (6, 3), Mark_Zero (6, 3) (3, 0) (6, 3), Mark_Zero (6, 3) (5, 0) (6, 3), 
    Mark_Zero (2, 2) (0, 0) (2, 2), Mark_Zero (2, 2) (0, 1) (2, 2), Mark_Zero (2, 2) (0, 3) (2, 2), Mark_Zero (2, 2) (0, 4) (2, 2), 
    Mark_Zero (2, 2) (1, 0) (2, 2), Mark_Zero (2, 2) (1, 1) (2, 2), Mark_Zero (2, 2) (1, 3) (2, 2), Mark_Zero (2, 2) (1, 4) (2, 2), 
    Mark_Zero (2, 2) (1, 5) (2, 2), Mark_Zero (2, 2) (3, 0) (2, 2), Mark_Zero (2, 2) (3, 1) (2, 2), Mark_Zero (2, 2) (3, 3) (2, 2), 
    Mark_Zero (2, 2) (3, 4) (2, 2), Mark_Zero (2, 2) (3, 5) (2, 2), Mark_Zero (2, 2) (4, 0) (2, 2), Mark_Zero (2, 2) (4, 1) (2, 2), 
    Mark_Zero (2, 2) (4, 3) (2, 2), Mark_Zero (2, 2) (4, 4) (2, 2), Mark_Zero (2, 2) (4, 5) (2, 2), Mark_Zero (2, 2) (5, 1) (2, 2), 
    Mark_Zero (2, 2) (5, 3) (2, 2), Mark_Zero (2, 2) (5, 4) (2, 2), Mark_Zero (2, 2) (5, 5) (2, 2), Mark_Zero (2, 2) (6, 0) (2, 2), 
    Mark_Zero (2, 2) (6, 1) (2, 2), Mark_Zero (2, 2) (6, 3) (2, 2), Mark_Zero (2, 2) (6, 4) (2, 2), Mark_Zero (2, 2) (6, 5) (2, 2), 
    Mark_Zero (4, 3) (0, 0) (4, 3), Mark_Zero (4, 3) (0, 1) (4, 3), Mark_Zero (4, 3) (0, 2) (4, 3), Mark_Zero (4, 3) (0, 4) (4, 3), 
    Mark_Zero (4, 3) (1, 0) (4, 3), Mark_Zero (4, 3) (1, 1) (4, 3), Mark_Zero (4, 3) (1, 2) (4, 3), Mark_Zero (4, 3) (1, 4) (4, 3), 
    Mark_Zero (4, 3) (1, 5) (4, 3), Mark_Zero (4, 3) (2, 0) (4, 3), Mark_Zero (4, 3) (2, 1) (4, 3), Mark_Zero (4, 3) (2, 4) (4, 3), 
    Mark_Zero (4, 3) (2, 5) (4, 3), Mark_Zero (4, 3) (3, 0) (4, 3), Mark_Zero (4, 3) (3, 1) (4, 3), Mark_Zero (4, 3) (3, 2) (4, 3), 
    Mark_Zero (4, 3) (3, 4) (4, 3), Mark_Zero (4, 3) (3, 5) (4, 3), Mark_Zero (4, 3) (5, 0) (4, 3), Mark_Zero (4, 3) (5, 1) (4, 3), 
    Mark_Zero (4, 3) (5, 2) (4, 3), Mark_Zero (4, 3) (5, 4) (4, 3), Mark_Zero (4, 3) (5, 5) (4, 3), Mark_Zero (4, 3) (6, 1) (4, 3), 
    Mark_Zero (4, 3) (6, 2) (4, 3), Mark_Zero (4, 3) (6, 4) (4, 3), Mark_Zero (4, 3) (6, 5) (4, 3), Mark_Zero (3, 1) (0, 0) (3, 1), 
    Mark_Zero (3, 1) (0, 2) (3, 1), Mark_Zero (3, 1) (0, 3) (3, 1), Mark_Zero (3, 1) (0, 4) (3, 1), Mark_Zero (3, 1) (1, 0) (3, 1), 
    Mark_Zero (3, 1) (1, 2) (3, 1), Mark_Zero (3, 1) (1, 3) (3, 1), Mark_Zero (3, 1) (1, 4) (3, 1), Mark_Zero (3, 1) (1, 5) (3, 1), 
    Mark_Zero (3, 1) (2, 0) (3, 1), Mark_Zero (3, 1) (2, 3) (3, 1), Mark_Zero (3, 1) (2, 4) (3, 1), Mark_Zero (3, 1) (2, 5) (3, 1), 
    Mark_Zero (3, 1) (4, 0) (3, 1), Mark_Zero (3, 1) (4, 2) (3, 1), Mark_Zero (3, 1) (4, 4) (3, 1), Mark_Zero (3, 1) (4, 5) (3, 1), 
    Mark_Zero (3, 1) (5, 0) (3, 1), Mark_Zero (3, 1) (5, 2) (3, 1), Mark_Zero (3, 1) (5, 3) (3, 1), Mark_Zero (3, 1) (5, 4) (3, 1), 
    Mark_Zero (3, 1) (5, 5) (3, 1), Mark_Zero (3, 1) (6, 0) (3, 1), Mark_Zero (3, 1) (6, 2) (3, 1), Mark_Zero (3, 1) (6, 3) (3, 1), 
    Mark_Zero (3, 1) (6, 4) (3, 1), Mark_Zero (3, 1) (6, 5) (3, 1), Mark_Zero (1, 4) (0, 0) (1, 4), Mark_Zero (1, 4) (0, 1) (1, 4), 
    Mark_Zero (1, 4) (0, 2) (1, 4), Mark_Zero (1, 4) (0, 3) (1, 4), Mark_Zero (1, 4) (2, 0) (1, 4), Mark_Zero (1, 4) (2, 1) (1, 4), 
    Mark_Zero (1, 4) (2, 3) (1, 4), Mark_Zero (1, 4) (2, 5) (1, 4), Mark_Zero (1, 4) (3, 0) (1, 4), Mark_Zero (1, 4) (3, 2) (1, 4), 
    Mark_Zero (1, 4) (3, 3) (1, 4), Mark_Zero (1, 4) (3, 5) (1, 4), Mark_Zero (1, 4) (4, 0) (1, 4), Mark_Zero (1, 4) (4, 1) (1, 4), 
    Mark_Zero (1, 4) (4, 2) (1, 4), Mark_Zero (1, 4) (4, 5) (1, 4), Mark_Zero (1, 4) (5, 0) (1, 4), Mark_Zero (1, 4) (5, 1) (1, 4), 
    Mark_Zero (1, 4) (5, 2) (1, 4), Mark_Zero (1, 4) (5, 3) (1, 4), Mark_Zero (1, 4) (5, 5) (1, 4), Mark_Zero (1, 4) (6, 0) (1, 4), 
    Mark_Zero (1, 4) (6, 1) (1, 4), Mark_Zero (1, 4) (6, 2) (1, 4), Mark_Zero (1, 4) (6, 5) (1, 4), Activate (3, 5), 
    Activate (4, 2), Mark_Zero (6, 0) (4, 1) (6, 3), Mark_Zero (6, 0) (4, 2) (6, 3), Mark_Zero (6, 0) (4, 4) (6, 3), 
    Mark_Zero (6, 0) (4, 5) (6, 3), Mark_Zero (1, 1) (0, 0) (3, 5), Mark_Zero (1, 1) (0, 2) (3, 5), Mark_Zero (1, 1) (0, 3) (3, 5), 
    Mark_Zero (3, 5) (1, 0) (3, 5), Mark_Zero (3, 5) (1, 2) (3, 5), Mark_Zero (3, 5) (1, 3) (3, 5), Mark_Zero (0, 4) (2, 1) (3, 5), 
    Mark_Zero (3, 5) (2, 4) (3, 5), Mark_Zero (1, 1) (2, 5) (3, 5), Mark_Zero (0, 4) (3, 0) (3, 5), Mark_Zero (0, 4) (3, 2) (3, 5), 
    Mark_Zero (0, 4) (3, 3) (3, 5), Mark_Zero (0, 4) (4, 1) (3, 5), Mark_Zero (3, 5) (4, 4) (3, 5), Mark_Zero (1, 1) (4, 5) (3, 5), 
    Mark_Zero (0, 4) (5, 1) (3, 5), Mark_Zero (3, 5) (5, 4) (3, 5), Mark_Zero (1, 1) (5, 5) (3, 5), Mark_Zero (0, 4) (6, 1) (3, 5), 
    Mark_Zero (3, 5) (6, 4) (3, 5), Mark_Zero (1, 1) (6, 5) (3, 5), Mark_Zero (3, 3) (0, 2) (4, 2), Mark_Zero (2, 1) (0, 3) (4, 2), 
    Mark_Zero (3, 3) (1, 2) (4, 2), Mark_Zero (2, 1) (1, 3) (4, 2), Mark_Zero (3, 3) (2, 0) (4, 2), Mark_Zero (3, 3) (2, 4) (4, 2), 
    Mark_Zero (3, 3) (2, 5) (4, 2), Mark_Zero (4, 2) (3, 0) (4, 2), Mark_Zero (4, 2) (3, 4) (4, 2), Mark_Zero (4, 2) (3, 5) (4, 2), 
    Mark_Zero (2, 1) (4, 0) (4, 2), Mark_Zero (2, 1) (4, 4) (4, 2), Mark_Zero (2, 1) (4, 5) (4, 2), Mark_Zero (3, 3) (5, 2) (4, 2), 
    Mark_Zero (2, 1) (5, 3) (4, 2), Mark_Zero (3, 3) (6, 2) (4, 2), Mark_Zero (2, 1) (6, 3) (4, 2), Activate (6, 4), 
    Mark_Zero (6, 0) (2, 1) (6, 3), Mark_Zero (6, 0) (3, 2) (6, 3), Mark_Zero (0, 4) (2, 3) (3, 5), Mark_Zero (4, 2) (0, 1) (4, 2), 
    Mark_Zero (4, 2) (0, 4) (4, 2), Mark_Zero (4, 2) (1, 1) (4, 2), Mark_Zero (4, 2) (5, 1) (4, 2), Mark_Zero (4, 2) (6, 1) (4, 2), 
    Mark_Zero (6, 4) (0, 0) (6, 4), Mark_Zero (4, 0) (0, 1) (6, 4), Mark_Zero (4, 0) (0, 4) (6, 4), Mark_Zero (4, 0) (1, 1) (6, 4), 
    Mark_Zero (4, 0) (1, 2) (6, 4), Mark_Zero (4, 0) (1, 5) (6, 4), Mark_Zero (6, 4) (2, 0) (6, 4), Mark_Zero (4, 0) (2, 4) (6, 4), 
    Mark_Zero (6, 4) (3, 0) (6, 4), Mark_Zero (4, 0) (3, 4) (6, 4), Mark_Zero (4, 0) (3, 5) (6, 4), Mark_Zero (6, 4) (4, 1) (6, 4), 
    Mark_Zero (6, 4) (4, 2) (6, 4), Mark_Zero (6, 4) (4, 5) (6, 4), Mark_Zero (6, 4) (5, 0) (6, 4), Mark_Zero (4, 0) (5, 4) (6, 4), 
    Mark_Zero (1, 0) (6, 1) (6, 4), Mark_Zero (1, 0) (6, 2) (6, 4), Mark_Zero (1, 0) (6, 5) (6, 4), Activate (5, 0), 
    Mark_Zero (6, 3) (0, 4) (6, 3), Mark_Zero (6, 3) (1, 1) (6, 3), Mark_Zero (6, 3) (1, 2) (6, 3), Mark_Zero (6, 3) (1, 5) (6, 3), 
    Mark_Zero (6, 3) (2, 4) (6, 3), Mark_Zero (6, 3) (3, 4) (6, 3), Mark_Zero (6, 3) (5, 4) (6, 3), Mark_Zero (3, 5) (6, 3) (3, 5), 
    Mark_Zero (1, 0) (0, 3) (6, 4), Mark_Zero (1, 0) (2, 3) (6, 4), Mark_Zero (1, 0) (3, 3) (6, 4), Mark_Zero (1, 0) (5, 3) (6, 4), 
    Mark_Zero (5, 0) (0, 1) (5, 0), Mark_Zero (5, 0) (0, 2) (5, 0), Mark_Zero (5, 0) (0, 3) (5, 0), Mark_Zero (5, 0) (0, 4) (5, 0), 
    Mark_Zero (5, 0) (1, 1) (5, 0), Mark_Zero (5, 0) (1, 2) (5, 0), Mark_Zero (5, 0) (1, 5) (5, 0), Mark_Zero (5, 0) (2, 1) (5, 0), 
    Mark_Zero (5, 0) (2, 3) (5, 0), Mark_Zero (5, 0) (2, 4) (5, 0), Mark_Zero (5, 0) (3, 2) (5, 0), Mark_Zero (5, 0) (3, 3) (5, 0), 
    Mark_Zero (5, 0) (3, 4) (5, 0), Mark_Zero (5, 0) (3, 5) (5, 0), Mark_Zero (5, 0) (4, 1) (5, 0), Mark_Zero (5, 0) (4, 2) (5, 0), 
    Mark_Zero (5, 0) (4, 5) (5, 0), Mark_Zero (4, 4) (5, 1) (5, 0), Mark_Zero (4, 4) (5, 2) (5, 0), Mark_Zero (4, 4) (5, 5) (5, 0), 
    Mark_Zero (5, 0) (6, 1) (5, 0), Mark_Zero (5, 0) (6, 2) (5, 0), Mark_Zero (5, 0) (6, 5) (5, 0), Activate (5, 2), 
    Mark_Zero (6, 3) (5, 1) (6, 3), Mark_Zero (6, 3) (5, 2) (6, 3), Mark_Zero (6, 3) (5, 5) (6, 3), Mark_Zero (6, 4) (5, 1) (6, 4), 
    Mark_Zero (6, 4) (5, 2) (6, 4), Mark_Zero (6, 4) (5, 5) (6, 4), Mark_Zero (5, 2) (0, 1) (5, 2), Mark_Zero (5, 2) (0, 3) (5, 2), 
    Mark_Zero (5, 2) (0, 4) (5, 2), Mark_Zero (2, 5) (1, 0) (5, 2), Mark_Zero (5, 2) (1, 1) (5, 2), Mark_Zero (0, 0) (1, 2) (5, 2), 
    Mark_Zero (5, 2) (1, 5) (5, 2), Mark_Zero (0, 0) (2, 1) (5, 2), Mark_Zero (0, 0) (2, 3) (5, 2), Mark_Zero (0, 0) (2, 4) (5, 2), 
    Mark_Zero (2, 5) (3, 0) (5, 2), Mark_Zero (0, 0) (3, 2) (5, 2), Mark_Zero (0, 0) (3, 3) (5, 2), Mark_Zero (5, 2) (3, 4) (5, 2), 
    Mark_Zero (5, 2) (3, 5) (5, 2), Mark_Zero (2, 5) (4, 0) (5, 2), Mark_Zero (0, 0) (4, 2) (5, 2), Mark_Zero (2, 5) (4, 4) (5, 2), 
    Mark_Zero (5, 2) (4, 5) (5, 2), Mark_Zero (2, 5) (5, 0) (5, 2), Mark_Zero (2, 5) (5, 1) (5, 2), Mark_Zero (2, 5) (5, 3) (5, 2), 
    Mark_Zero (2, 5) (5, 4) (5, 2), Mark_Zero (4, 1) (5, 5) (5, 2), Mark_Zero (2, 5) (6, 0) (5, 2), Mark_Zero (0, 0) (6, 2) (5, 2), 
    Mark_Zero (2, 5) (6, 3) (5, 2), Activate (6, 5), Mark_Zero (6, 3) (0, 2) (6, 3), Mark_Zero (1, 1) (2, 0) (3, 5), 
    Mark_Zero (3, 2) (1, 0) (4, 2), Mark_Zero (3, 3) (5, 5) (4, 2), Mark_Zero (6, 4) (0, 2) (6, 4), Mark_Zero (6, 4) (2, 1) (6, 4), 
    Mark_Zero (6, 4) (3, 2) (6, 4), Mark_Zero (1, 3) (0, 2) (6, 5), Mark_Zero (5, 4) (0, 3) (6, 5), Mark_Zero (6, 5) (1, 2) (6, 5), 
    Mark_Zero (5, 4) (2, 3) (6, 5), Mark_Zero (1, 3) (2, 5) (6, 5), Mark_Zero (6, 5) (3, 2) (6, 5), Mark_Zero (5, 4) (3, 3) (6, 5), 
    Mark_Zero (2, 0) (3, 4) (6, 5), Mark_Zero (6, 5) (4, 1) (6, 5), Mark_Zero (6, 5) (4, 2) (6, 5), Mark_Zero (0, 1) (5, 3) (6, 5), 
    Mark_Zero (1, 3) (5, 5) (6, 5), Mark_Zero (0, 1) (6, 0) (6, 5), Mark_Zero (0, 1) (6, 2) (6, 5), Mark_Zero (0, 1) (6, 3) (6, 5), 
    Mark_Zero (1, 1) (5, 3) (3, 5), Mark_Zero (1, 1) (6, 2) (3, 5), Mark_Zero (4, 2) (1, 5) (4, 2), Mark_Zero (2, 1) (5, 4) (4, 2), 
    Mark_Zero (2, 1) (6, 5) (4, 2), Mark_Zero (5, 2) (1, 3) (5, 2), Mark_Zero (5, 2) (6, 1) (5, 2), Mark_Zero (5, 2) (6, 5) (5, 2), 
    Mark_Zero (6, 5) (5, 1) (6, 5)]"

lemma seven_by_six_chain_ok: "chain_check 7 6 seven_by_six_table seven_by_six_chain"
  by (rule chain_check_table_sound) code_simp

lemma seven_by_six_basis_table: "basis_cells 7 6 seven_by_six_table = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 3), 
    (1, 5), (2, 0), (2, 1), (2, 3), (2, 4), (2, 5), (3, 0), (3, 2), (3, 3), 
    (3, 4), (4, 0), (4, 1), (4, 4), (4, 5), (5, 1), (5, 3), (5, 4), (5, 5), 
    (6, 0), (6, 1), (6, 2)]"
  by code_simp

lemma seven_by_six_table_wf: "wf_display 7 6 seven_by_six_table"
  by code_simp

lemma seven_by_six_table_distinct: "distinct (map fst seven_by_six_table)"
  by code_simp

lemma seven_by_six_form_table:
  "display_form 7 6 seven_by_six_table x y =
    (x 0 * y 0 + x 5 * y 2)\<^sup>2 + (x 0 * y 1 + x 6 * y 5)\<^sup>2 + (x 0 * y 2)\<^sup>2 + 
    (x 0 * y 3)\<^sup>2 + (x 0 * y 4 + x 3 * y 5)\<^sup>2 + (x 1 * y 0 + x 6 * y 4)\<^sup>2 + 
    (x 1 * y 1 + x 3 * y 5)\<^sup>2 + (x 1 * y 2)\<^sup>2 + (x 1 * y 3 + x 6 * y 5)\<^sup>2 + 
    (x 1 * y 5)\<^sup>2 + (x 2 * y 0 + x 6 * y 5)\<^sup>2 + (x 2 * y 1 + x 4 * y 2)\<^sup>2 + 
    (x 2 * y 3 + x 4 * y 2)\<^sup>2 + (x 2 * y 4)\<^sup>2 + (x 2 * y 5 + x 5 * y 2)\<^sup>2 + 
    (x 3 * y 0)\<^sup>2 + (x 3 * y 2 + x 4 * y 2)\<^sup>2 + (x 3 * y 3 + x 4 * y 2)\<^sup>2 + 
    (x 3 * y 4)\<^sup>2 + (x 4 * y 0 + x 6 * y 4)\<^sup>2 + (x 4 * y 1 + x 5 * y 2)\<^sup>2 + 
    (x 4 * y 4 + x 5 * y 0)\<^sup>2 + (x 4 * y 5)\<^sup>2 + (x 5 * y 1)\<^sup>2 + 
    (x 5 * y 3)\<^sup>2 + (x 5 * y 4 + x 6 * y 5)\<^sup>2 + (x 5 * y 5)\<^sup>2 + 
    (x 6 * y 0 + x 6 * y 3)\<^sup>2 + (x 6 * y 1)\<^sup>2 + (x 6 * y 2)\<^sup>2"
  unfolding display_form_list[OF seven_by_six_table_wf seven_by_six_table_distinct] seven_by_six_basis_table
  by (simp add: centres_of_def seven_by_six_table_def add.assoc)

theorem seven_by_six_needs_30_squares:
  fixes b :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> real"
  assumes "\<And>x y. (\<Sum>k<r. (\<Sum>i<7. \<Sum>j<6. b k (i, j) * x i * y j)\<^sup>2) =
    (x 0 * y 0 + x 5 * y 2)\<^sup>2 + (x 0 * y 1 + x 6 * y 5)\<^sup>2 + (x 0 * y 2)\<^sup>2 + 
    (x 0 * y 3)\<^sup>2 + (x 0 * y 4 + x 3 * y 5)\<^sup>2 + (x 1 * y 0 + x 6 * y 4)\<^sup>2 + 
    (x 1 * y 1 + x 3 * y 5)\<^sup>2 + (x 1 * y 2)\<^sup>2 + (x 1 * y 3 + x 6 * y 5)\<^sup>2 + 
    (x 1 * y 5)\<^sup>2 + (x 2 * y 0 + x 6 * y 5)\<^sup>2 + (x 2 * y 1 + x 4 * y 2)\<^sup>2 + 
    (x 2 * y 3 + x 4 * y 2)\<^sup>2 + (x 2 * y 4)\<^sup>2 + (x 2 * y 5 + x 5 * y 2)\<^sup>2 + 
    (x 3 * y 0)\<^sup>2 + (x 3 * y 2 + x 4 * y 2)\<^sup>2 + (x 3 * y 3 + x 4 * y 2)\<^sup>2 + 
    (x 3 * y 4)\<^sup>2 + (x 4 * y 0 + x 6 * y 4)\<^sup>2 + (x 4 * y 1 + x 5 * y 2)\<^sup>2 + 
    (x 4 * y 4 + x 5 * y 0)\<^sup>2 + (x 4 * y 5)\<^sup>2 + (x 5 * y 1)\<^sup>2 + 
    (x 5 * y 3)\<^sup>2 + (x 5 * y 4 + x 6 * y 5)\<^sup>2 + (x 5 * y 5)\<^sup>2 + 
    (x 6 * y 0 + x 6 * y 3)\<^sup>2 + (x 6 * y 1)\<^sup>2 + (x 6 * y 2)\<^sup>2"
  shows "30 \<le> r"
proof -
  have "length (basis_cells 7 6 seven_by_six_table) \<le> r"
    by (rule chain_lower_bound[OF seven_by_six_chain_ok]) (rule trans[OF assms seven_by_six_form_table[symmetric]])
  then show ?thesis
    by (simp add: seven_by_six_basis_table)
qed

end
