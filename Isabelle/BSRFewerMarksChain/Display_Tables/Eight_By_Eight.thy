(*  Title:      Eight_By_Eight.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: a form on the 8 x 8 grid that is not a sum of fewer than 45 squares.
*)

section \<open>A biquadratic form on the $8 \times 8$ grid that needs 45 squares\<close>

theory Eight_By_Eight
  imports Display_Chain_Fast
begin

text \<open>This theory is generated from a display found by a computer search. The proof is the chain, which the
simplifier checks inside the logic.\<close>

definition eight_by_eight_table :: display where
  "eight_by_eight_table = [((6, 6), []), ((6, 2), [(1, 5), (1, 7)]), ((2, 7), []), 
    ((5, 1), [(0, 0), (3, 3)]), ((0, 1), []), ((6, 4), [(4, 6)]), 
    ((5, 5), [(3, 7)]), ((4, 0), []), ((4, 5), [(2, 0), (2, 6), (3, 6)]), 
    ((7, 3), []), ((7, 6), [(4, 1), (5, 3)]), ((7, 5), [(1, 6), (4, 3), (5, 2)]), 
    ((3, 4), []), ((7, 7), [(1, 3), (2, 2)]), ((1, 2), []), 
    ((1, 0), [(0, 2), (0, 5)]), ((6, 1), [(0, 6), (0, 7), (3, 0)]), ((7, 4), [(0, 3), (3, 1)]), 
    ((5, 7), [(2, 4), (2, 5)])]"

definition eight_by_eight_chain :: "chain_step list" where
  "eight_by_eight_chain = [Activate (6, 6), Activate (2, 7), Activate (0, 1), Activate (4, 0), 
    Activate (7, 3), Activate (3, 4), Activate (1, 2), Mark_Zero (6, 6) (0, 0) (6, 6), 
    Mark_Zero (6, 6) (0, 1) (6, 6), Mark_Zero (6, 6) (0, 2) (6, 6), Mark_Zero (6, 6) (0, 3) (6, 6), Mark_Zero (6, 6) (0, 4) (6, 6), 
    Mark_Zero (6, 6) (0, 5) (6, 6), Mark_Zero (6, 6) (0, 7) (6, 6), Mark_Zero (6, 6) (1, 0) (6, 6), Mark_Zero (6, 6) (1, 1) (6, 6), 
    Mark_Zero (6, 6) (1, 2) (6, 6), Mark_Zero (6, 6) (1, 3) (6, 6), Mark_Zero (6, 6) (1, 5) (6, 6), Mark_Zero (6, 6) (1, 7) (6, 6), 
    Mark_Zero (6, 6) (2, 0) (6, 6), Mark_Zero (6, 6) (2, 1) (6, 6), Mark_Zero (6, 6) (2, 2) (6, 6), Mark_Zero (6, 6) (2, 3) (6, 6), 
    Mark_Zero (6, 6) (2, 5) (6, 6), Mark_Zero (6, 6) (2, 7) (6, 6), Mark_Zero (6, 6) (3, 0) (6, 6), Mark_Zero (6, 6) (3, 1) (6, 6), 
    Mark_Zero (6, 6) (3, 2) (6, 6), Mark_Zero (6, 6) (3, 3) (6, 6), Mark_Zero (6, 6) (3, 5) (6, 6), Mark_Zero (6, 6) (3, 7) (6, 6), 
    Mark_Zero (6, 6) (4, 0) (6, 6), Mark_Zero (6, 6) (4, 1) (6, 6), Mark_Zero (6, 6) (4, 2) (6, 6), Mark_Zero (6, 6) (4, 3) (6, 6), 
    Mark_Zero (6, 6) (4, 4) (6, 6), Mark_Zero (6, 6) (4, 5) (6, 6), Mark_Zero (6, 6) (4, 7) (6, 6), Mark_Zero (6, 6) (5, 0) (6, 6), 
    Mark_Zero (6, 6) (5, 1) (6, 6), Mark_Zero (6, 6) (5, 2) (6, 6), Mark_Zero (6, 6) (5, 3) (6, 6), Mark_Zero (6, 6) (5, 5) (6, 6), 
    Mark_Zero (6, 6) (5, 7) (6, 6), Mark_Zero (6, 6) (7, 0) (6, 6), Mark_Zero (6, 6) (7, 1) (6, 6), Mark_Zero (6, 6) (7, 2) (6, 6), 
    Mark_Zero (6, 6) (7, 3) (6, 6), Mark_Zero (6, 6) (7, 4) (6, 6), Mark_Zero (6, 6) (7, 5) (6, 6), Mark_Zero (6, 6) (7, 7) (6, 6), 
    Mark_Zero (2, 7) (0, 0) (2, 7), Mark_Zero (2, 7) (0, 1) (2, 7), Mark_Zero (2, 7) (0, 2) (2, 7), Mark_Zero (2, 7) (0, 3) (2, 7), 
    Mark_Zero (2, 7) (0, 4) (2, 7), Mark_Zero (2, 7) (0, 5) (2, 7), Mark_Zero (2, 7) (0, 6) (2, 7), Mark_Zero (2, 7) (1, 0) (2, 7), 
    Mark_Zero (2, 7) (1, 1) (2, 7), Mark_Zero (2, 7) (1, 2) (2, 7), Mark_Zero (2, 7) (1, 3) (2, 7), Mark_Zero (2, 7) (1, 4) (2, 7), 
    Mark_Zero (2, 7) (1, 5) (2, 7), Mark_Zero (2, 7) (1, 6) (2, 7), Mark_Zero (2, 7) (3, 0) (2, 7), Mark_Zero (2, 7) (3, 1) (2, 7), 
    Mark_Zero (2, 7) (3, 2) (2, 7), Mark_Zero (2, 7) (3, 3) (2, 7), Mark_Zero (2, 7) (3, 4) (2, 7), Mark_Zero (2, 7) (3, 5) (2, 7), 
    Mark_Zero (2, 7) (3, 6) (2, 7), Mark_Zero (2, 7) (4, 0) (2, 7), Mark_Zero (2, 7) (4, 1) (2, 7), Mark_Zero (2, 7) (4, 2) (2, 7), 
    Mark_Zero (2, 7) (4, 3) (2, 7), Mark_Zero (2, 7) (4, 4) (2, 7), Mark_Zero (2, 7) (4, 5) (2, 7), Mark_Zero (2, 7) (4, 6) (2, 7), 
    Mark_Zero (2, 7) (5, 2) (2, 7), Mark_Zero (2, 7) (5, 4) (2, 7), Mark_Zero (2, 7) (5, 5) (2, 7), Mark_Zero (2, 7) (6, 0) (2, 7), 
    Mark_Zero (2, 7) (6, 1) (2, 7), Mark_Zero (2, 7) (6, 2) (2, 7), Mark_Zero (2, 7) (6, 3) (2, 7), Mark_Zero (2, 7) (6, 4) (2, 7), 
    Mark_Zero (2, 7) (6, 5) (2, 7), Mark_Zero (2, 7) (7, 0) (2, 7), Mark_Zero (2, 7) (7, 1) (2, 7), Mark_Zero (2, 7) (7, 2) (2, 7), 
    Mark_Zero (2, 7) (7, 4) (2, 7), Mark_Zero (2, 7) (7, 5) (2, 7), Mark_Zero (2, 7) (7, 6) (2, 7), Mark_Zero (0, 1) (1, 0) (0, 1), 
    Mark_Zero (0, 1) (1, 2) (0, 1), Mark_Zero (0, 1) (1, 3) (0, 1), Mark_Zero (0, 1) (1, 4) (0, 1), Mark_Zero (0, 1) (1, 5) (0, 1), 
    Mark_Zero (0, 1) (1, 6) (0, 1), Mark_Zero (0, 1) (1, 7) (0, 1), Mark_Zero (0, 1) (2, 0) (0, 1), Mark_Zero (0, 1) (2, 2) (0, 1), 
    Mark_Zero (0, 1) (2, 3) (0, 1), Mark_Zero (0, 1) (2, 4) (0, 1), Mark_Zero (0, 1) (2, 5) (0, 1), Mark_Zero (0, 1) (2, 6) (0, 1), 
    Mark_Zero (0, 1) (3, 0) (0, 1), Mark_Zero (0, 1) (3, 2) (0, 1), Mark_Zero (0, 1) (3, 3) (0, 1), Mark_Zero (0, 1) (3, 4) (0, 1), 
    Mark_Zero (0, 1) (3, 5) (0, 1), Mark_Zero (0, 1) (3, 6) (0, 1), Mark_Zero (0, 1) (3, 7) (0, 1), Mark_Zero (0, 1) (4, 0) (0, 1), 
    Mark_Zero (0, 1) (4, 2) (0, 1), Mark_Zero (0, 1) (4, 3) (0, 1), Mark_Zero (0, 1) (4, 4) (0, 1), Mark_Zero (0, 1) (4, 5) (0, 1), 
    Mark_Zero (0, 1) (4, 6) (0, 1), Mark_Zero (0, 1) (4, 7) (0, 1), Mark_Zero (0, 1) (5, 0) (0, 1), Mark_Zero (0, 1) (5, 2) (0, 1), 
    Mark_Zero (0, 1) (5, 3) (0, 1), Mark_Zero (0, 1) (5, 5) (0, 1), Mark_Zero (0, 1) (6, 2) (0, 1), Mark_Zero (0, 1) (6, 3) (0, 1), 
    Mark_Zero (0, 1) (6, 5) (0, 1), Mark_Zero (0, 1) (6, 7) (0, 1), Mark_Zero (0, 1) (7, 0) (0, 1), Mark_Zero (0, 1) (7, 2) (0, 1), 
    Mark_Zero (0, 1) (7, 3) (0, 1), Mark_Zero (0, 1) (7, 4) (0, 1), Mark_Zero (0, 1) (7, 5) (0, 1), Mark_Zero (0, 1) (7, 6) (0, 1), 
    Mark_Zero (0, 1) (7, 7) (0, 1), Mark_Zero (4, 0) (0, 2) (4, 0), Mark_Zero (4, 0) (0, 3) (4, 0), Mark_Zero (4, 0) (0, 4) (4, 0), 
    Mark_Zero (4, 0) (0, 5) (4, 0), Mark_Zero (4, 0) (0, 6) (4, 0), Mark_Zero (4, 0) (0, 7) (4, 0), Mark_Zero (4, 0) (1, 2) (4, 0), 
    Mark_Zero (4, 0) (1, 4) (4, 0), Mark_Zero (4, 0) (1, 5) (4, 0), Mark_Zero (4, 0) (1, 6) (4, 0), Mark_Zero (4, 0) (1, 7) (4, 0), 
    Mark_Zero (4, 0) (2, 1) (4, 0), Mark_Zero (4, 0) (2, 2) (4, 0), Mark_Zero (4, 0) (2, 3) (4, 0), Mark_Zero (4, 0) (2, 4) (4, 0), 
    Mark_Zero (4, 0) (2, 5) (4, 0), Mark_Zero (4, 0) (2, 6) (4, 0), Mark_Zero (4, 0) (3, 1) (4, 0), Mark_Zero (4, 0) (3, 2) (4, 0), 
    Mark_Zero (4, 0) (3, 3) (4, 0), Mark_Zero (4, 0) (3, 4) (4, 0), Mark_Zero (4, 0) (3, 5) (4, 0), Mark_Zero (4, 0) (3, 6) (4, 0), 
    Mark_Zero (4, 0) (3, 7) (4, 0), Mark_Zero (4, 0) (5, 1) (4, 0), Mark_Zero (4, 0) (5, 2) (4, 0), Mark_Zero (4, 0) (5, 3) (4, 0), 
    Mark_Zero (4, 0) (5, 4) (4, 0), Mark_Zero (4, 0) (5, 5) (4, 0), Mark_Zero (4, 0) (5, 6) (4, 0), Mark_Zero (4, 0) (5, 7) (4, 0), 
    Mark_Zero (4, 0) (6, 1) (4, 0), Mark_Zero (4, 0) (6, 2) (4, 0), Mark_Zero (4, 0) (6, 3) (4, 0), Mark_Zero (4, 0) (6, 4) (4, 0), 
    Mark_Zero (4, 0) (6, 7) (4, 0), Mark_Zero (4, 0) (7, 1) (4, 0), Mark_Zero (4, 0) (7, 2) (4, 0), Mark_Zero (4, 0) (7, 3) (4, 0), 
    Mark_Zero (4, 0) (7, 4) (4, 0), Mark_Zero (4, 0) (7, 5) (4, 0), Mark_Zero (4, 0) (7, 6) (4, 0), Mark_Zero (4, 0) (7, 7) (4, 0), 
    Mark_Zero (7, 3) (0, 0) (7, 3), Mark_Zero (7, 3) (0, 2) (7, 3), Mark_Zero (7, 3) (0, 4) (7, 3), Mark_Zero (7, 3) (0, 5) (7, 3), 
    Mark_Zero (7, 3) (0, 6) (7, 3), Mark_Zero (7, 3) (0, 7) (7, 3), Mark_Zero (7, 3) (1, 0) (7, 3), Mark_Zero (7, 3) (1, 1) (7, 3), 
    Mark_Zero (7, 3) (1, 2) (7, 3), Mark_Zero (7, 3) (1, 4) (7, 3), Mark_Zero (7, 3) (1, 5) (7, 3), Mark_Zero (7, 3) (1, 6) (7, 3), 
    Mark_Zero (7, 3) (1, 7) (7, 3), Mark_Zero (7, 3) (2, 0) (7, 3), Mark_Zero (7, 3) (2, 1) (7, 3), Mark_Zero (7, 3) (2, 2) (7, 3), 
    Mark_Zero (7, 3) (2, 4) (7, 3), Mark_Zero (7, 3) (2, 6) (7, 3), Mark_Zero (7, 3) (3, 0) (7, 3), Mark_Zero (7, 3) (3, 1) (7, 3), 
    Mark_Zero (7, 3) (3, 2) (7, 3), Mark_Zero (7, 3) (3, 5) (7, 3), Mark_Zero (7, 3) (3, 7) (7, 3), Mark_Zero (7, 3) (4, 1) (7, 3), 
    Mark_Zero (7, 3) (4, 2) (7, 3), Mark_Zero (7, 3) (4, 4) (7, 3), Mark_Zero (7, 3) (4, 5) (7, 3), Mark_Zero (7, 3) (4, 6) (7, 3), 
    Mark_Zero (7, 3) (4, 7) (7, 3), Mark_Zero (7, 3) (5, 0) (7, 3), Mark_Zero (7, 3) (5, 1) (7, 3), Mark_Zero (7, 3) (5, 2) (7, 3), 
    Mark_Zero (7, 3) (5, 4) (7, 3), Mark_Zero (7, 3) (5, 5) (7, 3), Mark_Zero (7, 3) (5, 6) (7, 3), Mark_Zero (7, 3) (5, 7) (7, 3), 
    Mark_Zero (7, 3) (6, 0) (7, 3), Mark_Zero (7, 3) (6, 1) (7, 3), Mark_Zero (7, 3) (6, 2) (7, 3), Mark_Zero (7, 3) (6, 4) (7, 3), 
    Mark_Zero (7, 3) (6, 7) (7, 3), Mark_Zero (3, 4) (0, 0) (3, 4), Mark_Zero (3, 4) (0, 2) (3, 4), Mark_Zero (3, 4) (0, 3) (3, 4), 
    Mark_Zero (3, 4) (0, 5) (3, 4), Mark_Zero (3, 4) (0, 6) (3, 4), Mark_Zero (3, 4) (0, 7) (3, 4), Mark_Zero (3, 4) (1, 0) (3, 4), 
    Mark_Zero (3, 4) (1, 1) (3, 4), Mark_Zero (3, 4) (1, 2) (3, 4), Mark_Zero (3, 4) (1, 3) (3, 4), Mark_Zero (3, 4) (1, 5) (3, 4), 
    Mark_Zero (3, 4) (1, 6) (3, 4), Mark_Zero (3, 4) (1, 7) (3, 4), Mark_Zero (3, 4) (2, 0) (3, 4), Mark_Zero (3, 4) (2, 1) (3, 4), 
    Mark_Zero (3, 4) (2, 2) (3, 4), Mark_Zero (3, 4) (2, 3) (3, 4), Mark_Zero (3, 4) (2, 5) (3, 4), Mark_Zero (3, 4) (2, 6) (3, 4), 
    Mark_Zero (3, 4) (4, 1) (3, 4), Mark_Zero (3, 4) (4, 2) (3, 4), Mark_Zero (3, 4) (4, 3) (3, 4), Mark_Zero (3, 4) (4, 5) (3, 4), 
    Mark_Zero (3, 4) (4, 6) (3, 4), Mark_Zero (3, 4) (4, 7) (3, 4), Mark_Zero (3, 4) (5, 0) (3, 4), Mark_Zero (3, 4) (5, 1) (3, 4), 
    Mark_Zero (3, 4) (5, 2) (3, 4), Mark_Zero (3, 4) (5, 3) (3, 4), Mark_Zero (3, 4) (5, 5) (3, 4), Mark_Zero (3, 4) (5, 6) (3, 4), 
    Mark_Zero (3, 4) (5, 7) (3, 4), Mark_Zero (3, 4) (6, 0) (3, 4), Mark_Zero (3, 4) (6, 1) (3, 4), Mark_Zero (3, 4) (6, 2) (3, 4), 
    Mark_Zero (3, 4) (6, 3) (3, 4), Mark_Zero (3, 4) (6, 5) (3, 4), Mark_Zero (3, 4) (6, 7) (3, 4), Mark_Zero (3, 4) (7, 0) (3, 4), 
    Mark_Zero (3, 4) (7, 1) (3, 4), Mark_Zero (3, 4) (7, 2) (3, 4), Mark_Zero (3, 4) (7, 5) (3, 4), Mark_Zero (3, 4) (7, 6) (3, 4), 
    Mark_Zero (3, 4) (7, 7) (3, 4), Mark_Zero (1, 2) (0, 0) (1, 2), Mark_Zero (1, 2) (0, 3) (1, 2), Mark_Zero (1, 2) (0, 4) (1, 2), 
    Mark_Zero (1, 2) (0, 5) (1, 2), Mark_Zero (1, 2) (0, 6) (1, 2), Mark_Zero (1, 2) (0, 7) (1, 2), Mark_Zero (1, 2) (2, 0) (1, 2), 
    Mark_Zero (1, 2) (2, 1) (1, 2), Mark_Zero (1, 2) (2, 3) (1, 2), Mark_Zero (1, 2) (2, 4) (1, 2), Mark_Zero (1, 2) (2, 5) (1, 2), 
    Mark_Zero (1, 2) (2, 6) (1, 2), Mark_Zero (1, 2) (3, 0) (1, 2), Mark_Zero (1, 2) (3, 1) (1, 2), Mark_Zero (1, 2) (3, 3) (1, 2), 
    Mark_Zero (1, 2) (3, 5) (1, 2), Mark_Zero (1, 2) (3, 6) (1, 2), Mark_Zero (1, 2) (3, 7) (1, 2), Mark_Zero (1, 2) (4, 1) (1, 2), 
    Mark_Zero (1, 2) (4, 3) (1, 2), Mark_Zero (1, 2) (4, 4) (1, 2), Mark_Zero (1, 2) (4, 5) (1, 2), Mark_Zero (1, 2) (4, 6) (1, 2), 
    Mark_Zero (1, 2) (4, 7) (1, 2), Mark_Zero (1, 2) (5, 0) (1, 2), Mark_Zero (1, 2) (5, 1) (1, 2), Mark_Zero (1, 2) (5, 3) (1, 2), 
    Mark_Zero (1, 2) (5, 4) (1, 2), Mark_Zero (1, 2) (5, 5) (1, 2), Mark_Zero (1, 2) (5, 6) (1, 2), Mark_Zero (1, 2) (5, 7) (1, 2), 
    Mark_Zero (1, 2) (6, 0) (1, 2), Mark_Zero (1, 2) (6, 3) (1, 2), Mark_Zero (1, 2) (6, 5) (1, 2), Mark_Zero (1, 2) (6, 7) (1, 2), 
    Mark_Zero (1, 2) (7, 0) (1, 2), Mark_Zero (1, 2) (7, 1) (1, 2), Mark_Zero (1, 2) (7, 4) (1, 2), Mark_Zero (1, 2) (7, 5) (1, 2), 
    Mark_Zero (1, 2) (7, 6) (1, 2), Mark_Zero (1, 2) (7, 7) (1, 2), Activate (6, 2), Activate (6, 4), 
    Activate (7, 7), Activate (7, 4), Activate (5, 7), Mark_Zero (6, 2) (2, 5) (6, 2), 
    Mark_Zero (1, 5) (2, 6) (6, 2), Mark_Zero (1, 7) (6, 5) (6, 2), Mark_Zero (6, 4) (0, 0) (6, 4), Mark_Zero (4, 6) (0, 4) (6, 4), 
    Mark_Zero (6, 4) (1, 0) (6, 4), Mark_Zero (4, 6) (1, 4) (6, 4), Mark_Zero (6, 4) (2, 0) (6, 4), Mark_Zero (4, 6) (2, 4) (6, 4), 
    Mark_Zero (4, 6) (3, 1) (6, 4), Mark_Zero (4, 6) (3, 2) (6, 4), Mark_Zero (4, 6) (3, 3) (6, 4), Mark_Zero (4, 6) (3, 5) (6, 4), 
    Mark_Zero (4, 6) (3, 7) (6, 4), Mark_Zero (6, 4) (4, 1) (6, 4), Mark_Zero (6, 4) (4, 2) (6, 4), Mark_Zero (6, 4) (4, 3) (6, 4), 
    Mark_Zero (6, 4) (4, 5) (6, 4), Mark_Zero (6, 4) (4, 7) (6, 4), Mark_Zero (6, 4) (5, 0) (6, 4), Mark_Zero (4, 6) (5, 4) (6, 4), 
    Mark_Zero (6, 4) (7, 0) (6, 4), Mark_Zero (4, 6) (7, 4) (6, 4), Mark_Zero (7, 7) (0, 2) (7, 7), Mark_Zero (2, 2) (0, 3) (7, 7), 
    Mark_Zero (1, 3) (0, 7) (7, 7), Mark_Zero (7, 7) (1, 0) (7, 7), Mark_Zero (7, 7) (1, 1) (7, 7), Mark_Zero (7, 7) (1, 4) (7, 7), 
    Mark_Zero (7, 7) (1, 5) (7, 7), Mark_Zero (7, 7) (1, 6) (7, 7), Mark_Zero (1, 3) (2, 0) (7, 7), Mark_Zero (1, 3) (2, 1) (7, 7), 
    Mark_Zero (1, 3) (2, 4) (7, 7), Mark_Zero (1, 3) (2, 5) (7, 7), Mark_Zero (1, 3) (2, 6) (7, 7), Mark_Zero (7, 7) (3, 2) (7, 7), 
    Mark_Zero (2, 2) (3, 3) (7, 7), Mark_Zero (1, 3) (3, 7) (7, 7), Mark_Zero (7, 7) (4, 2) (7, 7), Mark_Zero (2, 2) (4, 3) (7, 7), 
    Mark_Zero (1, 3) (4, 7) (7, 7), Mark_Zero (2, 2) (5, 3) (7, 7), Mark_Zero (1, 3) (5, 7) (7, 7), Mark_Zero (7, 7) (6, 2) (7, 7), 
    Mark_Zero (2, 2) (6, 3) (7, 7), Mark_Zero (1, 3) (6, 7) (7, 7), Mark_Zero (2, 2) (7, 0) (7, 7), Mark_Zero (2, 2) (7, 1) (7, 7), 
    Mark_Zero (2, 2) (7, 4) (7, 7), Mark_Zero (2, 2) (7, 5) (7, 7), Mark_Zero (2, 2) (7, 6) (7, 7), Mark_Zero (7, 4) (0, 0) (7, 4), 
    Mark_Zero (7, 4) (0, 2) (7, 4), Mark_Zero (7, 4) (0, 5) (7, 4), Mark_Zero (7, 4) (0, 7) (7, 4), Mark_Zero (7, 4) (1, 1) (7, 4), 
    Mark_Zero (3, 1) (1, 3) (7, 4), Mark_Zero (0, 3) (1, 4) (7, 4), Mark_Zero (3, 1) (1, 7) (7, 4), Mark_Zero (7, 4) (2, 1) (7, 4), 
    Mark_Zero (3, 1) (2, 2) (7, 4), Mark_Zero (3, 1) (2, 3) (7, 4), Mark_Zero (0, 3) (2, 4) (7, 4), Mark_Zero (0, 3) (3, 0) (7, 4), 
    Mark_Zero (0, 3) (3, 2) (7, 4), Mark_Zero (0, 3) (3, 5) (7, 4), Mark_Zero (0, 3) (3, 6) (7, 4), Mark_Zero (0, 3) (3, 7) (7, 4), 
    Mark_Zero (7, 4) (4, 1) (7, 4), Mark_Zero (3, 1) (4, 3) (7, 4), Mark_Zero (0, 3) (4, 4) (7, 4), Mark_Zero (0, 3) (4, 6) (7, 4), 
    Mark_Zero (7, 4) (5, 1) (7, 4), Mark_Zero (3, 1) (5, 3) (7, 4), Mark_Zero (0, 3) (5, 4) (7, 4), Mark_Zero (7, 4) (6, 1) (7, 4), 
    Mark_Zero (3, 1) (6, 3) (7, 4), Mark_Zero (0, 3) (6, 4) (7, 4), Mark_Zero (3, 1) (7, 0) (7, 4), Mark_Zero (3, 1) (7, 2) (7, 4), 
    Mark_Zero (3, 1) (7, 5) (7, 4), Mark_Zero (3, 1) (7, 6) (7, 4), Mark_Zero (3, 1) (7, 7) (7, 4), Mark_Zero (5, 7) (3, 5) (5, 7), 
    Mark_Zero (2, 5) (5, 4) (5, 7), Activate (5, 1), Activate (5, 5), Mark_Zero (1, 5) (6, 3) (6, 2), 
    Mark_Zero (6, 2) (7, 5) (6, 2), Mark_Zero (1, 5) (7, 6) (6, 2), Mark_Zero (4, 6) (7, 1) (6, 4), Mark_Zero (2, 2) (0, 4) (7, 7), 
    Mark_Zero (7, 7) (6, 5) (7, 7), Mark_Zero (5, 1) (3, 0) (5, 1), Mark_Zero (5, 1) (4, 3) (5, 1), Mark_Zero (5, 1) (4, 4) (5, 1), 
    Mark_Zero (5, 1) (4, 6) (5, 1), Mark_Zero (3, 3) (5, 0) (5, 1), Mark_Zero (0, 0) (5, 3) (5, 1), Mark_Zero (0, 0) (5, 4) (5, 1), 
    Mark_Zero (5, 1) (6, 4) (5, 1), Mark_Zero (5, 1) (7, 0) (5, 1), Mark_Zero (5, 5) (0, 3) (5, 5), Mark_Zero (5, 5) (0, 4) (5, 5), 
    Mark_Zero (3, 7) (0, 5) (5, 5), Mark_Zero (5, 5) (0, 7) (5, 5), Mark_Zero (5, 5) (1, 1) (5, 5), Mark_Zero (5, 5) (1, 3) (5, 5), 
    Mark_Zero (5, 5) (1, 4) (5, 5), Mark_Zero (3, 7) (1, 5) (5, 5), Mark_Zero (5, 5) (1, 7) (5, 5), Mark_Zero (5, 5) (2, 0) (5, 5), 
    Mark_Zero (5, 5) (2, 1) (5, 5), Mark_Zero (5, 5) (2, 2) (5, 5), Mark_Zero (5, 5) (2, 3) (5, 5), Mark_Zero (5, 5) (2, 6) (5, 5), 
    Mark_Zero (5, 5) (3, 0) (5, 5), Mark_Zero (5, 5) (3, 1) (5, 5), Mark_Zero (5, 5) (3, 2) (5, 5), Mark_Zero (5, 5) (3, 3) (5, 5), 
    Mark_Zero (5, 5) (3, 6) (5, 5), Mark_Zero (3, 7) (4, 5) (5, 5), Mark_Zero (5, 5) (4, 6) (5, 5), Mark_Zero (5, 5) (4, 7) (5, 5), 
    Mark_Zero (3, 7) (5, 0) (5, 5), Mark_Zero (3, 7) (5, 1) (5, 5), Mark_Zero (3, 7) (5, 2) (5, 5), Mark_Zero (3, 7) (5, 3) (5, 5), 
    Mark_Zero (3, 7) (5, 6) (5, 5), Mark_Zero (5, 5) (6, 4) (5, 5), Mark_Zero (3, 7) (6, 5) (5, 5), Mark_Zero (5, 5) (6, 7) (5, 5), 
    Mark_Zero (5, 5) (7, 1) (5, 5), Mark_Zero (5, 5) (7, 2) (5, 5), Mark_Zero (5, 5) (7, 4) (5, 5), Mark_Zero (3, 7) (7, 5) (5, 5), 
    Mark_Zero (5, 5) (7, 7) (5, 5), Activate (7, 6), Mark_Zero (6, 2) (3, 5) (6, 2), Mark_Zero (6, 2) (3, 7) (6, 2), 
    Mark_Zero (6, 2) (5, 3) (6, 2), Mark_Zero (6, 2) (5, 5) (6, 2), Mark_Zero (6, 2) (5, 7) (6, 2), Mark_Zero (7, 4) (5, 0) (7, 4), 
    Mark_Zero (2, 4) (0, 5) (5, 7), Mark_Zero (2, 4) (1, 5) (5, 7), Mark_Zero (2, 5) (3, 0) (5, 7), Mark_Zero (2, 5) (3, 1) (5, 7), 
    Mark_Zero (2, 5) (3, 2) (5, 7), Mark_Zero (2, 5) (3, 3) (5, 7), Mark_Zero (2, 5) (3, 6) (5, 7), Mark_Zero (2, 4) (4, 5) (5, 7), 
    Mark_Zero (2, 4) (5, 0) (5, 7), Mark_Zero (2, 4) (5, 1) (5, 7), Mark_Zero (2, 4) (5, 2) (5, 7), Mark_Zero (2, 4) (5, 3) (5, 7), 
    Mark_Zero (2, 4) (5, 6) (5, 7), Mark_Zero (2, 4) (6, 2) (5, 7), Mark_Zero (2, 4) (6, 5) (5, 7), Mark_Zero (2, 4) (7, 5) (5, 7), 
    Mark_Zero (0, 0) (2, 4) (5, 1), Mark_Zero (0, 0) (2, 5) (5, 1), Mark_Zero (0, 0) (3, 5) (5, 1), Mark_Zero (0, 0) (3, 7) (5, 1), 
    Mark_Zero (0, 0) (5, 5) (5, 1), Mark_Zero (0, 0) (5, 7) (5, 1), Mark_Zero (0, 0) (7, 5) (5, 1), Mark_Zero (7, 6) (0, 0) (7, 6), 
    Mark_Zero (7, 6) (0, 5) (7, 6), Mark_Zero (5, 3) (0, 6) (7, 6), Mark_Zero (4, 1) (1, 3) (7, 6), Mark_Zero (4, 1) (1, 5) (7, 6), 
    Mark_Zero (4, 1) (1, 7) (7, 6), Mark_Zero (4, 1) (2, 2) (7, 6), Mark_Zero (4, 1) (2, 3) (7, 6), Mark_Zero (7, 6) (3, 0) (7, 6), 
    Mark_Zero (5, 3) (3, 6) (7, 6), Mark_Zero (5, 3) (4, 4) (7, 6), Mark_Zero (5, 3) (4, 6) (7, 6), Mark_Zero (7, 6) (5, 0) (7, 6), 
    Mark_Zero (7, 6) (5, 1) (7, 6), Mark_Zero (7, 6) (5, 4) (7, 6), Mark_Zero (5, 3) (6, 0) (7, 6), Mark_Zero (5, 3) (6, 1) (7, 6), 
    Mark_Zero (4, 1) (6, 3) (7, 6), Mark_Zero (5, 3) (6, 4) (7, 6), Mark_Zero (4, 1) (7, 2) (7, 6), Mark_Zero (4, 1) (7, 5) (7, 6), 
    Mark_Zero (4, 1) (7, 7) (7, 6), Mark_Zero (4, 6) (2, 2) (6, 4), Mark_Zero (4, 6) (2, 5) (6, 4), Mark_Zero (1, 3) (3, 5) (7, 7), 
    Mark_Zero (0, 3) (2, 5) (7, 4), Mark_Zero (3, 1) (5, 6) (7, 4), Mark_Zero (5, 7) (0, 3) (5, 7), Mark_Zero (5, 7) (0, 4) (5, 7), 
    Mark_Zero (5, 7) (1, 4) (5, 7), Mark_Zero (5, 7) (4, 4) (5, 7), Mark_Zero (5, 7) (4, 6) (5, 7), Mark_Zero (5, 7) (6, 4) (5, 7), 
    Mark_Zero (5, 7) (7, 4) (5, 7), Mark_Zero (0, 0) (1, 5) (5, 1), Mark_Zero (0, 0) (3, 6) (5, 1), Mark_Zero (0, 0) (5, 6) (5, 1), 
    Mark_Zero (0, 0) (6, 3) (5, 1), Mark_Zero (7, 6) (0, 7) (7, 6), Activate (1, 0), Mark_Zero (6, 2) (3, 3) (6, 2), 
    Mark_Zero (6, 2) (5, 4) (6, 2), Mark_Zero (4, 6) (5, 2) (6, 4), Mark_Zero (1, 3) (5, 4) (7, 7), Mark_Zero (3, 1) (6, 0) (7, 4), 
    Mark_Zero (1, 0) (0, 3) (1, 0), Mark_Zero (1, 0) (0, 4) (1, 0), Mark_Zero (1, 0) (0, 6) (1, 0), Mark_Zero (1, 0) (0, 7) (1, 0), 
    Mark_Zero (0, 5) (1, 3) (1, 0), Mark_Zero (0, 5) (1, 4) (1, 0), Mark_Zero (0, 5) (1, 6) (1, 0), Mark_Zero (0, 5) (1, 7) (1, 0), 
    Mark_Zero (0, 2) (2, 0) (1, 0), Mark_Zero (1, 0) (2, 1) (1, 0), Mark_Zero (0, 5) (2, 2) (1, 0), Mark_Zero (1, 0) (2, 4) (1, 0), 
    Mark_Zero (1, 0) (2, 5) (1, 0), Mark_Zero (0, 2) (3, 0) (1, 0), Mark_Zero (1, 0) (3, 1) (1, 0), Mark_Zero (0, 5) (3, 2) (1, 0), 
    Mark_Zero (1, 0) (3, 3) (1, 0), Mark_Zero (1, 0) (3, 5) (1, 0), Mark_Zero (0, 5) (4, 2) (1, 0), Mark_Zero (0, 2) (5, 0) (1, 0), 
    Mark_Zero (1, 0) (5, 1) (1, 0), Mark_Zero (0, 5) (5, 2) (1, 0), Mark_Zero (1, 0) (5, 5) (1, 0), Mark_Zero (1, 0) (6, 1) (1, 0), 
    Mark_Zero (0, 5) (6, 2) (1, 0), Mark_Zero (1, 0) (6, 5) (1, 0), Mark_Zero (0, 2) (7, 0) (1, 0), Mark_Zero (1, 0) (7, 1) (1, 0), 
    Mark_Zero (0, 5) (7, 2) (1, 0), Mark_Zero (1, 0) (7, 4) (1, 0), Mark_Zero (1, 0) (7, 5) (1, 0), Mark_Zero (0, 5) (7, 7) (1, 0), 
    Activate (6, 1), Mark_Zero (6, 2) (0, 0) (6, 2), Mark_Zero (6, 2) (0, 3) (6, 2), Mark_Zero (1, 7) (0, 6) (6, 2), 
    Mark_Zero (6, 2) (0, 7) (6, 2), Mark_Zero (6, 2) (2, 0) (6, 2), Mark_Zero (1, 7) (6, 0) (6, 2), Mark_Zero (6, 2) (7, 0) (6, 2), 
    Mark_Zero (7, 7) (0, 0) (7, 7), Mark_Zero (5, 7) (0, 2) (5, 7), Mark_Zero (5, 7) (1, 0) (5, 7), Mark_Zero (5, 1) (1, 3) (5, 1), 
    Mark_Zero (5, 1) (1, 4) (5, 1), Mark_Zero (5, 1) (1, 7) (5, 1), Mark_Zero (5, 1) (2, 2) (5, 1), Mark_Zero (5, 1) (3, 2) (5, 1), 
    Mark_Zero (3, 3) (5, 2) (5, 1), Mark_Zero (5, 1) (6, 2) (5, 1), Mark_Zero (5, 1) (7, 2) (5, 1), Mark_Zero (5, 1) (7, 7) (5, 1), 
    Mark_Zero (3, 7) (0, 2) (5, 5), Mark_Zero (3, 7) (1, 0) (5, 5), Mark_Zero (7, 6) (1, 1) (7, 6), Mark_Zero (0, 5) (6, 0) (1, 0), 
    Mark_Zero (0, 5) (6, 7) (1, 0), Mark_Zero (6, 1) (1, 5) (6, 1), Mark_Zero (3, 0) (1, 6) (6, 1), Mark_Zero (6, 1) (1, 7) (6, 1), 
    Mark_Zero (3, 0) (2, 1) (6, 1), Mark_Zero (3, 0) (2, 6) (6, 1), Mark_Zero (0, 7) (3, 6) (6, 1), Mark_Zero (6, 1) (3, 7) (6, 1), 
    Mark_Zero (0, 7) (4, 3) (6, 1), Mark_Zero (0, 7) (4, 4) (6, 1), Mark_Zero (0, 7) (4, 6) (6, 1), Mark_Zero (6, 1) (4, 7) (6, 1), 
    Mark_Zero (6, 1) (5, 0) (6, 1), Mark_Zero (0, 6) (5, 4) (6, 1), Mark_Zero (0, 7) (6, 0) (6, 1), Mark_Zero (3, 0) (6, 2) (6, 1), 
    Mark_Zero (0, 7) (6, 4) (6, 1), Mark_Zero (3, 0) (6, 5) (6, 1), Mark_Zero (3, 0) (6, 7) (6, 1), Mark_Zero (6, 1) (7, 0) (6, 1), 
    Activate (4, 5), Mark_Zero (6, 2) (5, 0) (6, 2), Mark_Zero (2, 5) (7, 1) (5, 7), Mark_Zero (3, 3) (6, 0) (5, 1), 
    Mark_Zero (5, 5) (0, 6) (5, 5), Mark_Zero (5, 5) (6, 0) (5, 5), Mark_Zero (5, 5) (6, 1) (5, 5), Mark_Zero (5, 3) (6, 7) (7, 6), 
    Mark_Zero (0, 7) (6, 3) (6, 1), Mark_Zero (2, 6) (0, 0) (4, 5), Mark_Zero (4, 5) (0, 6) (4, 5), Mark_Zero (4, 5) (0, 7) (4, 5), 
    Mark_Zero (2, 6) (1, 0) (4, 5), Mark_Zero (3, 6) (1, 5) (4, 5), Mark_Zero (4, 5) (1, 6) (4, 5), Mark_Zero (2, 6) (4, 1) (4, 5), 
    Mark_Zero (2, 6) (4, 3) (4, 5), Mark_Zero (2, 0) (5, 6) (4, 5), Mark_Zero (4, 5) (6, 2) (4, 5), Mark_Zero (2, 0) (6, 5) (4, 5), 
    Mark_Zero (4, 5) (6, 7) (4, 5), Mark_Zero (2, 6) (7, 0) (4, 5), Mark_Zero (4, 5) (7, 6) (4, 5), Mark_Zero (1, 7) (3, 6) (6, 2), 
    Mark_Zero (1, 7) (4, 5) (6, 2), Mark_Zero (1, 7) (4, 6) (6, 2), Mark_Zero (6, 2) (4, 7) (6, 2), Mark_Zero (6, 4) (0, 5) (6, 4), 
    Mark_Zero (6, 4) (1, 5) (6, 4), Mark_Zero (6, 4) (1, 7) (6, 4), Mark_Zero (6, 4) (2, 1) (6, 4), Mark_Zero (6, 4) (2, 3) (6, 4), 
    Mark_Zero (6, 4) (7, 5) (6, 4), Mark_Zero (7, 4) (6, 7) (7, 4), Mark_Zero (5, 7) (6, 0) (5, 7), Mark_Zero (2, 5) (6, 3) (5, 7), 
    Mark_Zero (3, 3) (6, 5) (5, 1), Mark_Zero (5, 5) (1, 6) (5, 5), Mark_Zero (5, 3) (2, 0) (7, 6), Mark_Zero (5, 3) (2, 6) (7, 6), 
    Mark_Zero (5, 3) (4, 5) (7, 6), Mark_Zero (0, 2) (4, 6) (1, 0), Mark_Zero (0, 2) (4, 7) (1, 0), Mark_Zero (0, 2) (6, 4) (1, 0), 
    Mark_Zero (6, 1) (2, 0) (6, 1), Mark_Zero (0, 6) (2, 4) (6, 1), Mark_Zero (6, 1) (4, 5) (6, 1), Mark_Zero (4, 5) (0, 4) (4, 5), 
    Mark_Zero (3, 6) (5, 0) (4, 5), Mark_Zero (1, 7) (0, 4) (6, 2), Mark_Zero (1, 7) (5, 6) (6, 2), Mark_Zero (4, 6) (7, 7) (6, 4), 
    Mark_Zero (1, 3) (4, 6) (7, 7), Mark_Zero (1, 3) (6, 4) (7, 7), Mark_Zero (2, 4) (1, 6) (5, 7), Mark_Zero (3, 7) (4, 3) (5, 5), 
    Mark_Zero (5, 3) (4, 7) (7, 6), Mark_Zero (5, 3) (6, 5) (7, 6), Mark_Zero (0, 2) (4, 4) (1, 0), Mark_Zero (0, 7) (5, 6) (6, 1), 
    Mark_Zero (6, 1) (5, 7) (6, 1), Mark_Zero (4, 5) (1, 4) (4, 5), Mark_Zero (1, 7) (4, 4) (6, 2), Mark_Zero (2, 5) (0, 6) (5, 7), 
    Mark_Zero (2, 5) (6, 1) (5, 7), Mark_Zero (5, 1) (4, 7) (5, 1), Mark_Zero (3, 3) (6, 7) (5, 1), Mark_Zero (7, 6) (5, 7) (7, 6), 
    Mark_Zero (0, 2) (2, 6) (1, 0), Mark_Zero (3, 6) (0, 2) (4, 5), Mark_Zero (3, 6) (0, 5) (4, 5), Mark_Zero (1, 3) (0, 6) (7, 7), 
    Mark_Zero (6, 1) (1, 3) (6, 1), Mark_Zero (6, 1) (3, 2) (6, 1), Mark_Zero (6, 1) (3, 5) (6, 1), Mark_Zero (1, 5) (3, 1) (6, 2), 
    Mark_Zero (7, 4) (1, 5) (7, 4), Mark_Zero (7, 4) (6, 2) (7, 4), Mark_Zero (0, 3) (6, 5) (7, 4), Mark_Zero (1, 0) (6, 3) (1, 0), 
    Mark_Zero (4, 6) (7, 2) (6, 4), Mark_Zero (7, 7) (6, 0) (7, 7), Mark_Zero (5, 3) (4, 2) (7, 6), Activate (7, 5), 
    Mark_Zero (4, 3) (0, 2) (7, 5), Mark_Zero (5, 2) (0, 3) (7, 5), Mark_Zero (4, 3) (0, 5) (7, 5), Mark_Zero (5, 2) (0, 6) (7, 5), 
    Mark_Zero (7, 5) (1, 1) (7, 5), Mark_Zero (4, 3) (1, 4) (7, 5), Mark_Zero (4, 3) (1, 5) (7, 5), Mark_Zero (1, 6) (2, 1) (7, 5), 
    Mark_Zero (4, 3) (2, 4) (7, 5), Mark_Zero (4, 3) (2, 5) (7, 5), Mark_Zero (1, 6) (3, 1) (7, 5), Mark_Zero (1, 6) (3, 3) (7, 5), 
    Mark_Zero (4, 3) (3, 5) (7, 5), Mark_Zero (7, 5) (4, 2) (7, 5), Mark_Zero (5, 2) (4, 5) (7, 5), Mark_Zero (1, 6) (5, 1) (7, 5), 
    Mark_Zero (1, 6) (5, 3) (7, 5), Mark_Zero (1, 6) (5, 4) (7, 5), Mark_Zero (7, 5) (5, 6) (7, 5), Mark_Zero (7, 5) (6, 0) (7, 5), 
    Mark_Zero (7, 5) (6, 1) (7, 5), Mark_Zero (4, 3) (6, 2) (7, 5), Mark_Zero (4, 3) (6, 5) (7, 5), Mark_Zero (4, 3) (6, 7) (7, 5), 
    Mark_Zero (5, 2) (7, 6) (7, 5), Mark_Zero (6, 2) (7, 1) (6, 2), Mark_Zero (2, 2) (5, 6) (7, 7), Mark_Zero (7, 4) (1, 6) (7, 4), 
    Mark_Zero (7, 4) (5, 2) (7, 4), Mark_Zero (5, 1) (4, 5) (5, 1), Mark_Zero (3, 7) (4, 1) (5, 5), Mark_Zero (3, 7) (4, 2) (5, 5), 
    Mark_Zero (3, 7) (7, 6) (5, 5), Mark_Zero (7, 6) (0, 2) (7, 6), Mark_Zero (4, 1) (1, 4) (7, 6), Mark_Zero (4, 1) (1, 6) (7, 6), 
    Mark_Zero (4, 1) (5, 2) (7, 6), Mark_Zero (1, 0) (5, 3) (1, 0), Mark_Zero (1, 0) (5, 6) (1, 0), Mark_Zero (1, 0) (7, 6) (1, 0), 
    Mark_Zero (3, 0) (5, 2) (6, 1), Mark_Zero (3, 0) (7, 2) (6, 1), Mark_Zero (3, 0) (7, 5) (6, 1), Mark_Zero (3, 6) (2, 3) (4, 5), 
    Mark_Zero (2, 0) (3, 3) (4, 5), Mark_Zero (2, 0) (6, 3) (4, 5), Mark_Zero (3, 6) (7, 2) (4, 5), Mark_Zero (4, 5) (7, 7) (4, 5), 
    Mark_Zero (7, 5) (2, 6) (7, 5), Mark_Zero (5, 2) (4, 7) (7, 5), Mark_Zero (7, 5) (5, 0) (7, 5), Mark_Zero (5, 2) (7, 0) (7, 5), 
    Mark_Zero (6, 4) (1, 1) (6, 4), Mark_Zero (2, 2) (3, 6) (7, 7), Mark_Zero (2, 2) (4, 5) (7, 7), Mark_Zero (2, 4) (4, 2) (5, 7), 
    Mark_Zero (2, 4) (7, 6) (5, 7), Mark_Zero (5, 1) (2, 0) (5, 1), Mark_Zero (5, 1) (2, 6) (5, 1), Mark_Zero (3, 3) (4, 2) (5, 1), 
    Mark_Zero (3, 7) (7, 0) (5, 5), Mark_Zero (4, 1) (2, 4) (7, 6), Mark_Zero (4, 1) (2, 5) (7, 6), Mark_Zero (4, 1) (3, 2) (7, 6), 
    Mark_Zero (0, 6) (1, 4) (6, 1), Mark_Zero (6, 1) (7, 7) (6, 1), Mark_Zero (3, 6) (2, 1) (4, 5), Mark_Zero (4, 5) (3, 1) (4, 5), 
    Mark_Zero (5, 2) (0, 4) (7, 5), Mark_Zero (7, 5) (3, 2) (7, 5), Mark_Zero (2, 2) (3, 0) (7, 7), Mark_Zero (2, 2) (6, 1) (7, 7), 
    Mark_Zero (0, 3) (2, 6) (7, 4), Mark_Zero (7, 4) (4, 2) (7, 4), Mark_Zero (7, 4) (4, 5) (7, 4), Mark_Zero (7, 6) (3, 5) (7, 6), 
    Mark_Zero (1, 0) (5, 4) (1, 0), Mark_Zero (6, 1) (2, 3) (6, 1), Mark_Zero (2, 0) (0, 3) (4, 5), Mark_Zero (4, 5) (3, 2) (4, 5), 
    Mark_Zero (2, 0) (7, 4) (4, 5), Mark_Zero (2, 0) (7, 5) (4, 5), Mark_Zero (5, 2) (2, 0) (7, 5), Mark_Zero (5, 2) (3, 6) (7, 5), 
    Mark_Zero (5, 2) (4, 4) (7, 5), Mark_Zero (1, 5) (2, 1) (6, 2), Mark_Zero (2, 4) (1, 1) (5, 7), Mark_Zero (5, 1) (2, 3) (5, 1), 
    Mark_Zero (7, 6) (2, 1) (7, 6), Mark_Zero (2, 0) (7, 1) (4, 5)]"

lemma eight_by_eight_chain_ok: "chain_check 8 8 eight_by_eight_table eight_by_eight_chain"
  by (rule chain_check_table_sound) code_simp

lemma eight_by_eight_basis_table: "basis_cells 8 8 eight_by_eight_table = [(0, 0), (0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7), (1, 1), (1, 3), 
    (1, 4), (1, 5), (1, 6), (1, 7), (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), 
    (2, 5), (2, 6), (3, 0), (3, 1), (3, 2), (3, 3), (3, 5), (3, 6), (3, 7), 
    (4, 1), (4, 2), (4, 3), (4, 4), (4, 6), (4, 7), (5, 0), (5, 2), (5, 3), 
    (5, 4), (5, 6), (6, 0), (6, 3), (6, 5), (6, 7), (7, 0), (7, 1), (7, 2)]"
  by code_simp

lemma eight_by_eight_table_wf: "wf_display 8 8 eight_by_eight_table"
  by code_simp

lemma eight_by_eight_table_distinct: "distinct (map fst eight_by_eight_table)"
  by code_simp

lemma eight_by_eight_form_table:
  "display_form 8 8 eight_by_eight_table x y =
    (x 0 * y 0 + x 5 * y 1)\<^sup>2 + (x 0 * y 2 + x 1 * y 0)\<^sup>2 + (x 0 * y 3 + x 7 * y 4)\<^sup>2 + 
    (x 0 * y 4)\<^sup>2 + (x 0 * y 5 + x 1 * y 0)\<^sup>2 + (x 0 * y 6 + x 6 * y 1)\<^sup>2 + 
    (x 0 * y 7 + x 6 * y 1)\<^sup>2 + (x 1 * y 1)\<^sup>2 + (x 1 * y 3 + x 7 * y 7)\<^sup>2 + 
    (x 1 * y 4)\<^sup>2 + (x 1 * y 5 + x 6 * y 2)\<^sup>2 + (x 1 * y 6 + x 7 * y 5)\<^sup>2 + 
    (x 1 * y 7 + x 6 * y 2)\<^sup>2 + (x 2 * y 0 + x 4 * y 5)\<^sup>2 + (x 2 * y 1)\<^sup>2 + 
    (x 2 * y 2 + x 7 * y 7)\<^sup>2 + (x 2 * y 3)\<^sup>2 + (x 2 * y 4 + x 5 * y 7)\<^sup>2 + 
    (x 2 * y 5 + x 5 * y 7)\<^sup>2 + (x 2 * y 6 + x 4 * y 5)\<^sup>2 + (x 3 * y 0 + x 6 * y 1)\<^sup>2 + 
    (x 3 * y 1 + x 7 * y 4)\<^sup>2 + (x 3 * y 2)\<^sup>2 + (x 3 * y 3 + x 5 * y 1)\<^sup>2 + 
    (x 3 * y 5)\<^sup>2 + (x 3 * y 6 + x 4 * y 5)\<^sup>2 + (x 3 * y 7 + x 5 * y 5)\<^sup>2 + 
    (x 4 * y 1 + x 7 * y 6)\<^sup>2 + (x 4 * y 2)\<^sup>2 + (x 4 * y 3 + x 7 * y 5)\<^sup>2 + 
    (x 4 * y 4)\<^sup>2 + (x 4 * y 6 + x 6 * y 4)\<^sup>2 + (x 4 * y 7)\<^sup>2 + 
    (x 5 * y 0)\<^sup>2 + (x 5 * y 2 + x 7 * y 5)\<^sup>2 + (x 5 * y 3 + x 7 * y 6)\<^sup>2 + 
    (x 5 * y 4)\<^sup>2 + (x 5 * y 6)\<^sup>2 + (x 6 * y 0)\<^sup>2 + 
    (x 6 * y 3)\<^sup>2 + (x 6 * y 5)\<^sup>2 + (x 6 * y 7)\<^sup>2 + 
    (x 7 * y 0)\<^sup>2 + (x 7 * y 1)\<^sup>2 + (x 7 * y 2)\<^sup>2"
  unfolding display_form_list[OF eight_by_eight_table_wf eight_by_eight_table_distinct] eight_by_eight_basis_table
  by (simp add: centres_of_def eight_by_eight_table_def add.assoc)

theorem eight_by_eight_needs_45_squares:
  fixes b :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> real"
  assumes "\<And>x y. (\<Sum>k<r. (\<Sum>i<8. \<Sum>j<8. b k (i, j) * x i * y j)\<^sup>2) =
    (x 0 * y 0 + x 5 * y 1)\<^sup>2 + (x 0 * y 2 + x 1 * y 0)\<^sup>2 + (x 0 * y 3 + x 7 * y 4)\<^sup>2 + 
    (x 0 * y 4)\<^sup>2 + (x 0 * y 5 + x 1 * y 0)\<^sup>2 + (x 0 * y 6 + x 6 * y 1)\<^sup>2 + 
    (x 0 * y 7 + x 6 * y 1)\<^sup>2 + (x 1 * y 1)\<^sup>2 + (x 1 * y 3 + x 7 * y 7)\<^sup>2 + 
    (x 1 * y 4)\<^sup>2 + (x 1 * y 5 + x 6 * y 2)\<^sup>2 + (x 1 * y 6 + x 7 * y 5)\<^sup>2 + 
    (x 1 * y 7 + x 6 * y 2)\<^sup>2 + (x 2 * y 0 + x 4 * y 5)\<^sup>2 + (x 2 * y 1)\<^sup>2 + 
    (x 2 * y 2 + x 7 * y 7)\<^sup>2 + (x 2 * y 3)\<^sup>2 + (x 2 * y 4 + x 5 * y 7)\<^sup>2 + 
    (x 2 * y 5 + x 5 * y 7)\<^sup>2 + (x 2 * y 6 + x 4 * y 5)\<^sup>2 + (x 3 * y 0 + x 6 * y 1)\<^sup>2 + 
    (x 3 * y 1 + x 7 * y 4)\<^sup>2 + (x 3 * y 2)\<^sup>2 + (x 3 * y 3 + x 5 * y 1)\<^sup>2 + 
    (x 3 * y 5)\<^sup>2 + (x 3 * y 6 + x 4 * y 5)\<^sup>2 + (x 3 * y 7 + x 5 * y 5)\<^sup>2 + 
    (x 4 * y 1 + x 7 * y 6)\<^sup>2 + (x 4 * y 2)\<^sup>2 + (x 4 * y 3 + x 7 * y 5)\<^sup>2 + 
    (x 4 * y 4)\<^sup>2 + (x 4 * y 6 + x 6 * y 4)\<^sup>2 + (x 4 * y 7)\<^sup>2 + 
    (x 5 * y 0)\<^sup>2 + (x 5 * y 2 + x 7 * y 5)\<^sup>2 + (x 5 * y 3 + x 7 * y 6)\<^sup>2 + 
    (x 5 * y 4)\<^sup>2 + (x 5 * y 6)\<^sup>2 + (x 6 * y 0)\<^sup>2 + 
    (x 6 * y 3)\<^sup>2 + (x 6 * y 5)\<^sup>2 + (x 6 * y 7)\<^sup>2 + 
    (x 7 * y 0)\<^sup>2 + (x 7 * y 1)\<^sup>2 + (x 7 * y 2)\<^sup>2"
  shows "45 \<le> r"
proof -
  have "length (basis_cells 8 8 eight_by_eight_table) \<le> r"
    by (rule chain_lower_bound[OF eight_by_eight_chain_ok]) (rule trans[OF assms eight_by_eight_form_table[symmetric]])
  then show ?thesis
    by (simp add: eight_by_eight_basis_table)
qed

end
