(*  Title:      Nine_By_Nine.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: a form on the 9 x 9 grid that is not a sum of fewer than 57 squares.
*)

section \<open>A biquadratic form on the $9 \times 9$ grid that needs 57 squares\<close>

theory Nine_By_Nine
  imports Display_Chain_Fast
begin

text \<open>This theory is generated from a display found by a computer search. The proof is the chain, which the
simplifier checks inside the logic.\<close>

definition nine_by_nine_table :: display where
  "nine_by_nine_table = [((7, 3), [(5, 4)]), ((8, 8), [(0, 0), (4, 3)]), ((1, 1), []), 
    ((5, 3), [(0, 1), (0, 5), (0, 8), (1, 3), (4, 0)]), ((8, 6), [(3, 6), (7, 1), (7, 8), (8, 4)]), ((8, 7), [(1, 7), (3, 0), (8, 1)]), 
    ((7, 5), [(6, 1), (5, 5), (6, 0)]), ((8, 0), []), ((3, 7), []), 
    ((7, 4), [(0, 2)]), ((0, 3), []), ((1, 2), [(0, 6), (8, 2), (2, 6), (5, 2), (6, 7)]), 
    ((3, 8), [(1, 4), (2, 5), (6, 8), (4, 5), (4, 7)]), ((4, 6), [(1, 6), (1, 8), (4, 1)]), ((7, 7), [(0, 4), (2, 3), (4, 2)]), 
    ((6, 4), [(1, 5), (5, 1)]), ((7, 6), [(3, 4)]), ((7, 2), [(3, 3)]), 
    ((5, 7), [(2, 0), (3, 1), (4, 4), (5, 0), (8, 3)]), ((6, 2), [(2, 7), (3, 5)]), ((6, 3), [(0, 7), (3, 2)]), 
    ((2, 2), []), ((4, 8), []), ((6, 5), [])]"

definition nine_by_nine_chain :: "chain_step list" where
  "nine_by_nine_chain = [Activate (1, 1), Activate (8, 0), Activate (3, 7), Activate (0, 3), 
    Activate (2, 2), Activate (4, 8), Activate (6, 5), Mark_Zero (1, 1) (0, 0) (1, 1), 
    Mark_Zero (1, 1) (0, 2) (1, 1), Mark_Zero (1, 1) (0, 3) (1, 1), Mark_Zero (1, 1) (0, 4) (1, 1), Mark_Zero (1, 1) (0, 5) (1, 1), 
    Mark_Zero (1, 1) (0, 6) (1, 1), Mark_Zero (1, 1) (0, 7) (1, 1), Mark_Zero (1, 1) (0, 8) (1, 1), Mark_Zero (1, 1) (2, 0) (1, 1), 
    Mark_Zero (1, 1) (2, 2) (1, 1), Mark_Zero (1, 1) (2, 3) (1, 1), Mark_Zero (1, 1) (2, 4) (1, 1), Mark_Zero (1, 1) (2, 5) (1, 1), 
    Mark_Zero (1, 1) (2, 6) (1, 1), Mark_Zero (1, 1) (2, 7) (1, 1), Mark_Zero (1, 1) (2, 8) (1, 1), Mark_Zero (1, 1) (3, 0) (1, 1), 
    Mark_Zero (1, 1) (3, 2) (1, 1), Mark_Zero (1, 1) (3, 3) (1, 1), Mark_Zero (1, 1) (3, 4) (1, 1), Mark_Zero (1, 1) (3, 5) (1, 1), 
    Mark_Zero (1, 1) (3, 6) (1, 1), Mark_Zero (1, 1) (3, 7) (1, 1), Mark_Zero (1, 1) (3, 8) (1, 1), Mark_Zero (1, 1) (4, 0) (1, 1), 
    Mark_Zero (1, 1) (4, 2) (1, 1), Mark_Zero (1, 1) (4, 3) (1, 1), Mark_Zero (1, 1) (4, 4) (1, 1), Mark_Zero (1, 1) (4, 5) (1, 1), 
    Mark_Zero (1, 1) (4, 6) (1, 1), Mark_Zero (1, 1) (4, 7) (1, 1), Mark_Zero (1, 1) (4, 8) (1, 1), Mark_Zero (1, 1) (5, 0) (1, 1), 
    Mark_Zero (1, 1) (5, 2) (1, 1), Mark_Zero (1, 1) (5, 3) (1, 1), Mark_Zero (1, 1) (5, 4) (1, 1), Mark_Zero (1, 1) (5, 5) (1, 1), 
    Mark_Zero (1, 1) (5, 6) (1, 1), Mark_Zero (1, 1) (5, 7) (1, 1), Mark_Zero (1, 1) (5, 8) (1, 1), Mark_Zero (1, 1) (6, 0) (1, 1), 
    Mark_Zero (1, 1) (6, 2) (1, 1), Mark_Zero (1, 1) (6, 3) (1, 1), Mark_Zero (1, 1) (6, 4) (1, 1), Mark_Zero (1, 1) (6, 5) (1, 1), 
    Mark_Zero (1, 1) (6, 6) (1, 1), Mark_Zero (1, 1) (6, 7) (1, 1), Mark_Zero (1, 1) (6, 8) (1, 1), Mark_Zero (1, 1) (7, 0) (1, 1), 
    Mark_Zero (1, 1) (7, 2) (1, 1), Mark_Zero (1, 1) (7, 3) (1, 1), Mark_Zero (1, 1) (7, 4) (1, 1), Mark_Zero (1, 1) (7, 5) (1, 1), 
    Mark_Zero (1, 1) (7, 6) (1, 1), Mark_Zero (1, 1) (7, 7) (1, 1), Mark_Zero (1, 1) (7, 8) (1, 1), Mark_Zero (1, 1) (8, 0) (1, 1), 
    Mark_Zero (1, 1) (8, 2) (1, 1), Mark_Zero (1, 1) (8, 3) (1, 1), Mark_Zero (1, 1) (8, 4) (1, 1), Mark_Zero (1, 1) (8, 5) (1, 1), 
    Mark_Zero (1, 1) (8, 6) (1, 1), Mark_Zero (1, 1) (8, 7) (1, 1), Mark_Zero (1, 1) (8, 8) (1, 1), Mark_Zero (8, 0) (0, 1) (8, 0), 
    Mark_Zero (8, 0) (0, 2) (8, 0), Mark_Zero (8, 0) (0, 3) (8, 0), Mark_Zero (8, 0) (0, 4) (8, 0), Mark_Zero (8, 0) (0, 5) (8, 0), 
    Mark_Zero (8, 0) (0, 6) (8, 0), Mark_Zero (8, 0) (0, 7) (8, 0), Mark_Zero (8, 0) (0, 8) (8, 0), Mark_Zero (8, 0) (1, 2) (8, 0), 
    Mark_Zero (8, 0) (1, 3) (8, 0), Mark_Zero (8, 0) (1, 4) (8, 0), Mark_Zero (8, 0) (1, 5) (8, 0), Mark_Zero (8, 0) (1, 6) (8, 0), 
    Mark_Zero (8, 0) (1, 8) (8, 0), Mark_Zero (8, 0) (2, 1) (8, 0), Mark_Zero (8, 0) (2, 2) (8, 0), Mark_Zero (8, 0) (2, 3) (8, 0), 
    Mark_Zero (8, 0) (2, 4) (8, 0), Mark_Zero (8, 0) (2, 5) (8, 0), Mark_Zero (8, 0) (2, 6) (8, 0), Mark_Zero (8, 0) (2, 7) (8, 0), 
    Mark_Zero (8, 0) (2, 8) (8, 0), Mark_Zero (8, 0) (3, 1) (8, 0), Mark_Zero (8, 0) (3, 2) (8, 0), Mark_Zero (8, 0) (3, 3) (8, 0), 
    Mark_Zero (8, 0) (3, 4) (8, 0), Mark_Zero (8, 0) (3, 5) (8, 0), Mark_Zero (8, 0) (3, 6) (8, 0), Mark_Zero (8, 0) (3, 7) (8, 0), 
    Mark_Zero (8, 0) (3, 8) (8, 0), Mark_Zero (8, 0) (4, 1) (8, 0), Mark_Zero (8, 0) (4, 2) (8, 0), Mark_Zero (8, 0) (4, 3) (8, 0), 
    Mark_Zero (8, 0) (4, 4) (8, 0), Mark_Zero (8, 0) (4, 5) (8, 0), Mark_Zero (8, 0) (4, 6) (8, 0), Mark_Zero (8, 0) (4, 7) (8, 0), 
    Mark_Zero (8, 0) (5, 1) (8, 0), Mark_Zero (8, 0) (5, 2) (8, 0), Mark_Zero (8, 0) (5, 3) (8, 0), Mark_Zero (8, 0) (5, 4) (8, 0), 
    Mark_Zero (8, 0) (5, 5) (8, 0), Mark_Zero (8, 0) (5, 6) (8, 0), Mark_Zero (8, 0) (5, 7) (8, 0), Mark_Zero (8, 0) (5, 8) (8, 0), 
    Mark_Zero (8, 0) (6, 1) (8, 0), Mark_Zero (8, 0) (6, 2) (8, 0), Mark_Zero (8, 0) (6, 3) (8, 0), Mark_Zero (8, 0) (6, 4) (8, 0), 
    Mark_Zero (8, 0) (6, 5) (8, 0), Mark_Zero (8, 0) (6, 6) (8, 0), Mark_Zero (8, 0) (6, 7) (8, 0), Mark_Zero (8, 0) (6, 8) (8, 0), 
    Mark_Zero (8, 0) (7, 1) (8, 0), Mark_Zero (8, 0) (7, 2) (8, 0), Mark_Zero (8, 0) (7, 3) (8, 0), Mark_Zero (8, 0) (7, 4) (8, 0), 
    Mark_Zero (8, 0) (7, 5) (8, 0), Mark_Zero (8, 0) (7, 7) (8, 0), Mark_Zero (8, 0) (7, 8) (8, 0), Mark_Zero (3, 7) (0, 0) (3, 7), 
    Mark_Zero (3, 7) (0, 1) (3, 7), Mark_Zero (3, 7) (0, 2) (3, 7), Mark_Zero (3, 7) (0, 3) (3, 7), Mark_Zero (3, 7) (0, 4) (3, 7), 
    Mark_Zero (3, 7) (0, 5) (3, 7), Mark_Zero (3, 7) (0, 6) (3, 7), Mark_Zero (3, 7) (0, 8) (3, 7), Mark_Zero (3, 7) (1, 0) (3, 7), 
    Mark_Zero (3, 7) (1, 2) (3, 7), Mark_Zero (3, 7) (1, 3) (3, 7), Mark_Zero (3, 7) (1, 4) (3, 7), Mark_Zero (3, 7) (1, 5) (3, 7), 
    Mark_Zero (3, 7) (1, 6) (3, 7), Mark_Zero (3, 7) (1, 8) (3, 7), Mark_Zero (3, 7) (2, 0) (3, 7), Mark_Zero (3, 7) (2, 1) (3, 7), 
    Mark_Zero (3, 7) (2, 2) (3, 7), Mark_Zero (3, 7) (2, 3) (3, 7), Mark_Zero (3, 7) (2, 4) (3, 7), Mark_Zero (3, 7) (2, 5) (3, 7), 
    Mark_Zero (3, 7) (2, 6) (3, 7), Mark_Zero (3, 7) (2, 8) (3, 7), Mark_Zero (3, 7) (4, 0) (3, 7), Mark_Zero (3, 7) (4, 1) (3, 7), 
    Mark_Zero (3, 7) (4, 2) (3, 7), Mark_Zero (3, 7) (4, 3) (3, 7), Mark_Zero (3, 7) (4, 4) (3, 7), Mark_Zero (3, 7) (4, 5) (3, 7), 
    Mark_Zero (3, 7) (4, 6) (3, 7), Mark_Zero (3, 7) (4, 8) (3, 7), Mark_Zero (3, 7) (5, 0) (3, 7), Mark_Zero (3, 7) (5, 1) (3, 7), 
    Mark_Zero (3, 7) (5, 2) (3, 7), Mark_Zero (3, 7) (5, 4) (3, 7), Mark_Zero (3, 7) (5, 5) (3, 7), Mark_Zero (3, 7) (5, 6) (3, 7), 
    Mark_Zero (3, 7) (5, 8) (3, 7), Mark_Zero (3, 7) (6, 0) (3, 7), Mark_Zero (3, 7) (6, 1) (3, 7), Mark_Zero (3, 7) (6, 2) (3, 7), 
    Mark_Zero (3, 7) (6, 3) (3, 7), Mark_Zero (3, 7) (6, 4) (3, 7), Mark_Zero (3, 7) (6, 5) (3, 7), Mark_Zero (3, 7) (6, 6) (3, 7), 
    Mark_Zero (3, 7) (6, 8) (3, 7), Mark_Zero (3, 7) (7, 0) (3, 7), Mark_Zero (3, 7) (7, 1) (3, 7), Mark_Zero (3, 7) (7, 2) (3, 7), 
    Mark_Zero (3, 7) (7, 4) (3, 7), Mark_Zero (3, 7) (7, 5) (3, 7), Mark_Zero (3, 7) (7, 6) (3, 7), Mark_Zero (3, 7) (7, 8) (3, 7), 
    Mark_Zero (3, 7) (8, 2) (3, 7), Mark_Zero (3, 7) (8, 3) (3, 7), Mark_Zero (3, 7) (8, 4) (3, 7), Mark_Zero (3, 7) (8, 5) (3, 7), 
    Mark_Zero (3, 7) (8, 6) (3, 7), Mark_Zero (3, 7) (8, 8) (3, 7), Mark_Zero (0, 3) (1, 0) (0, 3), Mark_Zero (0, 3) (1, 2) (0, 3), 
    Mark_Zero (0, 3) (1, 4) (0, 3), Mark_Zero (0, 3) (1, 5) (0, 3), Mark_Zero (0, 3) (1, 6) (0, 3), Mark_Zero (0, 3) (1, 7) (0, 3), 
    Mark_Zero (0, 3) (1, 8) (0, 3), Mark_Zero (0, 3) (2, 0) (0, 3), Mark_Zero (0, 3) (2, 1) (0, 3), Mark_Zero (0, 3) (2, 2) (0, 3), 
    Mark_Zero (0, 3) (2, 4) (0, 3), Mark_Zero (0, 3) (2, 5) (0, 3), Mark_Zero (0, 3) (2, 6) (0, 3), Mark_Zero (0, 3) (2, 7) (0, 3), 
    Mark_Zero (0, 3) (2, 8) (0, 3), Mark_Zero (0, 3) (3, 0) (0, 3), Mark_Zero (0, 3) (3, 1) (0, 3), Mark_Zero (0, 3) (3, 2) (0, 3), 
    Mark_Zero (0, 3) (3, 4) (0, 3), Mark_Zero (0, 3) (3, 5) (0, 3), Mark_Zero (0, 3) (3, 6) (0, 3), Mark_Zero (0, 3) (3, 8) (0, 3), 
    Mark_Zero (0, 3) (4, 0) (0, 3), Mark_Zero (0, 3) (4, 1) (0, 3), Mark_Zero (0, 3) (4, 2) (0, 3), Mark_Zero (0, 3) (4, 4) (0, 3), 
    Mark_Zero (0, 3) (4, 5) (0, 3), Mark_Zero (0, 3) (4, 6) (0, 3), Mark_Zero (0, 3) (4, 7) (0, 3), Mark_Zero (0, 3) (4, 8) (0, 3), 
    Mark_Zero (0, 3) (5, 0) (0, 3), Mark_Zero (0, 3) (5, 1) (0, 3), Mark_Zero (0, 3) (5, 2) (0, 3), Mark_Zero (0, 3) (5, 4) (0, 3), 
    Mark_Zero (0, 3) (5, 5) (0, 3), Mark_Zero (0, 3) (5, 6) (0, 3), Mark_Zero (0, 3) (5, 7) (0, 3), Mark_Zero (0, 3) (5, 8) (0, 3), 
    Mark_Zero (0, 3) (6, 0) (0, 3), Mark_Zero (0, 3) (6, 1) (0, 3), Mark_Zero (0, 3) (6, 2) (0, 3), Mark_Zero (0, 3) (6, 4) (0, 3), 
    Mark_Zero (0, 3) (6, 6) (0, 3), Mark_Zero (0, 3) (6, 7) (0, 3), Mark_Zero (0, 3) (6, 8) (0, 3), Mark_Zero (0, 3) (7, 0) (0, 3), 
    Mark_Zero (0, 3) (7, 1) (0, 3), Mark_Zero (0, 3) (7, 5) (0, 3), Mark_Zero (0, 3) (7, 6) (0, 3), Mark_Zero (0, 3) (7, 7) (0, 3), 
    Mark_Zero (0, 3) (7, 8) (0, 3), Mark_Zero (0, 3) (8, 1) (0, 3), Mark_Zero (0, 3) (8, 2) (0, 3), Mark_Zero (0, 3) (8, 4) (0, 3), 
    Mark_Zero (0, 3) (8, 5) (0, 3), Mark_Zero (0, 3) (8, 6) (0, 3), Mark_Zero (0, 3) (8, 7) (0, 3), Mark_Zero (0, 3) (8, 8) (0, 3), 
    Mark_Zero (2, 2) (0, 0) (2, 2), Mark_Zero (2, 2) (0, 1) (2, 2), Mark_Zero (2, 2) (0, 4) (2, 2), Mark_Zero (2, 2) (0, 5) (2, 2), 
    Mark_Zero (2, 2) (0, 6) (2, 2), Mark_Zero (2, 2) (0, 7) (2, 2), Mark_Zero (2, 2) (0, 8) (2, 2), Mark_Zero (2, 2) (1, 0) (2, 2), 
    Mark_Zero (2, 2) (1, 5) (2, 2), Mark_Zero (2, 2) (1, 6) (2, 2), Mark_Zero (2, 2) (1, 7) (2, 2), Mark_Zero (2, 2) (1, 8) (2, 2), 
    Mark_Zero (2, 2) (3, 0) (2, 2), Mark_Zero (2, 2) (3, 1) (2, 2), Mark_Zero (2, 2) (3, 3) (2, 2), Mark_Zero (2, 2) (3, 4) (2, 2), 
    Mark_Zero (2, 2) (3, 5) (2, 2), Mark_Zero (2, 2) (3, 6) (2, 2), Mark_Zero (2, 2) (3, 8) (2, 2), Mark_Zero (2, 2) (4, 0) (2, 2), 
    Mark_Zero (2, 2) (4, 1) (2, 2), Mark_Zero (2, 2) (4, 3) (2, 2), Mark_Zero (2, 2) (4, 4) (2, 2), Mark_Zero (2, 2) (4, 5) (2, 2), 
    Mark_Zero (2, 2) (4, 6) (2, 2), Mark_Zero (2, 2) (4, 7) (2, 2), Mark_Zero (2, 2) (4, 8) (2, 2), Mark_Zero (2, 2) (5, 0) (2, 2), 
    Mark_Zero (2, 2) (5, 1) (2, 2), Mark_Zero (2, 2) (5, 3) (2, 2), Mark_Zero (2, 2) (5, 4) (2, 2), Mark_Zero (2, 2) (5, 5) (2, 2), 
    Mark_Zero (2, 2) (5, 6) (2, 2), Mark_Zero (2, 2) (5, 7) (2, 2), Mark_Zero (2, 2) (5, 8) (2, 2), Mark_Zero (2, 2) (6, 0) (2, 2), 
    Mark_Zero (2, 2) (6, 1) (2, 2), Mark_Zero (2, 2) (6, 3) (2, 2), Mark_Zero (2, 2) (6, 4) (2, 2), Mark_Zero (2, 2) (6, 6) (2, 2), 
    Mark_Zero (2, 2) (6, 7) (2, 2), Mark_Zero (2, 2) (6, 8) (2, 2), Mark_Zero (2, 2) (7, 0) (2, 2), Mark_Zero (2, 2) (7, 1) (2, 2), 
    Mark_Zero (2, 2) (7, 4) (2, 2), Mark_Zero (2, 2) (7, 5) (2, 2), Mark_Zero (2, 2) (7, 6) (2, 2), Mark_Zero (2, 2) (7, 7) (2, 2), 
    Mark_Zero (2, 2) (7, 8) (2, 2), Mark_Zero (2, 2) (8, 1) (2, 2), Mark_Zero (2, 2) (8, 3) (2, 2), Mark_Zero (2, 2) (8, 4) (2, 2), 
    Mark_Zero (2, 2) (8, 5) (2, 2), Mark_Zero (2, 2) (8, 6) (2, 2), Mark_Zero (2, 2) (8, 7) (2, 2), Mark_Zero (2, 2) (8, 8) (2, 2), 
    Mark_Zero (4, 8) (0, 0) (4, 8), Mark_Zero (4, 8) (0, 1) (4, 8), Mark_Zero (4, 8) (0, 2) (4, 8), Mark_Zero (4, 8) (0, 4) (4, 8), 
    Mark_Zero (4, 8) (0, 5) (4, 8), Mark_Zero (4, 8) (0, 6) (4, 8), Mark_Zero (4, 8) (0, 7) (4, 8), Mark_Zero (4, 8) (1, 0) (4, 8), 
    Mark_Zero (4, 8) (1, 2) (4, 8), Mark_Zero (4, 8) (1, 3) (4, 8), Mark_Zero (4, 8) (1, 4) (4, 8), Mark_Zero (4, 8) (1, 5) (4, 8), 
    Mark_Zero (4, 8) (1, 6) (4, 8), Mark_Zero (4, 8) (1, 7) (4, 8), Mark_Zero (4, 8) (2, 0) (4, 8), Mark_Zero (4, 8) (2, 1) (4, 8), 
    Mark_Zero (4, 8) (2, 3) (4, 8), Mark_Zero (4, 8) (2, 4) (4, 8), Mark_Zero (4, 8) (2, 5) (4, 8), Mark_Zero (4, 8) (2, 7) (4, 8), 
    Mark_Zero (4, 8) (3, 0) (4, 8), Mark_Zero (4, 8) (3, 1) (4, 8), Mark_Zero (4, 8) (3, 2) (4, 8), Mark_Zero (4, 8) (3, 3) (4, 8), 
    Mark_Zero (4, 8) (3, 4) (4, 8), Mark_Zero (4, 8) (3, 5) (4, 8), Mark_Zero (4, 8) (3, 6) (4, 8), Mark_Zero (4, 8) (5, 0) (4, 8), 
    Mark_Zero (4, 8) (5, 1) (4, 8), Mark_Zero (4, 8) (5, 2) (4, 8), Mark_Zero (4, 8) (5, 3) (4, 8), Mark_Zero (4, 8) (5, 4) (4, 8), 
    Mark_Zero (4, 8) (5, 5) (4, 8), Mark_Zero (4, 8) (5, 7) (4, 8), Mark_Zero (4, 8) (6, 0) (4, 8), Mark_Zero (4, 8) (6, 1) (4, 8), 
    Mark_Zero (4, 8) (6, 2) (4, 8), Mark_Zero (4, 8) (6, 3) (4, 8), Mark_Zero (4, 8) (6, 4) (4, 8), Mark_Zero (4, 8) (6, 5) (4, 8), 
    Mark_Zero (4, 8) (6, 6) (4, 8), Mark_Zero (4, 8) (6, 7) (4, 8), Mark_Zero (4, 8) (7, 0) (4, 8), Mark_Zero (4, 8) (7, 1) (4, 8), 
    Mark_Zero (4, 8) (7, 2) (4, 8), Mark_Zero (4, 8) (7, 3) (4, 8), Mark_Zero (4, 8) (7, 4) (4, 8), Mark_Zero (4, 8) (7, 5) (4, 8), 
    Mark_Zero (4, 8) (7, 7) (4, 8), Mark_Zero (4, 8) (8, 1) (4, 8), Mark_Zero (4, 8) (8, 2) (4, 8), Mark_Zero (4, 8) (8, 3) (4, 8), 
    Mark_Zero (4, 8) (8, 4) (4, 8), Mark_Zero (4, 8) (8, 5) (4, 8), Mark_Zero (4, 8) (8, 6) (4, 8), Mark_Zero (4, 8) (8, 7) (4, 8), 
    Mark_Zero (6, 5) (0, 0) (6, 5), Mark_Zero (6, 5) (0, 1) (6, 5), Mark_Zero (6, 5) (0, 2) (6, 5), Mark_Zero (6, 5) (0, 4) (6, 5), 
    Mark_Zero (6, 5) (0, 6) (6, 5), Mark_Zero (6, 5) (0, 7) (6, 5), Mark_Zero (6, 5) (0, 8) (6, 5), Mark_Zero (6, 5) (1, 0) (6, 5), 
    Mark_Zero (6, 5) (1, 2) (6, 5), Mark_Zero (6, 5) (1, 3) (6, 5), Mark_Zero (6, 5) (1, 4) (6, 5), Mark_Zero (6, 5) (1, 6) (6, 5), 
    Mark_Zero (6, 5) (1, 7) (6, 5), Mark_Zero (6, 5) (1, 8) (6, 5), Mark_Zero (6, 5) (2, 0) (6, 5), Mark_Zero (6, 5) (2, 1) (6, 5), 
    Mark_Zero (6, 5) (2, 4) (6, 5), Mark_Zero (6, 5) (2, 6) (6, 5), Mark_Zero (6, 5) (2, 7) (6, 5), Mark_Zero (6, 5) (2, 8) (6, 5), 
    Mark_Zero (6, 5) (3, 0) (6, 5), Mark_Zero (6, 5) (3, 1) (6, 5), Mark_Zero (6, 5) (3, 2) (6, 5), Mark_Zero (6, 5) (3, 3) (6, 5), 
    Mark_Zero (6, 5) (3, 4) (6, 5), Mark_Zero (6, 5) (3, 6) (6, 5), Mark_Zero (6, 5) (3, 8) (6, 5), Mark_Zero (6, 5) (4, 0) (6, 5), 
    Mark_Zero (6, 5) (4, 1) (6, 5), Mark_Zero (6, 5) (4, 2) (6, 5), Mark_Zero (6, 5) (4, 3) (6, 5), Mark_Zero (6, 5) (4, 4) (6, 5), 
    Mark_Zero (6, 5) (4, 6) (6, 5), Mark_Zero (6, 5) (4, 7) (6, 5), Mark_Zero (6, 5) (5, 0) (6, 5), Mark_Zero (6, 5) (5, 1) (6, 5), 
    Mark_Zero (6, 5) (5, 2) (6, 5), Mark_Zero (6, 5) (5, 3) (6, 5), Mark_Zero (6, 5) (5, 6) (6, 5), Mark_Zero (6, 5) (5, 7) (6, 5), 
    Mark_Zero (6, 5) (5, 8) (6, 5), Mark_Zero (6, 5) (7, 0) (6, 5), Mark_Zero (6, 5) (7, 1) (6, 5), Mark_Zero (6, 5) (7, 2) (6, 5), 
    Mark_Zero (6, 5) (7, 3) (6, 5), Mark_Zero (6, 5) (7, 4) (6, 5), Mark_Zero (6, 5) (7, 7) (6, 5), Mark_Zero (6, 5) (7, 8) (6, 5), 
    Mark_Zero (6, 5) (8, 1) (6, 5), Mark_Zero (6, 5) (8, 2) (6, 5), Mark_Zero (6, 5) (8, 3) (6, 5), Mark_Zero (6, 5) (8, 4) (6, 5), 
    Mark_Zero (6, 5) (8, 6) (6, 5), Mark_Zero (6, 5) (8, 7) (6, 5), Mark_Zero (6, 5) (8, 8) (6, 5), Activate (8, 8), 
    Activate (8, 7), Activate (7, 5), Activate (4, 6), Activate (6, 2), 
    Mark_Zero (8, 8) (0, 1) (8, 8), Mark_Zero (8, 8) (0, 2) (8, 8), Mark_Zero (8, 8) (0, 4) (8, 8), Mark_Zero (8, 8) (0, 5) (8, 8), 
    Mark_Zero (8, 8) (0, 6) (8, 8), Mark_Zero (8, 8) (0, 7) (8, 8), Mark_Zero (4, 3) (1, 0) (8, 8), Mark_Zero (8, 8) (1, 3) (8, 8), 
    Mark_Zero (0, 0) (1, 8) (8, 8), Mark_Zero (4, 3) (2, 0) (8, 8), Mark_Zero (8, 8) (2, 3) (8, 8), Mark_Zero (0, 0) (2, 8) (8, 8), 
    Mark_Zero (4, 3) (3, 0) (8, 8), Mark_Zero (8, 8) (3, 3) (8, 8), Mark_Zero (0, 0) (3, 8) (8, 8), Mark_Zero (0, 0) (4, 1) (8, 8), 
    Mark_Zero (0, 0) (4, 2) (8, 8), Mark_Zero (0, 0) (4, 4) (8, 8), Mark_Zero (0, 0) (4, 5) (8, 8), Mark_Zero (0, 0) (4, 6) (8, 8), 
    Mark_Zero (0, 0) (4, 7) (8, 8), Mark_Zero (4, 3) (5, 0) (8, 8), Mark_Zero (8, 8) (5, 3) (8, 8), Mark_Zero (0, 0) (5, 8) (8, 8), 
    Mark_Zero (4, 3) (6, 0) (8, 8), Mark_Zero (8, 8) (6, 3) (8, 8), Mark_Zero (0, 0) (6, 8) (8, 8), Mark_Zero (4, 3) (7, 0) (8, 8), 
    Mark_Zero (8, 8) (7, 3) (8, 8), Mark_Zero (0, 0) (7, 8) (8, 8), Mark_Zero (4, 3) (8, 1) (8, 8), Mark_Zero (4, 3) (8, 2) (8, 8), 
    Mark_Zero (4, 3) (8, 4) (8, 8), Mark_Zero (4, 3) (8, 5) (8, 8), Mark_Zero (4, 3) (8, 6) (8, 8), Mark_Zero (4, 3) (8, 7) (8, 8), 
    Mark_Zero (1, 7) (0, 0) (8, 7), Mark_Zero (8, 1) (0, 7) (8, 7), Mark_Zero (1, 7) (0, 8) (8, 7), Mark_Zero (1, 7) (2, 0) (8, 7), 
    Mark_Zero (8, 1) (2, 7) (8, 7), Mark_Zero (8, 1) (3, 2) (8, 7), Mark_Zero (8, 1) (3, 3) (8, 7), Mark_Zero (8, 1) (3, 4) (8, 7), 
    Mark_Zero (8, 1) (3, 5) (8, 7), Mark_Zero (8, 1) (3, 6) (8, 7), Mark_Zero (8, 1) (3, 8) (8, 7), Mark_Zero (1, 7) (4, 0) (8, 7), 
    Mark_Zero (1, 7) (4, 3) (8, 7), Mark_Zero (8, 1) (4, 7) (8, 7), Mark_Zero (1, 7) (5, 0) (8, 7), Mark_Zero (8, 1) (5, 7) (8, 7), 
    Mark_Zero (1, 7) (6, 0) (8, 7), Mark_Zero (8, 1) (6, 7) (8, 7), Mark_Zero (1, 7) (7, 0) (8, 7), Mark_Zero (8, 1) (7, 7) (8, 7), 
    Mark_Zero (1, 7) (8, 2) (8, 7), Mark_Zero (1, 7) (8, 3) (8, 7), Mark_Zero (1, 7) (8, 4) (8, 7), Mark_Zero (1, 7) (8, 5) (8, 7), 
    Mark_Zero (1, 7) (8, 6) (8, 7), Mark_Zero (1, 7) (8, 8) (8, 7), Mark_Zero (1, 6) (0, 0) (4, 6), Mark_Zero (4, 6) (0, 1) (4, 6), 
    Mark_Zero (1, 8) (0, 6) (4, 6), Mark_Zero (4, 6) (1, 0) (4, 6), Mark_Zero (4, 6) (1, 2) (4, 6), Mark_Zero (4, 6) (1, 3) (4, 6), 
    Mark_Zero (4, 6) (1, 4) (4, 6), Mark_Zero (4, 6) (1, 5) (4, 6), Mark_Zero (4, 6) (1, 7) (4, 6), Mark_Zero (4, 6) (2, 1) (4, 6), 
    Mark_Zero (1, 8) (2, 6) (4, 6), Mark_Zero (4, 6) (3, 1) (4, 6), Mark_Zero (1, 8) (3, 6) (4, 6), Mark_Zero (4, 6) (5, 1) (4, 6), 
    Mark_Zero (1, 8) (5, 6) (4, 6), Mark_Zero (4, 6) (6, 1) (4, 6), Mark_Zero (1, 8) (6, 6) (4, 6), Mark_Zero (4, 6) (7, 1) (4, 6), 
    Mark_Zero (1, 8) (7, 6) (4, 6), Mark_Zero (4, 6) (8, 1) (4, 6), Mark_Zero (1, 6) (8, 3) (4, 6), Mark_Zero (1, 8) (8, 6) (4, 6), 
    Mark_Zero (4, 6) (8, 7) (4, 6), Mark_Zero (3, 5) (0, 2) (6, 2), Mark_Zero (2, 7) (0, 5) (6, 2), Mark_Zero (6, 2) (0, 7) (6, 2), 
    Mark_Zero (3, 5) (1, 2) (6, 2), Mark_Zero (2, 7) (1, 5) (6, 2), Mark_Zero (6, 2) (1, 7) (6, 2), Mark_Zero (3, 5) (2, 0) (6, 2), 
    Mark_Zero (3, 5) (2, 1) (6, 2), Mark_Zero (3, 5) (2, 3) (6, 2), Mark_Zero (3, 5) (2, 4) (6, 2), Mark_Zero (3, 5) (2, 6) (6, 2), 
    Mark_Zero (3, 5) (2, 8) (6, 2), Mark_Zero (6, 2) (3, 0) (6, 2), Mark_Zero (6, 2) (3, 1) (6, 2), Mark_Zero (6, 2) (3, 3) (6, 2), 
    Mark_Zero (6, 2) (3, 4) (6, 2), Mark_Zero (6, 2) (3, 6) (6, 2), Mark_Zero (6, 2) (3, 8) (6, 2), Mark_Zero (3, 5) (4, 2) (6, 2), 
    Mark_Zero (2, 7) (4, 5) (6, 2), Mark_Zero (6, 2) (4, 7) (6, 2), Mark_Zero (3, 5) (5, 2) (6, 2), Mark_Zero (2, 7) (5, 5) (6, 2), 
    Mark_Zero (6, 2) (5, 7) (6, 2), Mark_Zero (2, 7) (6, 0) (6, 2), Mark_Zero (2, 7) (6, 1) (6, 2), Mark_Zero (2, 7) (6, 3) (6, 2), 
    Mark_Zero (2, 7) (6, 4) (6, 2), Mark_Zero (2, 7) (6, 6) (6, 2), Mark_Zero (2, 7) (6, 8) (6, 2), Mark_Zero (3, 5) (7, 2) (6, 2), 
    Mark_Zero (2, 7) (7, 5) (6, 2), Mark_Zero (6, 2) (8, 1) (6, 2), Mark_Zero (3, 5) (8, 2) (6, 2), Mark_Zero (2, 7) (8, 5) (6, 2), 
    Mark_Zero (6, 2) (8, 7) (6, 2), Activate (5, 3), Activate (6, 3), Mark_Zero (3, 0) (0, 1) (8, 7), 
    Mark_Zero (3, 0) (1, 2) (8, 7), Mark_Zero (3, 0) (1, 3) (8, 7), Mark_Zero (3, 0) (1, 4) (8, 7), Mark_Zero (3, 0) (1, 5) (8, 7), 
    Mark_Zero (3, 0) (1, 6) (8, 7), Mark_Zero (3, 0) (1, 8) (8, 7), Mark_Zero (3, 0) (2, 1) (8, 7), Mark_Zero (8, 1) (2, 5) (8, 7), 
    Mark_Zero (3, 0) (4, 1) (8, 7), Mark_Zero (3, 0) (4, 6) (8, 7), Mark_Zero (3, 0) (5, 1) (8, 7), Mark_Zero (3, 0) (6, 1) (8, 7), 
    Mark_Zero (3, 0) (7, 1) (8, 7), Mark_Zero (6, 2) (1, 0) (6, 2), Mark_Zero (3, 2) (0, 0) (6, 3), Mark_Zero (3, 2) (0, 1) (6, 3), 
    Mark_Zero (3, 2) (0, 4) (6, 3), Mark_Zero (3, 2) (0, 6) (6, 3), Mark_Zero (3, 2) (0, 8) (6, 3), Mark_Zero (6, 3) (1, 0) (6, 3), 
    Mark_Zero (3, 2) (1, 3) (6, 3), Mark_Zero (0, 7) (1, 5) (6, 3), Mark_Zero (6, 3) (1, 7) (6, 3), Mark_Zero (6, 3) (3, 0) (6, 3), 
    Mark_Zero (6, 3) (3, 1) (6, 3), Mark_Zero (6, 3) (3, 4) (6, 3), Mark_Zero (6, 3) (3, 6) (6, 3), Mark_Zero (6, 3) (3, 8) (6, 3), 
    Mark_Zero (3, 2) (4, 0) (6, 3), Mark_Zero (3, 2) (4, 3) (6, 3), Mark_Zero (0, 7) (4, 5) (6, 3), Mark_Zero (6, 3) (4, 7) (6, 3), 
    Mark_Zero (3, 2) (5, 3) (6, 3), Mark_Zero (0, 7) (5, 5) (6, 3), Mark_Zero (6, 3) (5, 7) (6, 3), Mark_Zero (0, 7) (6, 0) (6, 3), 
    Mark_Zero (0, 7) (6, 1) (6, 3), Mark_Zero (0, 7) (6, 4) (6, 3), Mark_Zero (0, 7) (6, 6) (6, 3), Mark_Zero (0, 7) (6, 8) (6, 3), 
    Mark_Zero (3, 2) (7, 3) (6, 3), Mark_Zero (0, 7) (7, 5) (6, 3), Mark_Zero (6, 3) (7, 7) (6, 3), Mark_Zero (6, 3) (8, 1) (6, 3), 
    Mark_Zero (3, 2) (8, 3) (6, 3), Mark_Zero (0, 7) (8, 5) (6, 3), Mark_Zero (6, 3) (8, 7) (6, 3), Mark_Zero (3, 2) (8, 8) (6, 3), 
    Activate (7, 2), Mark_Zero (4, 3) (3, 1) (8, 8), Mark_Zero (8, 8) (6, 7) (8, 8), Mark_Zero (5, 3) (1, 7) (5, 3), 
    Mark_Zero (4, 0) (6, 7) (5, 3), Mark_Zero (5, 3) (8, 7) (5, 3), Mark_Zero (7, 2) (0, 0) (7, 2), Mark_Zero (7, 2) (0, 1) (7, 2), 
    Mark_Zero (7, 2) (0, 4) (7, 2), Mark_Zero (7, 2) (0, 8) (7, 2), Mark_Zero (7, 2) (1, 0) (7, 2), Mark_Zero (7, 2) (1, 3) (7, 2), 
    Mark_Zero (3, 3) (2, 0) (7, 2), Mark_Zero (3, 3) (2, 1) (7, 2), Mark_Zero (3, 3) (2, 4) (7, 2), Mark_Zero (3, 3) (2, 6) (7, 2), 
    Mark_Zero (3, 3) (2, 8) (7, 2), Mark_Zero (7, 2) (3, 0) (7, 2), Mark_Zero (7, 2) (3, 1) (7, 2), Mark_Zero (7, 2) (3, 6) (7, 2), 
    Mark_Zero (7, 2) (3, 8) (7, 2), Mark_Zero (7, 2) (4, 0) (7, 2), Mark_Zero (7, 2) (4, 1) (7, 2), Mark_Zero (7, 2) (4, 3) (7, 2), 
    Mark_Zero (7, 2) (4, 7) (7, 2), Mark_Zero (7, 2) (6, 0) (7, 2), Mark_Zero (7, 2) (6, 1) (7, 2), Mark_Zero (7, 2) (6, 3) (7, 2), 
    Mark_Zero (7, 2) (6, 4) (7, 2), Mark_Zero (7, 2) (6, 8) (7, 2), Mark_Zero (3, 3) (7, 0) (7, 2), Mark_Zero (3, 3) (7, 1) (7, 2), 
    Mark_Zero (3, 3) (7, 5) (7, 2), Mark_Zero (3, 3) (7, 6) (7, 2), Mark_Zero (3, 3) (7, 8) (7, 2), Mark_Zero (7, 2) (8, 1) (7, 2), 
    Mark_Zero (7, 2) (8, 3) (7, 2), Mark_Zero (7, 2) (8, 8) (7, 2), Activate (7, 4), Mark_Zero (5, 5) (3, 3) (7, 5), 
    Mark_Zero (5, 5) (7, 2) (7, 5), Mark_Zero (2, 7) (7, 3) (6, 2), Mark_Zero (7, 4) (0, 0) (7, 4), Mark_Zero (7, 4) (0, 1) (7, 4), 
    Mark_Zero (7, 4) (0, 5) (7, 4), Mark_Zero (7, 4) (0, 7) (7, 4), Mark_Zero (7, 4) (0, 8) (7, 4), Mark_Zero (7, 4) (1, 2) (7, 4), 
    Mark_Zero (7, 4) (1, 3) (7, 4), Mark_Zero (0, 2) (1, 4) (7, 4), Mark_Zero (7, 4) (2, 0) (7, 4), Mark_Zero (7, 4) (2, 1) (7, 4), 
    Mark_Zero (7, 4) (2, 5) (7, 4), Mark_Zero (7, 4) (2, 8) (7, 4), Mark_Zero (7, 4) (3, 0) (7, 4), Mark_Zero (7, 4) (3, 1) (7, 4), 
    Mark_Zero (7, 4) (3, 6) (7, 4), Mark_Zero (7, 4) (3, 8) (7, 4), Mark_Zero (7, 4) (4, 0) (7, 4), Mark_Zero (7, 4) (4, 2) (7, 4), 
    Mark_Zero (0, 2) (4, 4) (7, 4), Mark_Zero (7, 4) (5, 2) (7, 4), Mark_Zero (7, 4) (5, 3) (7, 4), Mark_Zero (0, 2) (5, 4) (7, 4), 
    Mark_Zero (7, 4) (6, 3) (7, 4), Mark_Zero (0, 2) (6, 4) (7, 4), Mark_Zero (7, 4) (6, 7) (7, 4), Mark_Zero (7, 4) (8, 2) (7, 4), 
    Mark_Zero (0, 2) (8, 4) (7, 4), Mark_Zero (7, 4) (8, 8) (7, 4), Activate (7, 3), Activate (7, 7), 
    Activate (7, 6), Mark_Zero (3, 3) (1, 4) (7, 2), Mark_Zero (3, 3) (4, 4) (7, 2), Mark_Zero (3, 3) (5, 4) (7, 2), 
    Mark_Zero (3, 3) (8, 4) (7, 2), Mark_Zero (5, 4) (0, 0) (7, 3), Mark_Zero (5, 4) (0, 1) (7, 3), Mark_Zero (5, 4) (0, 5) (7, 3), 
    Mark_Zero (5, 4) (0, 6) (7, 3), Mark_Zero (5, 4) (0, 7) (7, 3), Mark_Zero (5, 4) (0, 8) (7, 3), Mark_Zero (5, 4) (1, 2) (7, 3), 
    Mark_Zero (5, 4) (1, 3) (7, 3), Mark_Zero (5, 4) (2, 3) (7, 3), Mark_Zero (5, 4) (2, 7) (7, 3), Mark_Zero (5, 4) (3, 0) (7, 3), 
    Mark_Zero (5, 4) (3, 1) (7, 3), Mark_Zero (5, 4) (3, 2) (7, 3), Mark_Zero (5, 4) (3, 5) (7, 3), Mark_Zero (5, 4) (3, 6) (7, 3), 
    Mark_Zero (5, 4) (3, 8) (7, 3), Mark_Zero (5, 4) (4, 0) (7, 3), Mark_Zero (5, 4) (4, 2) (7, 3), Mark_Zero (5, 4) (4, 3) (7, 3), 
    Mark_Zero (7, 3) (5, 0) (7, 3), Mark_Zero (7, 3) (5, 1) (7, 3), Mark_Zero (7, 3) (5, 5) (7, 3), Mark_Zero (7, 3) (5, 7) (7, 3), 
    Mark_Zero (7, 3) (5, 8) (7, 3), Mark_Zero (5, 4) (6, 2) (7, 3), Mark_Zero (5, 4) (6, 3) (7, 3), Mark_Zero (5, 4) (6, 7) (7, 3), 
    Mark_Zero (5, 4) (7, 0) (7, 3), Mark_Zero (5, 4) (7, 1) (7, 3), Mark_Zero (5, 4) (7, 5) (7, 3), Mark_Zero (5, 4) (7, 6) (7, 3), 
    Mark_Zero (5, 4) (7, 7) (7, 3), Mark_Zero (5, 4) (7, 8) (7, 3), Mark_Zero (5, 4) (8, 2) (7, 3), Mark_Zero (5, 4) (8, 3) (7, 3), 
    Mark_Zero (5, 4) (8, 8) (7, 3), Mark_Zero (7, 7) (0, 0) (7, 7), Mark_Zero (4, 2) (0, 5) (7, 7), Mark_Zero (4, 2) (0, 7) (7, 7), 
    Mark_Zero (7, 7) (0, 8) (7, 7), Mark_Zero (0, 4) (2, 5) (7, 7), Mark_Zero (0, 4) (2, 7) (7, 7), Mark_Zero (0, 4) (3, 0) (7, 7), 
    Mark_Zero (4, 2) (3, 4) (7, 7), Mark_Zero (0, 4) (3, 5) (7, 7), Mark_Zero (0, 4) (3, 8) (7, 7), Mark_Zero (7, 7) (4, 0) (7, 7), 
    Mark_Zero (7, 7) (4, 3) (7, 7), Mark_Zero (4, 2) (5, 3) (7, 7), Mark_Zero (4, 2) (6, 3) (7, 7), Mark_Zero (2, 3) (7, 0) (7, 7), 
    Mark_Zero (2, 3) (7, 1) (7, 7), Mark_Zero (2, 3) (7, 8) (7, 7), Mark_Zero (7, 7) (8, 3) (7, 7), Mark_Zero (7, 6) (0, 0) (7, 6), 
    Mark_Zero (7, 6) (0, 5) (7, 6), Mark_Zero (3, 4) (0, 6) (7, 6), Mark_Zero (7, 6) (0, 8) (7, 6), Mark_Zero (7, 6) (1, 0) (7, 6), 
    Mark_Zero (7, 6) (1, 3) (7, 6), Mark_Zero (7, 6) (1, 4) (7, 6), Mark_Zero (3, 4) (1, 6) (7, 6), Mark_Zero (7, 6) (1, 7) (7, 6), 
    Mark_Zero (3, 4) (1, 8) (7, 6), Mark_Zero (7, 6) (2, 3) (7, 6), Mark_Zero (7, 6) (2, 5) (7, 6), Mark_Zero (3, 4) (2, 6) (7, 6), 
    Mark_Zero (7, 6) (2, 7) (7, 6), Mark_Zero (7, 6) (3, 0) (7, 6), Mark_Zero (7, 6) (3, 1) (7, 6), Mark_Zero (7, 6) (3, 5) (7, 6), 
    Mark_Zero (7, 6) (3, 8) (7, 6), Mark_Zero (3, 4) (4, 1) (7, 6), Mark_Zero (7, 6) (4, 2) (7, 6), Mark_Zero (7, 6) (4, 3) (7, 6), 
    Mark_Zero (7, 6) (4, 4) (7, 6), Mark_Zero (3, 4) (4, 6) (7, 6), Mark_Zero (7, 6) (4, 7) (7, 6), Mark_Zero (7, 6) (5, 0) (7, 6), 
    Mark_Zero (7, 6) (5, 1) (7, 6), Mark_Zero (7, 6) (5, 2) (7, 6), Mark_Zero (7, 6) (5, 5) (7, 6), Mark_Zero (7, 6) (5, 7) (7, 6), 
    Mark_Zero (7, 6) (5, 8) (7, 6), Mark_Zero (7, 6) (6, 3) (7, 6), Mark_Zero (7, 6) (6, 4) (7, 6), Mark_Zero (3, 4) (6, 6) (7, 6), 
    Mark_Zero (7, 6) (6, 7) (7, 6), Mark_Zero (7, 6) (8, 1) (7, 6), Mark_Zero (7, 6) (8, 3) (7, 6), Mark_Zero (7, 6) (8, 4) (7, 6), 
    Mark_Zero (3, 4) (8, 6) (7, 6), Mark_Zero (7, 6) (8, 7) (7, 6), Mark_Zero (8, 8) (3, 4) (8, 8), Mark_Zero (8, 8) (7, 6) (8, 8), 
    Mark_Zero (6, 3) (2, 4) (6, 3), Mark_Zero (6, 3) (7, 0) (6, 3), Mark_Zero (6, 3) (7, 8) (6, 3), Mark_Zero (3, 3) (4, 6) (7, 2), 
    Mark_Zero (3, 3) (5, 6) (7, 2), Mark_Zero (0, 2) (1, 6) (7, 4), Mark_Zero (7, 4) (4, 5) (7, 4), Mark_Zero (0, 2) (4, 6) (7, 4), 
    Mark_Zero (7, 4) (4, 7) (7, 4), Mark_Zero (0, 2) (5, 0) (7, 4), Mark_Zero (0, 2) (5, 1) (7, 4), Mark_Zero (0, 2) (5, 5) (7, 4), 
    Mark_Zero (0, 2) (5, 6) (7, 4), Mark_Zero (0, 2) (5, 7) (7, 4), Mark_Zero (0, 2) (5, 8) (7, 4), Mark_Zero (0, 2) (6, 6) (7, 4), 
    Mark_Zero (0, 2) (8, 6) (7, 4), Mark_Zero (5, 4) (1, 6) (7, 3), Mark_Zero (5, 4) (2, 0) (7, 3), Mark_Zero (5, 4) (2, 1) (7, 3), 
    Mark_Zero (5, 4) (2, 6) (7, 3), Mark_Zero (5, 4) (2, 8) (7, 3), Mark_Zero (5, 4) (4, 6) (7, 3), Mark_Zero (5, 4) (4, 7) (7, 3), 
    Mark_Zero (5, 4) (6, 0) (7, 3), Mark_Zero (5, 4) (6, 6) (7, 3), Mark_Zero (5, 4) (6, 8) (7, 3), Mark_Zero (5, 4) (8, 6) (7, 3), 
    Mark_Zero (5, 4) (8, 7) (7, 3), Mark_Zero (0, 4) (2, 6) (7, 7), Mark_Zero (4, 2) (3, 6) (7, 7), Mark_Zero (2, 3) (4, 4) (7, 7), 
    Mark_Zero (4, 2) (6, 4) (7, 7), Activate (1, 2), Mark_Zero (8, 8) (5, 2) (8, 8), Mark_Zero (6, 1) (5, 4) (7, 5), 
    Mark_Zero (6, 1) (7, 3) (7, 5), Mark_Zero (6, 3) (5, 2) (6, 3), Mark_Zero (0, 7) (7, 1) (6, 3), Mark_Zero (4, 2) (0, 1) (7, 7), 
    Mark_Zero (0, 6) (2, 0) (1, 2), Mark_Zero (0, 6) (2, 1) (1, 2), Mark_Zero (0, 6) (2, 5) (1, 2), Mark_Zero (0, 6) (2, 7) (1, 2), 
    Mark_Zero (0, 6) (2, 8) (1, 2), Mark_Zero (0, 6) (3, 5) (1, 2), Activate (6, 4), Mark_Zero (1, 8) (0, 2) (4, 6), 
    Mark_Zero (2, 7) (5, 3) (6, 2), Mark_Zero (1, 3) (4, 2) (5, 3), Mark_Zero (1, 3) (7, 7) (5, 3), Mark_Zero (6, 3) (2, 6) (6, 3), 
    Mark_Zero (7, 4) (1, 8) (7, 4), Mark_Zero (7, 4) (4, 1) (7, 4), Mark_Zero (5, 4) (1, 7) (7, 3), Mark_Zero (4, 2) (5, 7) (7, 7), 
    Mark_Zero (1, 2) (0, 0) (1, 2), Mark_Zero (8, 2) (0, 1) (1, 2), Mark_Zero (2, 6) (4, 3) (1, 2), Mark_Zero (6, 4) (0, 1) (6, 4), 
    Mark_Zero (1, 5) (0, 2) (6, 4), Mark_Zero (1, 5) (0, 4) (6, 4), Mark_Zero (5, 1) (0, 5) (6, 4), Mark_Zero (5, 1) (0, 7) (6, 4), 
    Mark_Zero (6, 4) (1, 0) (6, 4), Mark_Zero (6, 4) (1, 2) (6, 4), Mark_Zero (6, 4) (1, 3) (6, 4), Mark_Zero (6, 4) (1, 6) (6, 4), 
    Mark_Zero (6, 4) (1, 7) (6, 4), Mark_Zero (6, 4) (1, 8) (6, 4), Mark_Zero (6, 4) (2, 1) (6, 4), Mark_Zero (1, 5) (2, 4) (6, 4), 
    Mark_Zero (5, 1) (2, 5) (6, 4), Mark_Zero (5, 1) (2, 7) (6, 4), Mark_Zero (6, 4) (3, 0) (6, 4), Mark_Zero (6, 4) (3, 1) (6, 4), 
    Mark_Zero (5, 1) (3, 2) (6, 4), Mark_Zero (1, 5) (3, 4) (6, 4), Mark_Zero (5, 1) (3, 5) (6, 4), Mark_Zero (6, 4) (4, 1) (6, 4), 
    Mark_Zero (5, 1) (4, 5) (6, 4), Mark_Zero (6, 4) (4, 6) (6, 4), Mark_Zero (1, 5) (5, 0) (6, 4), Mark_Zero (1, 5) (5, 2) (6, 4), 
    Mark_Zero (1, 5) (5, 3) (6, 4), Mark_Zero (1, 5) (5, 4) (6, 4), Mark_Zero (1, 5) (5, 6) (6, 4), Mark_Zero (1, 5) (5, 7) (6, 4), 
    Mark_Zero (1, 5) (5, 8) (6, 4), Mark_Zero (5, 1) (6, 0) (6, 4), Mark_Zero (5, 1) (6, 2) (6, 4), Mark_Zero (5, 1) (6, 3) (6, 4), 
    Mark_Zero (5, 1) (6, 6) (6, 4), Mark_Zero (5, 1) (6, 7) (6, 4), Mark_Zero (5, 1) (6, 8) (6, 4), Mark_Zero (6, 4) (7, 1) (6, 4), 
    Mark_Zero (1, 5) (7, 3) (6, 4), Mark_Zero (1, 5) (7, 4) (6, 4), Mark_Zero (5, 1) (7, 5) (6, 4), Mark_Zero (1, 5) (7, 6) (6, 4), 
    Mark_Zero (6, 4) (8, 1) (6, 4), Mark_Zero (5, 1) (8, 5) (6, 4), Mark_Zero (6, 4) (8, 7) (6, 4), Mark_Zero (8, 8) (1, 2) (8, 8), 
    Mark_Zero (8, 8) (2, 6) (8, 8), Mark_Zero (8, 1) (5, 4) (8, 7), Mark_Zero (8, 1) (7, 3) (8, 7), Mark_Zero (6, 0) (0, 4) (7, 5), 
    Mark_Zero (7, 5) (1, 0) (7, 5), Mark_Zero (7, 5) (1, 2) (7, 5), Mark_Zero (6, 0) (1, 6) (7, 5), Mark_Zero (7, 5) (1, 7) (7, 5), 
    Mark_Zero (7, 5) (3, 1) (7, 5), Mark_Zero (7, 5) (5, 0) (7, 5), Mark_Zero (6, 0) (5, 2) (7, 5), Mark_Zero (6, 0) (5, 3) (7, 5), 
    Mark_Zero (6, 0) (5, 6) (7, 5), Mark_Zero (6, 1) (7, 0) (7, 5), Mark_Zero (6, 0) (7, 4) (7, 5), Mark_Zero (7, 5) (8, 1) (7, 5), 
    Mark_Zero (4, 6) (5, 5) (4, 6), Mark_Zero (2, 7) (1, 4) (6, 2), Mark_Zero (2, 7) (7, 1) (6, 2), Mark_Zero (0, 1) (6, 0) (5, 3), 
    Mark_Zero (3, 3) (1, 5) (7, 2), Mark_Zero (7, 4) (1, 0) (7, 4), Mark_Zero (0, 2) (6, 0) (7, 4), Mark_Zero (0, 2) (6, 1) (7, 4), 
    Mark_Zero (7, 4) (8, 1) (7, 4), Mark_Zero (0, 4) (2, 1) (7, 7), Mark_Zero (0, 4) (4, 6) (7, 7), Mark_Zero (7, 6) (6, 0) (7, 6), 
    Mark_Zero (7, 6) (6, 1) (7, 6), Mark_Zero (8, 2) (0, 5) (1, 2), Mark_Zero (8, 2) (7, 5) (1, 2), Mark_Zero (5, 1) (3, 3) (6, 4), 
    Mark_Zero (5, 1) (7, 0) (6, 4), Mark_Zero (5, 1) (7, 2) (6, 4), Mark_Zero (5, 1) (7, 7) (6, 4), Mark_Zero (1, 5) (8, 4) (6, 4), 
    Activate (8, 6), Mark_Zero (8, 8) (6, 2) (8, 8), Mark_Zero (7, 5) (0, 1) (7, 5), Mark_Zero (5, 5) (8, 2) (7, 5), 
    Mark_Zero (3, 3) (8, 5) (7, 2), Mark_Zero (7, 4) (8, 5) (7, 4), Mark_Zero (8, 6) (0, 4) (8, 6), Mark_Zero (7, 1) (0, 6) (8, 6), 
    Mark_Zero (7, 8) (1, 0) (8, 6), Mark_Zero (8, 6) (1, 4) (8, 6), Mark_Zero (7, 8) (1, 7) (8, 6), Mark_Zero (8, 4) (1, 8) (8, 6), 
    Mark_Zero (8, 6) (2, 4) (8, 6), Mark_Zero (7, 8) (3, 0) (8, 6), Mark_Zero (7, 8) (3, 1) (8, 6), Mark_Zero (8, 6) (3, 3) (8, 6), 
    Mark_Zero (8, 6) (3, 8) (8, 6), Mark_Zero (7, 1) (4, 0) (8, 6), Mark_Zero (8, 4) (4, 1) (8, 6), Mark_Zero (7, 1) (4, 3) (8, 6), 
    Mark_Zero (8, 6) (4, 4) (8, 6), Mark_Zero (8, 6) (5, 3) (8, 6), Mark_Zero (8, 6) (7, 2) (8, 6), Mark_Zero (8, 6) (7, 5) (8, 6), 
    Mark_Zero (8, 4) (7, 7) (8, 6), Mark_Zero (7, 8) (8, 1) (8, 6), Mark_Zero (3, 6) (8, 2) (8, 6), Mark_Zero (0, 0) (3, 6) (8, 8), 
    Mark_Zero (0, 0) (7, 1) (8, 8), Mark_Zero (1, 7) (7, 4) (8, 7), Mark_Zero (5, 5) (8, 4) (7, 5), Mark_Zero (4, 6) (7, 0) (4, 6), 
    Mark_Zero (1, 8) (7, 3) (4, 6), Mark_Zero (4, 1) (7, 7) (4, 6), Mark_Zero (0, 8) (7, 1) (5, 3), Mark_Zero (0, 5) (7, 8) (5, 3), 
    Mark_Zero (0, 2) (1, 7) (7, 4), Mark_Zero (0, 2) (8, 7) (7, 4), Mark_Zero (5, 4) (1, 8) (7, 3), Mark_Zero (5, 4) (4, 1) (7, 3), 
    Mark_Zero (7, 3) (8, 5) (7, 3), Mark_Zero (3, 4) (0, 1) (7, 6), Mark_Zero (3, 4) (4, 0) (7, 6), Mark_Zero (3, 4) (8, 2) (7, 6), 
    Mark_Zero (3, 4) (8, 5) (7, 6), Mark_Zero (1, 2) (3, 4) (1, 2), Mark_Zero (1, 2) (7, 6) (1, 2), Mark_Zero (1, 2) (8, 4) (1, 2), 
    Mark_Zero (1, 5) (4, 4) (6, 4), Mark_Zero (3, 6) (0, 8) (8, 6), Mark_Zero (8, 4) (4, 7) (8, 6), Mark_Zero (1, 7) (4, 4) (8, 7), 
    Mark_Zero (5, 5) (8, 3) (7, 5), Mark_Zero (1, 8) (7, 2) (4, 6), Mark_Zero (4, 0) (7, 5) (5, 3), Mark_Zero (6, 3) (1, 2) (6, 3), 
    Mark_Zero (0, 7) (1, 4) (6, 3), Mark_Zero (6, 3) (8, 2) (6, 3), Mark_Zero (3, 3) (1, 6) (7, 2), Mark_Zero (3, 3) (1, 8) (7, 2), 
    Mark_Zero (4, 2) (3, 1) (7, 7), Mark_Zero (8, 4) (1, 3) (8, 6), Activate (3, 8), Mark_Zero (2, 7) (1, 3) (6, 2), 
    Mark_Zero (2, 7) (8, 3) (6, 2), Mark_Zero (0, 1) (3, 6) (5, 3), Mark_Zero (4, 2) (1, 7) (7, 7), Mark_Zero (2, 6) (3, 1) (1, 2), 
    Mark_Zero (6, 8) (0, 2) (3, 8), Mark_Zero (3, 8) (0, 5) (3, 8), Mark_Zero (2, 5) (1, 6) (3, 8), Mark_Zero (2, 5) (1, 8) (3, 8), 
    Mark_Zero (1, 4) (2, 8) (3, 8), Mark_Zero (4, 5) (3, 3) (3, 8), Mark_Zero (2, 5) (4, 1) (3, 8), Mark_Zero (1, 4) (4, 2) (3, 8), 
    Mark_Zero (2, 5) (4, 4) (3, 8), Mark_Zero (2, 5) (4, 6) (3, 8), Mark_Zero (2, 5) (5, 8) (3, 8), Mark_Zero (3, 8) (6, 0) (3, 8), 
    Mark_Zero (4, 5) (7, 2) (3, 8), Mark_Zero (6, 8) (7, 4) (3, 8), Mark_Zero (2, 5) (7, 8) (3, 8), Mark_Zero (2, 5) (8, 3) (3, 8), 
    Mark_Zero (4, 5) (8, 7) (3, 8), Mark_Zero (2, 5) (8, 8) (3, 8), Mark_Zero (8, 1) (2, 3) (8, 7), Mark_Zero (2, 7) (0, 8) (6, 2), 
    Mark_Zero (2, 7) (4, 3) (6, 2), Mark_Zero (4, 0) (6, 2) (5, 3), Mark_Zero (6, 3) (2, 8) (6, 3), Mark_Zero (2, 3) (1, 4) (7, 7), 
    Mark_Zero (0, 4) (4, 7) (7, 7), Mark_Zero (2, 3) (7, 5) (7, 7), Mark_Zero (8, 6) (6, 4) (8, 6), Mark_Zero (7, 8) (6, 6) (8, 6), 
    Mark_Zero (4, 5) (2, 3) (3, 8), Mark_Zero (4, 5) (3, 0) (3, 8), Mark_Zero (1, 4) (4, 3) (3, 8), Mark_Zero (4, 5) (7, 3) (3, 8), 
    Mark_Zero (4, 5) (7, 6) (3, 8), Mark_Zero (3, 8) (8, 5) (3, 8), Mark_Zero (0, 0) (1, 4) (8, 8), Mark_Zero (0, 0) (2, 5) (8, 8), 
    Mark_Zero (0, 0) (3, 5) (8, 8), Mark_Zero (8, 1) (0, 5) (8, 7), Mark_Zero (6, 0) (4, 6) (7, 5), Mark_Zero (2, 7) (0, 0) (6, 2), 
    Mark_Zero (2, 7) (4, 0) (6, 2), Mark_Zero (2, 7) (8, 8) (6, 2), Mark_Zero (0, 1) (2, 7) (5, 3), Mark_Zero (5, 3) (3, 0) (5, 3), 
    Mark_Zero (0, 1) (3, 5) (5, 3), Mark_Zero (5, 3) (8, 1) (5, 3), Mark_Zero (1, 3) (8, 5) (5, 3), Mark_Zero (6, 3) (2, 0) (6, 3), 
    Mark_Zero (6, 3) (2, 1) (6, 3), Mark_Zero (6, 3) (4, 4) (6, 3), Mark_Zero (7, 2) (5, 0) (7, 2), Mark_Zero (5, 4) (2, 5) (7, 3), 
    Mark_Zero (5, 4) (4, 5) (7, 3), Mark_Zero (7, 7) (6, 0) (7, 7), Mark_Zero (3, 4) (4, 5) (7, 6), Mark_Zero (3, 4) (6, 8) (7, 6), 
    Mark_Zero (2, 6) (7, 0) (1, 2), Mark_Zero (6, 4) (8, 3) (6, 4), Mark_Zero (8, 6) (6, 3) (8, 6), Mark_Zero (4, 7) (6, 4) (3, 8), 
    Mark_Zero (8, 8) (6, 4) (8, 8), Mark_Zero (5, 5) (2, 3) (7, 5), Mark_Zero (6, 0) (2, 4) (7, 5), Mark_Zero (6, 0) (4, 4) (7, 5), 
    Mark_Zero (2, 7) (4, 4) (6, 2), Mark_Zero (0, 8) (3, 1) (5, 3), Mark_Zero (5, 3) (3, 8) (5, 3), Mark_Zero (0, 8) (6, 4) (5, 3), 
    Mark_Zero (0, 7) (8, 4) (6, 3), Mark_Zero (0, 7) (8, 6) (6, 3), Mark_Zero (7, 2) (5, 8) (7, 2), Mark_Zero (7, 7) (6, 8) (7, 7), 
    Mark_Zero (4, 2) (8, 7) (7, 7), Mark_Zero (3, 4) (2, 0) (7, 6), Mark_Zero (2, 6) (7, 8) (1, 2), Mark_Zero (7, 1) (2, 6) (8, 6), 
    Mark_Zero (4, 5) (0, 4) (3, 8), Mark_Zero (4, 5) (7, 7) (3, 8), Mark_Zero (4, 5) (8, 2) (3, 8), Mark_Zero (8, 1) (0, 4) (8, 7), 
    Mark_Zero (8, 1) (4, 2) (8, 7), Mark_Zero (0, 1) (4, 4) (5, 3), Mark_Zero (0, 5) (8, 4) (5, 3), Mark_Zero (2, 3) (4, 1) (7, 7), 
    Mark_Zero (7, 7) (8, 5) (7, 7), Mark_Zero (3, 4) (2, 1) (7, 6), Mark_Zero (3, 4) (2, 8) (7, 6), Mark_Zero (6, 7) (7, 1) (1, 2), 
    Mark_Zero (8, 6) (0, 1) (8, 6), Mark_Zero (8, 6) (0, 5) (8, 6), Mark_Zero (8, 6) (6, 7) (8, 6), Mark_Zero (6, 8) (2, 4) (3, 8), 
    Mark_Zero (3, 8) (7, 5) (3, 8), Mark_Zero (1, 7) (0, 6) (8, 7), Mark_Zero (3, 0) (7, 5) (8, 7), Mark_Zero (5, 5) (3, 0) (7, 5), 
    Mark_Zero (5, 5) (7, 7) (7, 5), Mark_Zero (5, 5) (8, 7) (7, 5), Mark_Zero (2, 7) (5, 0) (6, 2), Mark_Zero (2, 7) (7, 0) (6, 2), 
    Mark_Zero (2, 7) (7, 8) (6, 2), Mark_Zero (0, 4) (2, 0) (7, 7), Mark_Zero (0, 4) (2, 8) (7, 7), Mark_Zero (4, 2) (5, 5) (7, 7), 
    Mark_Zero (4, 2) (6, 1) (7, 7), Mark_Zero (5, 1) (2, 8) (6, 4), Mark_Zero (8, 6) (3, 5) (8, 6), Mark_Zero (7, 8) (8, 5) (8, 6), 
    Mark_Zero (8, 8) (2, 4) (8, 8), Mark_Zero (0, 0) (7, 5) (8, 8), Mark_Zero (5, 5) (0, 0) (7, 5), Mark_Zero (6, 0) (5, 7) (7, 5), 
    Mark_Zero (4, 0) (2, 4) (5, 3), Mark_Zero (1, 3) (7, 0) (5, 3), Mark_Zero (5, 4) (1, 0) (7, 3), Activate (5, 7), 
    Mark_Zero (5, 7) (0, 0) (5, 7), Mark_Zero (5, 7) (0, 8) (5, 7), Mark_Zero (4, 4) (1, 0) (5, 7), Mark_Zero (2, 0) (1, 4) (5, 7), 
    Mark_Zero (2, 0) (1, 5) (5, 7), Mark_Zero (5, 0) (2, 3) (5, 7), Mark_Zero (8, 3) (2, 4) (5, 7), Mark_Zero (5, 0) (2, 5) (5, 7), 
    Mark_Zero (5, 0) (3, 2) (5, 7), Mark_Zero (5, 7) (4, 0) (5, 7), Mark_Zero (5, 0) (4, 2) (5, 7), Mark_Zero (5, 7) (4, 3) (5, 7), 
    Mark_Zero (2, 0) (5, 1) (5, 7), Mark_Zero (8, 3) (5, 2) (5, 7), Mark_Zero (2, 0) (6, 1) (5, 7), Mark_Zero (2, 0) (7, 1) (5, 7), 
    Mark_Zero (2, 0) (7, 5) (5, 7), Mark_Zero (4, 4) (8, 5) (5, 7), Mark_Zero (5, 7) (8, 6) (5, 7), Mark_Zero (5, 7) (8, 8) (5, 7), 
    Mark_Zero (7, 5) (2, 1) (7, 5), Mark_Zero (0, 8) (1, 4) (5, 3), Mark_Zero (0, 1) (4, 7) (5, 3), Mark_Zero (1, 3) (5, 2) (5, 3), 
    Mark_Zero (1, 3) (8, 2) (5, 3), Mark_Zero (6, 3) (4, 1) (6, 3), Mark_Zero (2, 3) (1, 8) (7, 7), Mark_Zero (4, 2) (8, 4) (7, 7), 
    Mark_Zero (2, 6) (1, 3) (1, 2), Mark_Zero (2, 6) (3, 0) (1, 2), Mark_Zero (2, 6) (4, 4) (1, 2), Mark_Zero (2, 6) (5, 3) (1, 2), 
    Mark_Zero (2, 6) (8, 3) (1, 2), Mark_Zero (7, 8) (2, 0) (8, 6), Mark_Zero (8, 6) (4, 2) (8, 6), Mark_Zero (7, 8) (5, 7) (8, 6), 
    Mark_Zero (2, 5) (0, 8) (3, 8), Mark_Zero (2, 5) (4, 0) (3, 8), Mark_Zero (6, 8) (7, 0) (3, 8), Mark_Zero (2, 5) (8, 4) (3, 8), 
    Mark_Zero (4, 4) (2, 1) (5, 7), Mark_Zero (5, 0) (3, 6) (5, 7), Mark_Zero (5, 0) (7, 8) (5, 7), Mark_Zero (5, 7) (8, 2) (5, 7), 
    Mark_Zero (8, 8) (6, 1) (8, 8), Mark_Zero (1, 7) (6, 8) (8, 7), Mark_Zero (5, 5) (4, 3) (7, 5), Mark_Zero (5, 5) (8, 8) (7, 5), 
    Mark_Zero (1, 6) (0, 4) (4, 6), Mark_Zero (4, 6) (0, 7) (4, 6), Mark_Zero (1, 6) (2, 4) (4, 6), Mark_Zero (1, 6) (8, 2) (4, 6), 
    Mark_Zero (4, 0) (1, 2) (5, 3), Mark_Zero (4, 0) (2, 6) (5, 3), Mark_Zero (6, 3) (4, 6) (6, 3), Mark_Zero (2, 3) (1, 0) (7, 7), 
    Mark_Zero (4, 2) (5, 6) (7, 7), Mark_Zero (2, 3) (5, 8) (7, 7), Mark_Zero (5, 2) (1, 8) (1, 2), Mark_Zero (6, 7) (4, 6) (1, 2), 
    Mark_Zero (2, 6) (4, 7) (1, 2), Mark_Zero (5, 2) (8, 6) (1, 2), Mark_Zero (2, 6) (8, 7) (1, 2), Mark_Zero (3, 6) (1, 2) (8, 6), 
    Mark_Zero (8, 6) (2, 5) (8, 6), Mark_Zero (8, 4) (2, 7) (8, 6), Mark_Zero (3, 6) (5, 2) (8, 6), Mark_Zero (3, 6) (6, 0) (8, 6), 
    Mark_Zero (4, 5) (1, 7) (3, 8), Mark_Zero (6, 8) (5, 3) (3, 8), Mark_Zero (3, 8) (6, 6) (3, 8), Mark_Zero (4, 5) (8, 1) (3, 8), 
    Mark_Zero (5, 0) (1, 3) (5, 7), Mark_Zero (8, 1) (2, 4) (8, 7), Mark_Zero (1, 8) (3, 2) (4, 6), Mark_Zero (6, 2) (8, 4) (6, 2), 
    Mark_Zero (6, 2) (8, 6) (6, 2), Mark_Zero (0, 5) (1, 0) (5, 3), Mark_Zero (0, 1) (2, 0) (5, 3), Mark_Zero (0, 1) (2, 8) (5, 3), 
    Mark_Zero (0, 1) (5, 0) (5, 3), Mark_Zero (6, 3) (1, 6) (6, 3), Mark_Zero (6, 3) (1, 8) (6, 3), Mark_Zero (3, 2) (5, 8) (6, 3), 
    Mark_Zero (2, 6) (3, 8) (1, 2), Mark_Zero (1, 2) (8, 5) (1, 2), Mark_Zero (5, 1) (4, 7) (6, 4), Mark_Zero (5, 1) (8, 2) (6, 4), 
    Mark_Zero (7, 1) (2, 8) (8, 6), Mark_Zero (3, 8) (1, 5) (3, 8), Mark_Zero (6, 8) (2, 6) (3, 8), Mark_Zero (4, 5) (3, 6) (3, 8), 
    Mark_Zero (3, 8) (5, 1) (3, 8), Mark_Zero (6, 8) (5, 2) (3, 8), Mark_Zero (2, 0) (5, 8) (5, 7), Mark_Zero (8, 8) (2, 1) (8, 8), 
    Mark_Zero (1, 7) (5, 2) (8, 7), Mark_Zero (6, 2) (4, 6) (6, 2), Mark_Zero (0, 1) (6, 8) (5, 3), Mark_Zero (0, 4) (6, 6) (7, 7), 
    Mark_Zero (0, 6) (1, 5) (1, 2), Mark_Zero (2, 6) (1, 7) (1, 2), Mark_Zero (2, 6) (6, 4) (1, 2), Mark_Zero (2, 6) (8, 1) (1, 2), 
    Mark_Zero (5, 1) (0, 6) (6, 4), Mark_Zero (5, 1) (2, 6) (6, 4), Mark_Zero (5, 0) (1, 2) (5, 7), Mark_Zero (5, 5) (0, 8) (7, 5), 
    Mark_Zero (5, 3) (1, 6) (5, 3), Mark_Zero (4, 0) (5, 5) (5, 3), Mark_Zero (4, 0) (6, 1) (5, 3), Mark_Zero (2, 6) (1, 0) (1, 2), 
    Mark_Zero (7, 5) (4, 1) (7, 5), Mark_Zero (1, 8) (6, 0) (4, 6), Mark_Zero (1, 8) (7, 5) (4, 6), Mark_Zero (5, 1) (7, 8) (6, 4), 
    Mark_Zero (8, 6) (4, 5) (8, 6), Mark_Zero (4, 5) (1, 0) (3, 8), Mark_Zero (6, 8) (7, 1) (3, 8), Mark_Zero (6, 8) (8, 6) (3, 8), 
    Mark_Zero (0, 0) (6, 6) (8, 8), Mark_Zero (5, 5) (7, 8) (7, 5), Mark_Zero (0, 8) (1, 5) (5, 3), Mark_Zero (5, 3) (1, 8) (5, 3), 
    Mark_Zero (0, 1) (5, 8) (5, 3), Mark_Zero (2, 6) (6, 0) (1, 2), Mark_Zero (5, 1) (4, 0) (6, 4), Mark_Zero (2, 0) (4, 1) (5, 7), 
    Mark_Zero (6, 0) (5, 8) (7, 5), Mark_Zero (1, 8) (2, 0) (4, 6), Mark_Zero (3, 8) (5, 0) (3, 8), Mark_Zero (2, 0) (3, 8) (5, 7), 
    Mark_Zero (1, 7) (2, 8) (8, 7), Mark_Zero (4, 1) (2, 7) (4, 6), Mark_Zero (6, 2) (1, 8) (6, 2), Mark_Zero (3, 5) (4, 1) (6, 2), 
    Mark_Zero (0, 6) (6, 8) (1, 2), Mark_Zero (4, 5) (0, 6) (3, 8), Mark_Zero (4, 5) (1, 2) (3, 8), Mark_Zero (6, 8) (2, 0) (3, 8), 
    Mark_Zero (6, 8) (3, 1) (3, 8), Mark_Zero (4, 7) (6, 1) (3, 8), Mark_Zero (5, 7) (4, 5) (5, 7), Mark_Zero (5, 7) (6, 8) (5, 7), 
    Mark_Zero (6, 1) (2, 8) (7, 5), Mark_Zero (5, 5) (3, 8) (7, 5), Mark_Zero (4, 1) (0, 5) (4, 6), Mark_Zero (1, 6) (3, 5) (4, 6), 
    Mark_Zero (1, 6) (6, 2) (4, 6), Mark_Zero (1, 6) (6, 7) (4, 6), Mark_Zero (2, 7) (5, 8) (6, 2), Mark_Zero (5, 3) (4, 1) (5, 3), 
    Mark_Zero (1, 3) (4, 5) (5, 3), Mark_Zero (5, 3) (4, 6) (5, 3), Mark_Zero (2, 3) (1, 5) (7, 7), Mark_Zero (5, 2) (1, 6) (1, 2), 
    Mark_Zero (5, 2) (4, 1) (1, 2), Mark_Zero (6, 7) (5, 6) (1, 2), Mark_Zero (5, 2) (6, 6) (1, 2), Mark_Zero (5, 1) (2, 3) (6, 4), 
    Mark_Zero (5, 1) (3, 6) (6, 4), Mark_Zero (8, 6) (1, 5) (8, 6), Mark_Zero (8, 6) (5, 1) (8, 6), Mark_Zero (2, 5) (0, 1) (3, 8), 
    Mark_Zero (3, 8) (2, 1) (3, 8), Mark_Zero (2, 0) (5, 6) (5, 7), Mark_Zero (3, 1) (6, 6) (5, 7), Mark_Zero (8, 8) (1, 5) (8, 8), 
    Mark_Zero (8, 8) (5, 1) (8, 8), Mark_Zero (1, 7) (5, 6) (8, 7), Mark_Zero (1, 7) (5, 8) (8, 7), Mark_Zero (8, 1) (6, 6) (8, 7), 
    Mark_Zero (5, 5) (3, 6) (7, 5), Mark_Zero (5, 5) (8, 6) (7, 5), Mark_Zero (4, 6) (5, 7) (4, 6), Mark_Zero (2, 7) (5, 6) (6, 2), 
    Mark_Zero (0, 6) (5, 0) (1, 2), Mark_Zero (0, 6) (5, 7) (1, 2), Mark_Zero (5, 0) (1, 6) (5, 7), Mark_Zero (5, 0) (1, 8) (5, 7), 
    Mark_Zero (5, 0) (4, 6) (5, 7), Mark_Zero (8, 8) (5, 6) (8, 8), Mark_Zero (6, 3) (5, 6) (6, 3), Mark_Zero (3, 6) (5, 8) (8, 6), 
    Mark_Zero (0, 1) (6, 6) (5, 3), Mark_Zero (2, 6) (6, 1) (1, 2), Mark_Zero (5, 5) (0, 6) (7, 5), Mark_Zero (5, 5) (2, 6) (7, 5), 
    Mark_Zero (0, 8) (5, 6) (5, 3), Mark_Zero (2, 6) (5, 8) (1, 2), Mark_Zero (6, 8) (5, 6) (3, 8)]"

lemma nine_by_nine_chain_ok: "chain_check 9 9 nine_by_nine_table nine_by_nine_chain"
  by (rule chain_check_table_sound) code_simp

lemma nine_by_nine_basis_table: "basis_cells 9 9 nine_by_nine_table = [(0, 0), (0, 1), (0, 2), (0, 4), (0, 5), (0, 6), (0, 7), (0, 8), (1, 0), 
    (1, 3), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 0), (2, 1), (2, 3), 
    (2, 4), (2, 5), (2, 6), (2, 7), (2, 8), (3, 0), (3, 1), (3, 2), (3, 3), 
    (3, 4), (3, 5), (3, 6), (4, 0), (4, 1), (4, 2), (4, 3), (4, 4), (4, 5), 
    (4, 7), (5, 0), (5, 1), (5, 2), (5, 4), (5, 5), (5, 6), (5, 8), (6, 0), 
    (6, 1), (6, 6), (6, 7), (6, 8), (7, 0), (7, 1), (7, 8), (8, 1), (8, 2), 
    (8, 3), (8, 4), (8, 5)]"
  by code_simp

lemma nine_by_nine_table_wf: "wf_display 9 9 nine_by_nine_table"
  by code_simp

lemma nine_by_nine_table_distinct: "distinct (map fst nine_by_nine_table)"
  by code_simp

lemma nine_by_nine_form_table:
  "display_form 9 9 nine_by_nine_table x y =
    (x 0 * y 0 + x 8 * y 8)\<^sup>2 + (x 0 * y 1 + x 5 * y 3)\<^sup>2 + (x 0 * y 2 + x 7 * y 4)\<^sup>2 + 
    (x 0 * y 4 + x 7 * y 7)\<^sup>2 + (x 0 * y 5 + x 5 * y 3)\<^sup>2 + (x 0 * y 6 + x 1 * y 2)\<^sup>2 + 
    (x 0 * y 7 + x 6 * y 3)\<^sup>2 + (x 0 * y 8 + x 5 * y 3)\<^sup>2 + (x 1 * y 0)\<^sup>2 + 
    (x 1 * y 3 + x 5 * y 3)\<^sup>2 + (x 1 * y 4 + x 3 * y 8)\<^sup>2 + (x 1 * y 5 + x 6 * y 4)\<^sup>2 + 
    (x 1 * y 6 + x 4 * y 6)\<^sup>2 + (x 1 * y 7 + x 8 * y 7)\<^sup>2 + (x 1 * y 8 + x 4 * y 6)\<^sup>2 + 
    (x 2 * y 0 + x 5 * y 7)\<^sup>2 + (x 2 * y 1)\<^sup>2 + (x 2 * y 3 + x 7 * y 7)\<^sup>2 + 
    (x 2 * y 4)\<^sup>2 + (x 2 * y 5 + x 3 * y 8)\<^sup>2 + (x 2 * y 6 + x 1 * y 2)\<^sup>2 + 
    (x 2 * y 7 + x 6 * y 2)\<^sup>2 + (x 2 * y 8)\<^sup>2 + (x 3 * y 0 + x 8 * y 7)\<^sup>2 + 
    (x 3 * y 1 + x 5 * y 7)\<^sup>2 + (x 3 * y 2 + x 6 * y 3)\<^sup>2 + (x 3 * y 3 + x 7 * y 2)\<^sup>2 + 
    (x 3 * y 4 + x 7 * y 6)\<^sup>2 + (x 3 * y 5 + x 6 * y 2)\<^sup>2 + (x 3 * y 6 + x 8 * y 6)\<^sup>2 + 
    (x 4 * y 0 + x 5 * y 3)\<^sup>2 + (x 4 * y 1 + x 4 * y 6)\<^sup>2 + (x 4 * y 2 + x 7 * y 7)\<^sup>2 + 
    (x 4 * y 3 + x 8 * y 8)\<^sup>2 + (x 4 * y 4 + x 5 * y 7)\<^sup>2 + (x 4 * y 5 + x 3 * y 8)\<^sup>2 + 
    (x 4 * y 7 + x 3 * y 8)\<^sup>2 + (x 5 * y 0 + x 5 * y 7)\<^sup>2 + (x 5 * y 1 + x 6 * y 4)\<^sup>2 + 
    (x 5 * y 2 + x 1 * y 2)\<^sup>2 + (x 5 * y 4 + x 7 * y 3)\<^sup>2 + (x 5 * y 5 + x 7 * y 5)\<^sup>2 + 
    (x 5 * y 6)\<^sup>2 + (x 5 * y 8)\<^sup>2 + (x 6 * y 0 + x 7 * y 5)\<^sup>2 + 
    (x 6 * y 1 + x 7 * y 5)\<^sup>2 + (x 6 * y 6)\<^sup>2 + (x 6 * y 7 + x 1 * y 2)\<^sup>2 + 
    (x 6 * y 8 + x 3 * y 8)\<^sup>2 + (x 7 * y 0)\<^sup>2 + (x 7 * y 1 + x 8 * y 6)\<^sup>2 + 
    (x 7 * y 8 + x 8 * y 6)\<^sup>2 + (x 8 * y 1 + x 8 * y 7)\<^sup>2 + (x 8 * y 2 + x 1 * y 2)\<^sup>2 + 
    (x 8 * y 3 + x 5 * y 7)\<^sup>2 + (x 8 * y 4 + x 8 * y 6)\<^sup>2 + (x 8 * y 5)\<^sup>2"
  unfolding display_form_list[OF nine_by_nine_table_wf nine_by_nine_table_distinct] nine_by_nine_basis_table
  by (simp add: centres_of_def nine_by_nine_table_def add.assoc)

theorem nine_by_nine_needs_57_squares:
  fixes b :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> real"
  assumes "\<And>x y. (\<Sum>k<r. (\<Sum>i<9. \<Sum>j<9. b k (i, j) * x i * y j)\<^sup>2) =
    (x 0 * y 0 + x 8 * y 8)\<^sup>2 + (x 0 * y 1 + x 5 * y 3)\<^sup>2 + (x 0 * y 2 + x 7 * y 4)\<^sup>2 + 
    (x 0 * y 4 + x 7 * y 7)\<^sup>2 + (x 0 * y 5 + x 5 * y 3)\<^sup>2 + (x 0 * y 6 + x 1 * y 2)\<^sup>2 + 
    (x 0 * y 7 + x 6 * y 3)\<^sup>2 + (x 0 * y 8 + x 5 * y 3)\<^sup>2 + (x 1 * y 0)\<^sup>2 + 
    (x 1 * y 3 + x 5 * y 3)\<^sup>2 + (x 1 * y 4 + x 3 * y 8)\<^sup>2 + (x 1 * y 5 + x 6 * y 4)\<^sup>2 + 
    (x 1 * y 6 + x 4 * y 6)\<^sup>2 + (x 1 * y 7 + x 8 * y 7)\<^sup>2 + (x 1 * y 8 + x 4 * y 6)\<^sup>2 + 
    (x 2 * y 0 + x 5 * y 7)\<^sup>2 + (x 2 * y 1)\<^sup>2 + (x 2 * y 3 + x 7 * y 7)\<^sup>2 + 
    (x 2 * y 4)\<^sup>2 + (x 2 * y 5 + x 3 * y 8)\<^sup>2 + (x 2 * y 6 + x 1 * y 2)\<^sup>2 + 
    (x 2 * y 7 + x 6 * y 2)\<^sup>2 + (x 2 * y 8)\<^sup>2 + (x 3 * y 0 + x 8 * y 7)\<^sup>2 + 
    (x 3 * y 1 + x 5 * y 7)\<^sup>2 + (x 3 * y 2 + x 6 * y 3)\<^sup>2 + (x 3 * y 3 + x 7 * y 2)\<^sup>2 + 
    (x 3 * y 4 + x 7 * y 6)\<^sup>2 + (x 3 * y 5 + x 6 * y 2)\<^sup>2 + (x 3 * y 6 + x 8 * y 6)\<^sup>2 + 
    (x 4 * y 0 + x 5 * y 3)\<^sup>2 + (x 4 * y 1 + x 4 * y 6)\<^sup>2 + (x 4 * y 2 + x 7 * y 7)\<^sup>2 + 
    (x 4 * y 3 + x 8 * y 8)\<^sup>2 + (x 4 * y 4 + x 5 * y 7)\<^sup>2 + (x 4 * y 5 + x 3 * y 8)\<^sup>2 + 
    (x 4 * y 7 + x 3 * y 8)\<^sup>2 + (x 5 * y 0 + x 5 * y 7)\<^sup>2 + (x 5 * y 1 + x 6 * y 4)\<^sup>2 + 
    (x 5 * y 2 + x 1 * y 2)\<^sup>2 + (x 5 * y 4 + x 7 * y 3)\<^sup>2 + (x 5 * y 5 + x 7 * y 5)\<^sup>2 + 
    (x 5 * y 6)\<^sup>2 + (x 5 * y 8)\<^sup>2 + (x 6 * y 0 + x 7 * y 5)\<^sup>2 + 
    (x 6 * y 1 + x 7 * y 5)\<^sup>2 + (x 6 * y 6)\<^sup>2 + (x 6 * y 7 + x 1 * y 2)\<^sup>2 + 
    (x 6 * y 8 + x 3 * y 8)\<^sup>2 + (x 7 * y 0)\<^sup>2 + (x 7 * y 1 + x 8 * y 6)\<^sup>2 + 
    (x 7 * y 8 + x 8 * y 6)\<^sup>2 + (x 8 * y 1 + x 8 * y 7)\<^sup>2 + (x 8 * y 2 + x 1 * y 2)\<^sup>2 + 
    (x 8 * y 3 + x 5 * y 7)\<^sup>2 + (x 8 * y 4 + x 8 * y 6)\<^sup>2 + (x 8 * y 5)\<^sup>2"
  shows "57 \<le> r"
proof -
  have "length (basis_cells 9 9 nine_by_nine_table) \<le> r"
    by (rule chain_lower_bound[OF nine_by_nine_chain_ok]) (rule trans[OF assms nine_by_nine_form_table[symmetric]])
  then show ?thesis
    by (simp add: nine_by_nine_basis_table)
qed

end
