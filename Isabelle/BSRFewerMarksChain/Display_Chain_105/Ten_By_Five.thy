(*  Title:      Ten_By_Five.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated: a form on the 10 x 5 grid that is not a sum of fewer than 35 squares.
*)

section \<open>A biquadratic form on the $10 \times 5$ grid that needs 35 squares\<close>

theory Ten_By_Five
  imports "Display_Tables.Display_Chain_Fast"
begin

text \<open>This theory is generated from a display found by a computer search. The proof is the chain, which the
simplifier checks inside the logic.\<close>

definition ten_by_five_table :: display where
  "ten_by_five_table = [((3, 4), [(3, 0), (3, 2)]), ((8, 1), [(0, 0), (5, 0)]), ((5, 4), []), 
    ((1, 3), [(1, 2)]), ((7, 2), [(4, 1)]), ((4, 2), []), 
    ((8, 3), [(1, 0), (4, 3)]), ((9, 2), [(4, 4), (6, 2), (7, 1), (7, 4)]), ((5, 3), [(2, 4), (5, 1)]), 
    ((6, 1), []), ((6, 4), [(2, 3), (6, 3)]), ((9, 3), [(0, 3), (1, 4), (2, 1), (3, 3), (4, 0), (8, 2)]), 
    ((9, 1), [(6, 0)]), ((8, 0), []), ((7, 0), [(0, 4), (2, 0)])]"

definition ten_by_five_chain :: "chain_step list" where
  "ten_by_five_chain = [Activate (3, 4), Activate (5, 4), Activate (1, 3), Activate (4, 2), 
    Activate (6, 1), Activate (8, 0), Mark_Zero (5, 4) (0, 0) (5, 4), Mark_Zero (5, 4) (0, 1) (5, 4), 
    Mark_Zero (5, 4) (0, 2) (5, 4), Mark_Zero (5, 4) (0, 3) (5, 4), Mark_Zero (5, 4) (1, 0) (5, 4), Mark_Zero (5, 4) (1, 1) (5, 4), 
    Mark_Zero (5, 4) (1, 2) (5, 4), Mark_Zero (5, 4) (2, 0) (5, 4), Mark_Zero (5, 4) (2, 1) (5, 4), Mark_Zero (5, 4) (2, 2) (5, 4), 
    Mark_Zero (5, 4) (2, 3) (5, 4), Mark_Zero (5, 4) (3, 0) (5, 4), Mark_Zero (5, 4) (3, 3) (5, 4), Mark_Zero (5, 4) (4, 0) (5, 4), 
    Mark_Zero (5, 4) (4, 1) (5, 4), Mark_Zero (5, 4) (4, 2) (5, 4), Mark_Zero (5, 4) (4, 3) (5, 4), Mark_Zero (5, 4) (6, 0) (5, 4), 
    Mark_Zero (5, 4) (6, 2) (5, 4), Mark_Zero (5, 4) (7, 0) (5, 4), Mark_Zero (5, 4) (7, 1) (5, 4), Mark_Zero (5, 4) (7, 2) (5, 4), 
    Mark_Zero (5, 4) (7, 3) (5, 4), Mark_Zero (5, 4) (8, 0) (5, 4), Mark_Zero (5, 4) (8, 1) (5, 4), Mark_Zero (5, 4) (8, 2) (5, 4), 
    Mark_Zero (5, 4) (9, 0) (5, 4), Mark_Zero (5, 4) (9, 1) (5, 4), Mark_Zero (5, 4) (9, 2) (5, 4), Mark_Zero (1, 3) (0, 2) (1, 3), 
    Mark_Zero (1, 3) (2, 2) (1, 3), Mark_Zero (1, 3) (3, 2) (1, 3), Mark_Zero (1, 3) (4, 2) (1, 3), Mark_Zero (1, 3) (5, 2) (1, 3), 
    Mark_Zero (1, 3) (6, 2) (1, 3), Mark_Zero (1, 3) (7, 2) (1, 3), Mark_Zero (1, 3) (9, 2) (1, 3), Mark_Zero (4, 2) (0, 0) (4, 2), 
    Mark_Zero (4, 2) (0, 1) (4, 2), Mark_Zero (4, 2) (0, 3) (4, 2), Mark_Zero (4, 2) (0, 4) (4, 2), Mark_Zero (4, 2) (1, 0) (4, 2), 
    Mark_Zero (4, 2) (1, 1) (4, 2), Mark_Zero (4, 2) (1, 4) (4, 2), Mark_Zero (4, 2) (2, 0) (4, 2), Mark_Zero (4, 2) (2, 1) (4, 2), 
    Mark_Zero (4, 2) (2, 3) (4, 2), Mark_Zero (4, 2) (2, 4) (4, 2), Mark_Zero (4, 2) (3, 0) (4, 2), Mark_Zero (4, 2) (3, 1) (4, 2), 
    Mark_Zero (4, 2) (3, 3) (4, 2), Mark_Zero (4, 2) (3, 4) (4, 2), Mark_Zero (4, 2) (5, 0) (4, 2), Mark_Zero (4, 2) (5, 1) (4, 2), 
    Mark_Zero (4, 2) (5, 3) (4, 2), Mark_Zero (4, 2) (6, 0) (4, 2), Mark_Zero (4, 2) (6, 1) (4, 2), Mark_Zero (4, 2) (6, 3) (4, 2), 
    Mark_Zero (4, 2) (6, 4) (4, 2), Mark_Zero (4, 2) (7, 0) (4, 2), Mark_Zero (4, 2) (7, 1) (4, 2), Mark_Zero (4, 2) (8, 0) (4, 2), 
    Mark_Zero (4, 2) (8, 1) (4, 2), Mark_Zero (4, 2) (8, 3) (4, 2), Mark_Zero (4, 2) (8, 4) (4, 2), Mark_Zero (4, 2) (9, 0) (4, 2), 
    Mark_Zero (4, 2) (9, 3) (4, 2), Mark_Zero (4, 2) (9, 4) (4, 2), Mark_Zero (6, 1) (0, 0) (6, 1), Mark_Zero (6, 1) (0, 2) (6, 1), 
    Mark_Zero (6, 1) (0, 3) (6, 1), Mark_Zero (6, 1) (0, 4) (6, 1), Mark_Zero (6, 1) (1, 0) (6, 1), Mark_Zero (6, 1) (1, 2) (6, 1), 
    Mark_Zero (6, 1) (1, 3) (6, 1), Mark_Zero (6, 1) (1, 4) (6, 1), Mark_Zero (6, 1) (2, 0) (6, 1), Mark_Zero (6, 1) (2, 2) (6, 1), 
    Mark_Zero (6, 1) (2, 3) (6, 1), Mark_Zero (6, 1) (3, 0) (6, 1), Mark_Zero (6, 1) (3, 2) (6, 1), Mark_Zero (6, 1) (3, 3) (6, 1), 
    Mark_Zero (6, 1) (3, 4) (6, 1), Mark_Zero (6, 1) (4, 0) (6, 1), Mark_Zero (6, 1) (4, 3) (6, 1), Mark_Zero (6, 1) (4, 4) (6, 1), 
    Mark_Zero (6, 1) (5, 0) (6, 1), Mark_Zero (6, 1) (5, 2) (6, 1), Mark_Zero (6, 1) (5, 3) (6, 1), Mark_Zero (6, 1) (7, 0) (6, 1), 
    Mark_Zero (6, 1) (7, 2) (6, 1), Mark_Zero (6, 1) (7, 3) (6, 1), Mark_Zero (6, 1) (7, 4) (6, 1), Mark_Zero (6, 1) (8, 2) (6, 1), 
    Mark_Zero (6, 1) (8, 3) (6, 1), Mark_Zero (6, 1) (8, 4) (6, 1), Mark_Zero (6, 1) (9, 0) (6, 1), Mark_Zero (6, 1) (9, 2) (6, 1), 
    Mark_Zero (6, 1) (9, 3) (6, 1), Mark_Zero (6, 1) (9, 4) (6, 1), Mark_Zero (8, 0) (0, 1) (8, 0), Mark_Zero (8, 0) (0, 2) (8, 0), 
    Mark_Zero (8, 0) (0, 3) (8, 0), Mark_Zero (8, 0) (0, 4) (8, 0), Mark_Zero (8, 0) (1, 1) (8, 0), Mark_Zero (8, 0) (1, 2) (8, 0), 
    Mark_Zero (8, 0) (1, 3) (8, 0), Mark_Zero (8, 0) (1, 4) (8, 0), Mark_Zero (8, 0) (2, 2) (8, 0), Mark_Zero (8, 0) (2, 3) (8, 0), 
    Mark_Zero (8, 0) (2, 4) (8, 0), Mark_Zero (8, 0) (3, 2) (8, 0), Mark_Zero (8, 0) (3, 3) (8, 0), Mark_Zero (8, 0) (3, 4) (8, 0), 
    Mark_Zero (8, 0) (4, 1) (8, 0), Mark_Zero (8, 0) (4, 4) (8, 0), Mark_Zero (8, 0) (5, 1) (8, 0), Mark_Zero (8, 0) (5, 2) (8, 0), 
    Mark_Zero (8, 0) (5, 3) (8, 0), Mark_Zero (8, 0) (6, 2) (8, 0), Mark_Zero (8, 0) (6, 3) (8, 0), Mark_Zero (8, 0) (6, 4) (8, 0), 
    Mark_Zero (8, 0) (7, 2) (8, 0), Mark_Zero (8, 0) (7, 3) (8, 0), Mark_Zero (8, 0) (9, 2) (8, 0), Mark_Zero (8, 0) (9, 3) (8, 0), 
    Mark_Zero (8, 0) (9, 4) (8, 0), Activate (8, 1), Activate (7, 2), Activate (5, 3), 
    Activate (9, 1), Mark_Zero (3, 4) (4, 0) (3, 4), Mark_Zero (3, 2) (5, 0) (3, 4), Mark_Zero (3, 4) (8, 2) (3, 4), 
    Mark_Zero (1, 3) (4, 0) (1, 3), Mark_Zero (1, 3) (4, 1) (1, 3), Mark_Zero (1, 3) (4, 4) (1, 3), Mark_Zero (5, 0) (0, 1) (8, 1), 
    Mark_Zero (8, 1) (0, 4) (8, 1), Mark_Zero (0, 0) (6, 4) (8, 1), Mark_Zero (7, 2) (0, 1) (7, 2), Mark_Zero (7, 2) (1, 1) (7, 2), 
    Mark_Zero (7, 2) (2, 1) (7, 2), Mark_Zero (7, 2) (3, 1) (7, 2), Mark_Zero (7, 2) (5, 1) (7, 2), Mark_Zero (7, 2) (6, 0) (7, 2), 
    Mark_Zero (7, 2) (6, 3) (7, 2), Mark_Zero (7, 2) (6, 4) (7, 2), Mark_Zero (4, 1) (7, 0) (7, 2), Mark_Zero (4, 1) (7, 3) (7, 2), 
    Mark_Zero (4, 1) (7, 4) (7, 2), Mark_Zero (7, 2) (8, 1) (7, 2), Mark_Zero (7, 2) (9, 1) (7, 2), Mark_Zero (5, 3) (2, 1) (5, 3), 
    Mark_Zero (2, 4) (6, 3) (5, 3), Mark_Zero (9, 1) (0, 0) (9, 1), Mark_Zero (9, 1) (0, 4) (9, 1), Mark_Zero (9, 1) (1, 0) (9, 1), 
    Mark_Zero (9, 1) (2, 0) (9, 1), Mark_Zero (9, 1) (3, 0) (9, 1), Mark_Zero (9, 1) (4, 0) (9, 1), Mark_Zero (9, 1) (5, 0) (9, 1), 
    Mark_Zero (9, 1) (7, 0) (9, 1), Mark_Zero (9, 1) (8, 2) (9, 1), Mark_Zero (9, 1) (8, 3) (9, 1), Mark_Zero (9, 1) (8, 4) (9, 1), 
    Mark_Zero (6, 0) (9, 2) (9, 1), Mark_Zero (6, 0) (9, 3) (9, 1), Mark_Zero (6, 0) (9, 4) (9, 1), Activate (8, 3), 
    Activate (6, 4), Mark_Zero (1, 3) (7, 1) (1, 3), Mark_Zero (0, 0) (9, 4) (8, 1), Mark_Zero (4, 3) (0, 0) (8, 3), 
    Mark_Zero (1, 0) (0, 3) (8, 3), Mark_Zero (8, 3) (1, 1) (8, 3), Mark_Zero (8, 3) (1, 4) (8, 3), Mark_Zero (4, 3) (2, 0) (8, 3), 
    Mark_Zero (1, 0) (2, 3) (8, 3), Mark_Zero (4, 3) (3, 0) (8, 3), Mark_Zero (1, 0) (3, 3) (8, 3), Mark_Zero (4, 3) (5, 0) (8, 3), 
    Mark_Zero (1, 0) (5, 3) (8, 3), Mark_Zero (4, 3) (6, 0) (8, 3), Mark_Zero (1, 0) (6, 3) (8, 3), Mark_Zero (4, 3) (7, 0) (8, 3), 
    Mark_Zero (1, 0) (7, 3) (8, 3), Mark_Zero (4, 3) (8, 1) (8, 3), Mark_Zero (4, 3) (8, 4) (8, 3), Mark_Zero (4, 3) (9, 0) (8, 3), 
    Mark_Zero (4, 3) (9, 1) (8, 3), Mark_Zero (1, 0) (9, 3) (8, 3), Mark_Zero (2, 3) (0, 1) (6, 4), Mark_Zero (6, 4) (0, 3) (6, 4), 
    Mark_Zero (2, 3) (0, 4) (6, 4), Mark_Zero (6, 4) (1, 0) (6, 4), Mark_Zero (2, 3) (1, 1) (6, 4), Mark_Zero (6, 4) (1, 2) (6, 4), 
    Mark_Zero (6, 4) (1, 3) (6, 4), Mark_Zero (2, 3) (1, 4) (6, 4), Mark_Zero (2, 3) (3, 1) (6, 4), Mark_Zero (6, 4) (3, 3) (6, 4), 
    Mark_Zero (2, 3) (3, 4) (6, 4), Mark_Zero (6, 4) (4, 0) (6, 4), Mark_Zero (2, 3) (4, 1) (6, 4), Mark_Zero (6, 4) (4, 3) (6, 4), 
    Mark_Zero (2, 3) (4, 4) (6, 4), Mark_Zero (2, 3) (6, 0) (6, 4), Mark_Zero (2, 3) (6, 2) (6, 4), Mark_Zero (2, 3) (7, 1) (6, 4), 
    Mark_Zero (2, 3) (7, 2) (6, 4), Mark_Zero (6, 4) (7, 3) (6, 4), Mark_Zero (2, 3) (7, 4) (6, 4), Mark_Zero (2, 3) (8, 1) (6, 4), 
    Mark_Zero (6, 4) (8, 3) (6, 4), Mark_Zero (2, 3) (8, 4) (6, 4), Mark_Zero (2, 3) (9, 0) (6, 4), Mark_Zero (2, 3) (9, 1) (6, 4), 
    Mark_Zero (6, 4) (9, 3) (6, 4), Mark_Zero (2, 3) (9, 4) (6, 4), Mark_Zero (3, 4) (1, 3) (3, 4), Mark_Zero (3, 4) (4, 3) (3, 4), 
    Mark_Zero (1, 2) (0, 0) (1, 3), Mark_Zero (1, 2) (2, 0) (1, 3), Mark_Zero (1, 2) (2, 1) (1, 3), Mark_Zero (1, 2) (2, 4) (1, 3), 
    Mark_Zero (1, 2) (3, 0) (1, 3), Mark_Zero (1, 2) (3, 4) (1, 3), Mark_Zero (1, 2) (5, 0) (1, 3), Mark_Zero (1, 2) (6, 0) (1, 3), 
    Mark_Zero (1, 2) (7, 0) (1, 3), Mark_Zero (1, 2) (8, 1) (1, 3), Mark_Zero (1, 2) (8, 4) (1, 3), Mark_Zero (1, 2) (9, 0) (1, 3), 
    Mark_Zero (4, 1) (1, 0) (7, 2), Mark_Zero (7, 2) (8, 3) (7, 2), Mark_Zero (7, 2) (9, 3) (7, 2), Mark_Zero (5, 1) (0, 3) (5, 3), 
    Mark_Zero (5, 1) (1, 2) (5, 3), Mark_Zero (5, 1) (1, 3) (5, 3), Mark_Zero (5, 1) (3, 3) (5, 3), Mark_Zero (5, 1) (4, 3) (5, 3), 
    Mark_Zero (5, 1) (7, 3) (5, 3), Mark_Zero (5, 1) (8, 3) (5, 3), Mark_Zero (5, 1) (9, 3) (5, 3), Mark_Zero (9, 1) (1, 2) (9, 1), 
    Mark_Zero (9, 1) (1, 3) (9, 1), Mark_Zero (9, 1) (1, 4) (9, 1), Mark_Zero (9, 1) (4, 4) (9, 1), Mark_Zero (6, 0) (5, 3) (9, 1), 
    Mark_Zero (8, 3) (0, 2) (8, 3), Mark_Zero (1, 0) (2, 1) (8, 3), Mark_Zero (8, 3) (2, 2) (8, 3), Mark_Zero (1, 0) (2, 4) (8, 3), 
    Mark_Zero (8, 3) (3, 2) (8, 3), Mark_Zero (1, 0) (4, 4) (8, 3), Mark_Zero (1, 0) (5, 1) (8, 3), Mark_Zero (8, 3) (6, 2) (8, 3), 
    Mark_Zero (8, 3) (9, 2) (8, 3), Mark_Zero (6, 4) (2, 0) (6, 4), Mark_Zero (6, 4) (2, 2) (6, 4), Mark_Zero (2, 3) (5, 0) (6, 4), 
    Mark_Zero (6, 4) (8, 2) (6, 4), Mark_Zero (3, 4) (1, 0) (3, 4), Mark_Zero (3, 4) (8, 3) (3, 4), Mark_Zero (0, 0) (1, 1) (8, 1), 
    Mark_Zero (0, 0) (2, 3) (8, 1), Mark_Zero (0, 0) (5, 3) (8, 1), Mark_Zero (0, 0) (6, 3) (8, 1), Mark_Zero (7, 2) (5, 3) (7, 2), 
    Mark_Zero (7, 2) (9, 4) (7, 2), Mark_Zero (2, 4) (0, 0) (5, 3), Mark_Zero (2, 4) (0, 1) (5, 3), Mark_Zero (2, 4) (1, 1) (5, 3), 
    Mark_Zero (5, 1) (2, 0) (5, 3), Mark_Zero (2, 4) (3, 1) (5, 3), Mark_Zero (2, 4) (4, 1) (5, 3), Mark_Zero (5, 3) (6, 2) (5, 3), 
    Mark_Zero (2, 4) (7, 1) (5, 3), Mark_Zero (2, 4) (7, 2) (5, 3), Mark_Zero (2, 4) (8, 1) (5, 3), Mark_Zero (2, 4) (9, 1) (5, 3), 
    Mark_Zero (9, 1) (0, 3) (9, 1), Mark_Zero (2, 3) (5, 2) (6, 4), Activate (9, 2), Mark_Zero (8, 1) (0, 3) (8, 1), 
    Mark_Zero (0, 0) (2, 1) (8, 1), Mark_Zero (5, 1) (2, 2) (5, 3), Mark_Zero (4, 3) (0, 1) (8, 3), Mark_Zero (7, 4) (0, 2) (9, 2), 
    Mark_Zero (7, 4) (1, 2) (9, 2), Mark_Zero (7, 4) (1, 3) (9, 2), Mark_Zero (9, 2) (2, 1) (9, 2), Mark_Zero (9, 2) (2, 3) (9, 2), 
    Mark_Zero (9, 2) (2, 4) (9, 2), Mark_Zero (7, 4) (3, 2) (9, 2), Mark_Zero (7, 4) (4, 0) (9, 2), Mark_Zero (7, 4) (4, 3) (9, 2), 
    Mark_Zero (9, 2) (5, 1) (9, 2), Mark_Zero (9, 2) (5, 3) (9, 2), Mark_Zero (7, 4) (6, 0) (9, 2), Mark_Zero (9, 2) (6, 3) (9, 2), 
    Mark_Zero (9, 2) (6, 4) (9, 2), Mark_Zero (7, 4) (8, 2) (9, 2), Mark_Zero (7, 4) (9, 1) (9, 2), Mark_Zero (3, 0) (7, 2) (3, 4), 
    Mark_Zero (3, 0) (7, 4) (3, 4), Mark_Zero (7, 2) (0, 3) (7, 2), Mark_Zero (4, 1) (0, 4) (7, 2), Mark_Zero (4, 1) (1, 4) (7, 2), 
    Mark_Zero (4, 1) (3, 0) (7, 2), Mark_Zero (4, 1) (3, 4) (7, 2), Mark_Zero (4, 1) (8, 4) (7, 2), Mark_Zero (6, 0) (2, 2) (9, 1), 
    Mark_Zero (6, 0) (5, 2) (9, 1), Mark_Zero (7, 4) (1, 1) (9, 2), Mark_Zero (9, 2) (1, 4) (9, 2), Mark_Zero (7, 4) (8, 1) (9, 2), 
    Mark_Zero (9, 2) (8, 4) (9, 2), Mark_Zero (1, 3) (9, 4) (1, 3), Mark_Zero (0, 0) (4, 4) (8, 1), Mark_Zero (0, 0) (6, 2) (8, 1), 
    Mark_Zero (0, 0) (7, 4) (8, 1), Mark_Zero (9, 1) (0, 2) (9, 1), Mark_Zero (7, 4) (0, 1) (9, 2), Activate (7, 0), 
    Mark_Zero (7, 0) (0, 1) (7, 0), Mark_Zero (7, 0) (0, 3) (7, 0), Mark_Zero (0, 4) (1, 0) (7, 0), Mark_Zero (0, 4) (1, 2) (7, 0), 
    Mark_Zero (0, 4) (1, 3) (7, 0), Mark_Zero (7, 0) (1, 4) (7, 0), Mark_Zero (7, 0) (2, 1) (7, 0), Mark_Zero (7, 0) (2, 3) (7, 0), 
    Mark_Zero (7, 0) (2, 4) (7, 0), Mark_Zero (0, 4) (3, 0) (7, 0), Mark_Zero (2, 0) (3, 4) (7, 0), Mark_Zero (2, 0) (4, 1) (7, 0), 
    Mark_Zero (0, 4) (4, 3) (7, 0), Mark_Zero (2, 0) (4, 4) (7, 0), Mark_Zero (7, 0) (5, 1) (7, 0), Mark_Zero (7, 0) (5, 3) (7, 0), 
    Mark_Zero (0, 4) (6, 2) (7, 0), Mark_Zero (7, 0) (6, 3) (7, 0), Mark_Zero (2, 0) (7, 2) (7, 0), Mark_Zero (0, 4) (7, 3) (7, 0), 
    Mark_Zero (0, 4) (8, 2) (7, 0), Mark_Zero (0, 4) (8, 3) (7, 0), Mark_Zero (3, 2) (0, 0) (3, 4), Mark_Zero (3, 4) (0, 2) (3, 4), 
    Mark_Zero (3, 2) (2, 0) (3, 4), Mark_Zero (3, 4) (2, 2) (3, 4), Mark_Zero (8, 1) (1, 4) (8, 1), Mark_Zero (8, 1) (3, 2) (8, 1), 
    Mark_Zero (8, 1) (3, 4) (8, 1), Mark_Zero (8, 1) (7, 3) (8, 1), Mark_Zero (5, 1) (4, 0) (5, 3), Mark_Zero (9, 1) (7, 3) (9, 1), 
    Mark_Zero (1, 0) (7, 1) (8, 3), Mark_Zero (8, 3) (7, 4) (8, 3), Mark_Zero (9, 2) (0, 0) (9, 2), Mark_Zero (9, 2) (0, 4) (9, 2), 
    Mark_Zero (9, 2) (2, 0) (9, 2), Mark_Zero (9, 2) (5, 0) (9, 2), Mark_Zero (0, 4) (1, 1) (7, 0), Mark_Zero (0, 4) (2, 2) (7, 0), 
    Mark_Zero (0, 0) (4, 1) (8, 1), Mark_Zero (7, 2) (0, 0) (7, 2), Mark_Zero (7, 2) (5, 0) (7, 2), Mark_Zero (2, 0) (0, 2) (7, 0), 
    Mark_Zero (2, 0) (5, 2) (7, 0), Mark_Zero (8, 1) (2, 2) (8, 1), Activate (9, 3), Mark_Zero (3, 3) (2, 0) (9, 3), 
    Mark_Zero (8, 2) (2, 4) (9, 3), Mark_Zero (3, 3) (4, 1) (9, 3), Mark_Zero (9, 3) (4, 4) (9, 3), Mark_Zero (8, 2) (5, 1) (9, 3), 
    Mark_Zero (3, 3) (6, 0) (9, 3), Mark_Zero (3, 3) (7, 2) (9, 3), Mark_Zero (3, 3) (8, 1) (9, 3), Mark_Zero (9, 3) (8, 4) (9, 3), 
    Mark_Zero (3, 3) (9, 1) (9, 3), Mark_Zero (3, 2) (2, 3) (3, 4), Mark_Zero (3, 2) (6, 3) (3, 4), Mark_Zero (0, 0) (5, 2) (8, 1), 
    Mark_Zero (1, 0) (3, 1) (8, 3), Mark_Zero (1, 0) (9, 4) (8, 3), Mark_Zero (6, 4) (3, 0) (6, 4), Mark_Zero (6, 4) (3, 2) (6, 4), 
    Mark_Zero (7, 4) (9, 3) (9, 2), Mark_Zero (0, 3) (2, 2) (9, 3), Mark_Zero (0, 3) (6, 2) (9, 3), Mark_Zero (3, 3) (7, 4) (9, 3), 
    Mark_Zero (3, 2) (6, 0) (3, 4), Mark_Zero (3, 0) (7, 3) (3, 4), Mark_Zero (8, 1) (0, 2) (8, 1), Mark_Zero (9, 1) (3, 2) (9, 1), 
    Mark_Zero (9, 1) (3, 4) (9, 1), Mark_Zero (7, 4) (3, 1) (9, 2), Mark_Zero (9, 2) (3, 4) (9, 2), Mark_Zero (0, 4) (3, 3) (7, 0), 
    Mark_Zero (3, 3) (0, 1) (9, 3), Mark_Zero (9, 3) (0, 4) (9, 3), Mark_Zero (1, 4) (3, 1) (9, 3), Mark_Zero (9, 3) (3, 4) (9, 3), 
    Mark_Zero (9, 3) (7, 0) (9, 3), Mark_Zero (4, 0) (9, 4) (9, 3), Mark_Zero (3, 2) (1, 1) (3, 4), Mark_Zero (3, 0) (7, 1) (3, 4), 
    Mark_Zero (3, 0) (9, 2) (3, 4), Mark_Zero (3, 0) (9, 4) (3, 4), Mark_Zero (1, 3) (3, 1) (1, 3), Mark_Zero (7, 4) (9, 0) (9, 2), 
    Mark_Zero (2, 0) (9, 4) (7, 0), Mark_Zero (0, 3) (1, 1) (9, 3), Mark_Zero (1, 2) (0, 1) (1, 3), Mark_Zero (5, 3) (9, 0) (5, 3), 
    Mark_Zero (3, 3) (5, 0) (9, 3), Mark_Zero (3, 2) (5, 3) (3, 4), Mark_Zero (0, 0) (3, 3) (8, 1), Mark_Zero (0, 0) (9, 3) (8, 1), 
    Mark_Zero (5, 1) (3, 0) (5, 3), Mark_Zero (5, 1) (3, 2) (5, 3), Mark_Zero (0, 3) (5, 2) (9, 3), Mark_Zero (3, 3) (9, 0) (9, 3), 
    Mark_Zero (3, 2) (0, 3) (3, 4), Mark_Zero (3, 2) (9, 3) (3, 4), Mark_Zero (0, 0) (3, 1) (8, 1), Mark_Zero (5, 1) (0, 2) (5, 3), 
    Mark_Zero (7, 1) (3, 3) (9, 2), Mark_Zero (2, 1) (3, 0) (9, 3), Mark_Zero (2, 1) (3, 2) (9, 3), Mark_Zero (0, 3) (7, 1) (9, 3), 
    Mark_Zero (0, 3) (9, 2) (9, 3), Mark_Zero (0, 4) (3, 1) (7, 0), Mark_Zero (2, 1) (0, 2) (9, 3), Mark_Zero (3, 2) (0, 1) (3, 4)]"

lemma ten_by_five_chain_ok: "chain_check 10 5 ten_by_five_table ten_by_five_chain"
  by (rule chain_check_table_sound) code_simp

lemma ten_by_five_basis_table: "basis_cells 10 5 ten_by_five_table = [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (1, 0), (1, 1), (1, 2), (1, 4), 
    (2, 0), (2, 1), (2, 2), (2, 3), (2, 4), (3, 0), (3, 1), (3, 2), (3, 3), 
    (4, 0), (4, 1), (4, 3), (4, 4), (5, 0), (5, 1), (5, 2), (6, 0), (6, 2), 
    (6, 3), (7, 1), (7, 3), (7, 4), (8, 2), (8, 4), (9, 0), (9, 4)]"
  by code_simp

lemma ten_by_five_table_wf: "wf_display 10 5 ten_by_five_table"
  by code_simp

lemma ten_by_five_table_distinct: "distinct (map fst ten_by_five_table)"
  by code_simp

lemma ten_by_five_form_table:
  "display_form 10 5 ten_by_five_table x y =
    (x 0 * y 0 + x 8 * y 1)\<^sup>2 + (x 0 * y 1)\<^sup>2 + (x 0 * y 2)\<^sup>2 + 
    (x 0 * y 3 + x 9 * y 3)\<^sup>2 + (x 0 * y 4 + x 7 * y 0)\<^sup>2 + (x 1 * y 0 + x 8 * y 3)\<^sup>2 + 
    (x 1 * y 1)\<^sup>2 + (x 1 * y 2 + x 1 * y 3)\<^sup>2 + (x 1 * y 4 + x 9 * y 3)\<^sup>2 + 
    (x 2 * y 0 + x 7 * y 0)\<^sup>2 + (x 2 * y 1 + x 9 * y 3)\<^sup>2 + (x 2 * y 2)\<^sup>2 + 
    (x 2 * y 3 + x 6 * y 4)\<^sup>2 + (x 2 * y 4 + x 5 * y 3)\<^sup>2 + (x 3 * y 0 + x 3 * y 4)\<^sup>2 + 
    (x 3 * y 1)\<^sup>2 + (x 3 * y 2 + x 3 * y 4)\<^sup>2 + (x 3 * y 3 + x 9 * y 3)\<^sup>2 + 
    (x 4 * y 0 + x 9 * y 3)\<^sup>2 + (x 4 * y 1 + x 7 * y 2)\<^sup>2 + (x 4 * y 3 + x 8 * y 3)\<^sup>2 + 
    (x 4 * y 4 + x 9 * y 2)\<^sup>2 + (x 5 * y 0 + x 8 * y 1)\<^sup>2 + (x 5 * y 1 + x 5 * y 3)\<^sup>2 + 
    (x 5 * y 2)\<^sup>2 + (x 6 * y 0 + x 9 * y 1)\<^sup>2 + (x 6 * y 2 + x 9 * y 2)\<^sup>2 + 
    (x 6 * y 3 + x 6 * y 4)\<^sup>2 + (x 7 * y 1 + x 9 * y 2)\<^sup>2 + (x 7 * y 3)\<^sup>2 + 
    (x 7 * y 4 + x 9 * y 2)\<^sup>2 + (x 8 * y 2 + x 9 * y 3)\<^sup>2 + (x 8 * y 4)\<^sup>2 + 
    (x 9 * y 0)\<^sup>2 + (x 9 * y 4)\<^sup>2"
  unfolding display_form_list[OF ten_by_five_table_wf ten_by_five_table_distinct] ten_by_five_basis_table
  by (simp add: centres_of_def ten_by_five_table_def add.assoc)

theorem ten_by_five_needs_35_squares:
  fixes b :: "nat \<Rightarrow> nat \<times> nat \<Rightarrow> real"
  assumes "\<And>x y. (\<Sum>k<r. (\<Sum>i<10. \<Sum>j<5. b k (i, j) * x i * y j)\<^sup>2) =
    (x 0 * y 0 + x 8 * y 1)\<^sup>2 + (x 0 * y 1)\<^sup>2 + (x 0 * y 2)\<^sup>2 + 
    (x 0 * y 3 + x 9 * y 3)\<^sup>2 + (x 0 * y 4 + x 7 * y 0)\<^sup>2 + (x 1 * y 0 + x 8 * y 3)\<^sup>2 + 
    (x 1 * y 1)\<^sup>2 + (x 1 * y 2 + x 1 * y 3)\<^sup>2 + (x 1 * y 4 + x 9 * y 3)\<^sup>2 + 
    (x 2 * y 0 + x 7 * y 0)\<^sup>2 + (x 2 * y 1 + x 9 * y 3)\<^sup>2 + (x 2 * y 2)\<^sup>2 + 
    (x 2 * y 3 + x 6 * y 4)\<^sup>2 + (x 2 * y 4 + x 5 * y 3)\<^sup>2 + (x 3 * y 0 + x 3 * y 4)\<^sup>2 + 
    (x 3 * y 1)\<^sup>2 + (x 3 * y 2 + x 3 * y 4)\<^sup>2 + (x 3 * y 3 + x 9 * y 3)\<^sup>2 + 
    (x 4 * y 0 + x 9 * y 3)\<^sup>2 + (x 4 * y 1 + x 7 * y 2)\<^sup>2 + (x 4 * y 3 + x 8 * y 3)\<^sup>2 + 
    (x 4 * y 4 + x 9 * y 2)\<^sup>2 + (x 5 * y 0 + x 8 * y 1)\<^sup>2 + (x 5 * y 1 + x 5 * y 3)\<^sup>2 + 
    (x 5 * y 2)\<^sup>2 + (x 6 * y 0 + x 9 * y 1)\<^sup>2 + (x 6 * y 2 + x 9 * y 2)\<^sup>2 + 
    (x 6 * y 3 + x 6 * y 4)\<^sup>2 + (x 7 * y 1 + x 9 * y 2)\<^sup>2 + (x 7 * y 3)\<^sup>2 + 
    (x 7 * y 4 + x 9 * y 2)\<^sup>2 + (x 8 * y 2 + x 9 * y 3)\<^sup>2 + (x 8 * y 4)\<^sup>2 + 
    (x 9 * y 0)\<^sup>2 + (x 9 * y 4)\<^sup>2"
  shows "35 \<le> r"
proof -
  have "length (basis_cells 10 5 ten_by_five_table) \<le> r"
    by (rule chain_lower_bound[OF ten_by_five_chain_ok]) (rule trans[OF assms ten_by_five_form_table[symmetric]])
  then show ?thesis
    by (simp add: ten_by_five_basis_table)
qed

end
