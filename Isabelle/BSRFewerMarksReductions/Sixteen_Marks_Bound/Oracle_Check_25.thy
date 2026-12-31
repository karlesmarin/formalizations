(*  Title:      Oracle_Check_25.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   The build fails if the main theorem depends on an oracle.
*)

section \<open>No oracles\<close>

theory Oracle_Check_25
  imports Zarankiewicz_Value
begin

text \<open>The lemma is the positive control, and the check has to see its oracle. Reason: it is
proved by the code generator on purpose.\<close>

lemma evaluated: "(2 :: nat) + 2 = 4"
  by eval

ML \<open>
  val _ =
    if null (Thm_Deps.all_oracles @{thms evaluated}) then error "control: oracle not seen" else ();
  val _ =
    if null (Thm_Deps.all_oracles @{thms second_order_zarankiewicz_6_6 sixteen_marks_at_most_25})
    then () else error "a main theorem depends on an oracle";
\<close>

end
