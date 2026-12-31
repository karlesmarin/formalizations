(*  Title:      Oracle_Check_21k.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   The build fails if a main theorem depends on an oracle.
*)

section \<open>No oracles\<close>

theory Oracle_Check_21k
  imports Three_By_Three Six_By_Five
begin

text \<open>The lemma is the positive control, and the check has to see its oracle. Reason: it is
proved by the code generator on purpose.\<close>

lemma evaluated: "(2 :: nat) + 2 = 4"
  by eval

ML \<open>
  val _ =
    if null (Thm_Deps.all_oracles @{thms evaluated}) then error "control: oracle not seen" else ();
  val _ =
    if null (Thm_Deps.all_oracles
      @{thms bilinear_squares_need_6_times_k bilinear_squares_need_21_times_k})
    then () else error "a main theorem depends on an oracle";
\<close>

end
