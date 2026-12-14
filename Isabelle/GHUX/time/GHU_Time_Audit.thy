(*
Copyright (c) 2026 Carles Marín. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Carles Marín, (AI assistant)
*)

(* GHU X. Checks that the 19 declarations of GHU_X_Time, from the wave integrals
   to the SS classification, use no transitive oracles. *)
theory GHU_Time_Audit
  imports GHU_Time
begin

text \<open>Transitive-oracle audit. Use exact fact names,
  reject missing theorems, and fail the build on any transitive oracle.\<close>

ML \<open>
  local
    fun check n =
      let val thms = Proof_Context.get_thms \<^context> n
          val deps = Thm_Deps.all_oracles thms
      in if null thms then error ("Missing theorem " ^ n)
         else if null deps then () else error ("Oracle in " ^ n)
      end
  in
    val _ = List.app check [
      "ghu_pairs.s_re",
      "ghu_pairs.wave_pair",
      "ghu_pairs.exp_pair_sum",
      "ghu_pairs.shifted_pair",
      "ghu_pairs.product_sines",
      "ghu_pairs.two_denominators",
      "ghu_pairs.gram_time_closed",
      "ghu_pairs.gram_time_open",
      "temporal_diagonal",
      "ghu_pairs.time_overlap",
      "ghu_pairs.time_overlap_function",
      "ghu_pairs.time_classification",
      "ghu_pairs.os_two_denominators",
      "ghu_pairs.os_wave_pair",
      "ghu_pairs.product_cosines",
      "ghu_pairs.os_time_closed",
      "ghu_pairs.os_time_open",
      "os_diagonal",
      "single_pair_ratio"
    ]
  end
\<close>

end
