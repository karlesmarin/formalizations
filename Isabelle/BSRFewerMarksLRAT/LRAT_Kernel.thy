(*  Title:      LRAT_Kernel.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Commands that replay an LRAT proof of an external CNF file in the Isabelle kernel.
*)

theory LRAT_Kernel
  imports Main
  keywords "lrat_import" "lrat_define" "lrat_cube" "lrat_cover" "lrat_link" "lrat_extend" :: thy_decl
    and "over" "cubes" "to"
begin

text \<open>A binary trie over the bits of a numeral: the witness of \<open>lrat_link\<close> (the valuation with the last atoms).\<close>

definition lrat_nd :: "bool \<Rightarrow> (num \<Rightarrow> bool) \<Rightarrow> (num \<Rightarrow> bool) \<Rightarrow> num \<Rightarrow> bool"
  where "lrat_nd a f g n = (case n of num.One \<Rightarrow> a | num.Bit0 m \<Rightarrow> f m | num.Bit1 m \<Rightarrow> g m)"

definition lrat_lf :: "num \<Rightarrow> bool" where "lrat_lf n = False"

lemma lrat_nd_One: "lrat_nd a f g num.One \<equiv> a" by (simp add: lrat_nd_def)
lemma lrat_nd_Bit0: "lrat_nd a f g (num.Bit0 m) \<equiv> f m" by (simp add: lrat_nd_def)
lemma lrat_nd_Bit1: "lrat_nd a f g (num.Bit1 m) \<equiv> g m" by (simp add: lrat_nd_def)
lemma lrat_W: "(T \<circ> num_of_nat) (numeral k) \<equiv> (T k :: bool)" by simp
lemma lrat_W1: "(T \<circ> num_of_nat) (1::nat) \<equiv> (T num.One :: bool)" by simp

text \<open>Composition of two links.\<close>

lemma lrat_paso: "(R \<Longrightarrow> \<exists>w. P w) \<Longrightarrow> (\<And>v. P v \<Longrightarrow> \<exists>w. Q w) \<Longrightarrow> R \<Longrightarrow> \<exists>w. Q w" by blast

text \<open>An LRAT front end for kernel-checked proof reconstruction.
  \<^item> \<open>sat\<close> with \<open>declare [[sat_solver = lrat]]\<close>: the precomputed LRAT proof (RUP steps only) is
    turned into resolution chains and replayed by \<open>HOL/Tools/sat.ML\<close> (backwards, lazily).
  \<^item> \<open>lrat\<close>: our forward replay, which releases every clause theorem after its last use.  RAT steps
    (\<open>rat_events.ML\<close>) are replayed by fresh atoms with defining equations, closed at the end.
  In both cases nothing outside the kernel is trusted; \<open>LRAT_Solver.dir\<close> is the directory of
  the proofs.\<close>

ML_file \<open>lrat_solver.ML\<close>
ML_file \<open>rat_events.ML\<close>
ML_file \<open>lrat_replay.ML\<close>

method_setup lrat = \<open>Scan.succeed (SIMPLE_METHOD' o LRAT_Replay.tac)\<close>
  "kernel replay of a precomputed LRAT proof, forward, releasing clauses after their last use"

method_setup transport = \<open>Attrib.thm >> (fn th => fn ctxt => SIMPLE_METHOD' (LRAT_Replay.transport_tac ctxt th))\<close>
  "close a leaf from another leaf's theorem instantiated by a symmetry: its premises matched to the goal's by their sets of literals"

method_setup clause_perm = \<open>Scan.succeed (fn ctxt => SIMPLE_METHOD (ALLGOALS (LRAT_Replay.clause_perm_tac ctxt)))\<close>
  "close every subgoal that is a premise with its disjuncts in another order (symmetry transport)"

method_setup lrat_enc = \<open>
  Scan.lift Parse.name -- Method.text_closure >>
    (fn (base, meth) => fn ctxt => METHOD (fn facts => HEADGOAL (LRAT_Replay.enc_tac ctxt base meth facts)))\<close>
  "the problem stays in HOL: files base.cnf/.lrat/.atoms; only the clauses the proof uses are proved from the facts, each by the given method (as «using fact by method»)"

end
