(*  Title:      Control.thy
    Author:     Carles Marin
    Copyright:  Carles Marin
    License:    BSD-3-Clause

    Negative control: this theory MUST FAIL.  The hypothesis B <> 0 of pencil_rank_drop cannot be dropped:
    with A = 1 (1 x 1) and B = 0 no A + s B is singular.
*)

theory Control
  imports Pencil_Rank_Drop
begin

lemma control_must_fail:
  "\<exists>s. psd ((1::real^1^1) + s *\<^sub>R 0) \<and> (\<exists>v. v \<noteq> 0 \<and> ((1::real^1^1) + s *\<^sub>R 0) *v v = 0)"
  by simp

end
