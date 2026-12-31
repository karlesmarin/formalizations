(*  Title:      Marks_16_Data.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

   Generated. Witnesses for the finite check of Marks_16_Search.thy.
*)

section \<open>Witnesses for the finite check\<close>

theory Marks_16_Data
  imports Main
begin

text \<open>Each entry is a list of five positions in the list of candidate rows and a list \<open>ks\<close>: the column
  \<open>j\<close> of the reference table goes to the column \<open>ks ! j\<close>. The check in \<open>Marks_16_Search\<close> does not
  trust them.\<close>

definition witnesses :: "(nat list \<times> nat list) list" where
  "witnesses = [
    ([19, 24, 35, 38, 45], [0, 1, 2, 3, 4, 5]),
    ([19, 24, 35, 44, 45], [0, 2, 1, 4, 3, 5]),
    ([19, 24, 36, 37, 43], [0, 1, 2, 4, 3, 5]),
    ([19, 24, 37, 43, 46], [0, 2, 1, 3, 4, 5]),
    ([19, 35, 38, 44, 45], [1, 2, 0, 5, 3, 4]),
    ([19, 36, 37, 43, 46], [1, 2, 0, 5, 4, 3]),
    ([20, 23, 34, 39, 45], [0, 1, 2, 3, 5, 4]),
    ([20, 23, 34, 44, 45], [0, 2, 1, 5, 3, 4]),
    ([20, 23, 36, 37, 42], [0, 1, 2, 5, 3, 4]),
    ([20, 23, 37, 42, 47], [0, 2, 1, 3, 5, 4]),
    ([20, 34, 39, 44, 45], [1, 2, 0, 4, 3, 5]),
    ([20, 36, 37, 42, 47], [1, 2, 0, 4, 5, 3]),
    ([21, 22, 34, 39, 43], [0, 1, 2, 4, 5, 3]),
    ([21, 22, 34, 43, 46], [0, 2, 1, 5, 4, 3]),
    ([21, 22, 35, 38, 42], [0, 1, 2, 5, 4, 3]),
    ([21, 22, 35, 42, 47], [0, 2, 1, 4, 5, 3]),
    ([22, 34, 39, 43, 46], [1, 2, 0, 3, 4, 5]),
    ([22, 35, 38, 42, 47], [1, 2, 0, 3, 5, 4])]"

end
