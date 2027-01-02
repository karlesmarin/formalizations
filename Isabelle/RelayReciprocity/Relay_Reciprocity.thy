(*  Title:      Relay_Reciprocity.thy
    Author:     Carles Marín
    Copyright (c) 2026 Carles Marín. All rights reserved.
    License:    BSD

    Reciprocity of the no-jump propagator of a piecewise constant pulse, in a real Banach algebra
    with a bounded linear anti-homomorphism.
*)

theory Relay_Reciprocity
  imports "HOL-Analysis.Analysis"
begin

text \<open>Reciprocity of the no-jump propagator of a piecewise constant pulse.
The propagator is a product of exponentials of the segment generators, and an
anti-homomorphism (such as the transpose) maps it to the product of the
exponentials of the images taken in the reversed order. The proof is abstract,
in a real Banach algebra, with a bounded linear anti-homomorphism that fixes one.\<close>

paragraph \<open>Idea.\<close>

text \<open>A continuous anti-homomorphism $\tau$ turns $x^n$ into $(\tau x)^n$, hence commutes with the exponential series; applied to a product of exponentials it reverses the order of the factors. With the transpose for $\tau$ this says that the time-reversed, transposed pulse has the transposed propagator, so the transfer amplitude from $A$ to $B$ equals the one from $B$ to $A$ under the reversed pulse.\<close>

paragraph \<open>Scope.\<close>

text \<open>The statements live in an abstract real Banach algebra. No matrix instance is given here (the Lean module @{text "Formalizations.Physics.RelayReciprocity"} states it for complex matrices with a diagonal loss). Dephasing, Lindblad terms and pulses that are not piecewise constant are not treated.\<close>

paragraph \<open>Open.\<close>

text \<open>Which part of this reciprocity survives for the full open-system evolution with dephasing is not addressed by this theory.\<close>

section \<open>Abstract part\<close>

text \<open>Product of exponentials: the list is read left to right, so the head is
the factor on the far left.\<close>

definition prod_exp :: "'a::{real_normed_algebra_1, banach} list \<Rightarrow> 'a" where
  "prod_exp xs = foldr (\<lambda>x acc. exp x * acc) xs 1"

text \<open>The empty product is one. Reason: definition of a right fold.\<close>

lemma prod_exp_Nil [simp]: "prod_exp [] = 1"
  by (simp add: prod_exp_def)

text \<open>The head of the list is the leftmost factor. Reason: definition of a right fold.\<close>

lemma prod_exp_Cons [simp]: "prod_exp (x # xs) = exp x * prod_exp xs"
  by (simp add: prod_exp_def)

text \<open>An anti-homomorphism fixing one preserves powers. Reason: induction on the exponent; the reversal of the two factors is harmless because both are powers of the same element.\<close>

lemma antihom_power:
  fixes \<tau> :: "'a::real_normed_algebra_1 \<Rightarrow> 'a"
  assumes mult: "\<And>x y. \<tau> (x * y) = \<tau> y * \<tau> x" and one: "\<tau> 1 = 1"
  shows "\<tau> (x ^ n) = (\<tau> x) ^ n"
proof (induction n)
  case 0
  show ?case by (simp add: one)
next
  case (Suc n)
  have "\<tau> (x ^ Suc n) = \<tau> (x ^ n * x)" by (simp only: power_Suc2)
  also have "\<dots> = \<tau> x * \<tau> (x ^ n)" by (rule mult)
  also have "\<dots> = \<tau> x * (\<tau> x) ^ n" by (simp only: Suc.IH)
  also have "\<dots> = (\<tau> x) ^ Suc n" by (simp only: power_Suc)
  finally show ?case .
qed

text \<open>An anti-homomorphism commutes with the exponential. Reason: it is bounded linear, so it passes through the power series, and it preserves every power.\<close>

lemma antihom_exp:
  fixes \<tau> :: "'a::{real_normed_algebra_1, banach} \<Rightarrow> 'a"
  assumes bl: "bounded_linear \<tau>"
    and mult: "\<And>x y. \<tau> (x * y) = \<tau> y * \<tau> x" and one: "\<tau> 1 = 1"
  shows "\<tau> (exp x) = exp (\<tau> x)"
proof -
  have s1: "(\<lambda>n. \<tau> (x ^ n /\<^sub>R fact n)) sums \<tau> (exp x)"
    using bounded_linear.sums[OF bl exp_converges[where x = x]] .
  have eq: "\<tau> (x ^ n /\<^sub>R fact n) = (\<tau> x) ^ n /\<^sub>R fact n" for n
  proof -
    have "\<tau> (x ^ n /\<^sub>R fact n) = \<tau> (x ^ n) /\<^sub>R fact n"
      by (rule linear_scale[OF bounded_linear.linear[OF bl]])
    also have "\<dots> = (\<tau> x) ^ n /\<^sub>R fact n"
      by (simp only: antihom_power[OF mult one])
    finally show "\<tau> (x ^ n /\<^sub>R fact n) = (\<tau> x) ^ n /\<^sub>R fact n" .
  qed
  have s2: "(\<lambda>n. (\<tau> x) ^ n /\<^sub>R fact n) sums \<tau> (exp x)"
    using s1 by (simp only: eq)
  have s3: "(\<lambda>n. (\<tau> x) ^ n /\<^sub>R fact n) sums exp (\<tau> x)"
    by (rule exp_converges)
  show ?thesis by (rule sums_unique2[OF s2 s3])
qed

text \<open>Main abstract statement: the image of a product of exponentials is the
product of the exponentials of the images in the reversed order.
The right hand side is stated with accumulating factors on the right, which
reverses the order of the list.\<close>

text \<open>It maps a product of exponentials to the product of the images in the reversed order. Reason: induction on the list; each step swaps two factors and uses the previous lemma.\<close>

lemma antihom_exp_prod:
  fixes \<tau> :: "'a::{real_normed_algebra_1, banach} \<Rightarrow> 'a"
  assumes bl: "bounded_linear \<tau>"
    and mult: "\<And>x y. \<tau> (x * y) = \<tau> y * \<tau> x" and one: "\<tau> 1 = 1"
  shows "\<tau> (foldr (\<lambda>x acc. exp x * acc) xs 1)
       = foldr (\<lambda>x acc. acc * exp (\<tau> x)) xs 1"
proof (induction xs)
  case Nil
  show ?case by (simp add: one)
next
  case (Cons x xs)
  have "\<tau> (foldr (\<lambda>x acc. exp x * acc) (x # xs) 1)
      = \<tau> (exp x * foldr (\<lambda>x acc. exp x * acc) xs 1)" by simp
  also have "\<dots> = \<tau> (foldr (\<lambda>x acc. exp x * acc) xs 1) * \<tau> (exp x)"
    by (rule mult)
  also have "\<dots> = foldr (\<lambda>x acc. acc * exp (\<tau> x)) xs 1 * exp (\<tau> x)"
    by (simp only: Cons.IH antihom_exp[OF bl mult one])
  also have "\<dots> = foldr (\<lambda>x acc. acc * exp (\<tau> x)) (x # xs) 1" by simp
  finally show ?case .
qed

text \<open>The same statement with the reversal explicit: a left to right product
over the reversed list of images.\<close>

text \<open>Multiplying on the right along a list is multiplying on the left along the reversed list. Reason: induction on the list and associativity.\<close>

lemma foldr_rev_exp:
  fixes f :: "'b \<Rightarrow> 'a::{real_normed_algebra_1, banach}"
  shows "foldr (\<lambda>x acc. acc * f x) xs 1 = foldr (\<lambda>x acc. f x * acc) (rev xs) 1"
proof -
  have aux: "foldr (\<lambda>x acc. f x * acc) ys b = foldr (\<lambda>x acc. f x * acc) ys 1 * b" for ys b
  proof -
    show "foldr (\<lambda>x acc. f x * acc) ys b = foldr (\<lambda>x acc. f x * acc) ys 1 * b"
      by (induction ys) (simp_all add: mult.assoc)
  qed
  show ?thesis
  proof (induction xs)
    case Nil
    show ?case by simp
  next
    case (Cons a xs)
    have "foldr (\<lambda>x acc. f x * acc) (rev xs) (f a) = foldr (\<lambda>x acc. f x * acc) (rev xs) 1 * f a"
      by (rule aux)
    then show ?case by (simp add: Cons.IH foldr_append)
  qed
qed

text \<open>The image of a product of exponentials is the product over the reversed list of images. Reason: the two previous lemmas.\<close>

theorem antihom_prod_exp_rev:
  fixes \<tau> :: "'a::{real_normed_algebra_1, banach} \<Rightarrow> 'a"
  assumes bl: "bounded_linear \<tau>"
    and mult: "\<And>x y. \<tau> (x * y) = \<tau> y * \<tau> x" and one: "\<tau> 1 = 1"
  shows "\<tau> (prod_exp xs) = prod_exp (rev (map \<tau> xs))"
proof -
  have "\<tau> (prod_exp xs) = foldr (\<lambda>x acc. acc * exp (\<tau> x)) xs 1"
    unfolding prod_exp_def by (rule antihom_exp_prod[OF bl mult one])
  also have "\<dots> = foldr (\<lambda>x acc. exp (\<tau> x) * acc) (rev xs) 1"
    by (rule foldr_rev_exp[where f = "\<lambda>x. exp (\<tau> x)"])
  also have "\<dots> = prod_exp (map \<tau> (rev xs))"
    by (simp add: prod_exp_def foldr_map o_def)
  also have "\<dots> = prod_exp (rev (map \<tau> xs))" by (simp only: rev_map)
  finally show ?thesis .
qed

section \<open>Reciprocity of the pulse\<close>

text \<open>For a pulse with generators As, listed from the last segment to the first
(so the propagator is e to A K times ... times e to A 1), the propagator of the
reversed and transposed pulse is the image of the propagator. Here tau is any
bounded linear anti-homomorphism fixing one, for instance the transpose.\<close>

text \<open>The same equality read from the side of the reversed pulse. Reason: symmetry of equality in the theorem above.\<close>

corollary reciprocity_abstract:
  fixes \<tau> :: "'a::{real_normed_algebra_1, banach} \<Rightarrow> 'a"
  assumes bl: "bounded_linear \<tau>"
    and mult: "\<And>x y. \<tau> (x * y) = \<tau> y * \<tau> x" and one: "\<tau> 1 = 1"
  shows "prod_exp (rev (map \<tau> As)) = \<tau> (prod_exp As)"
  by (rule sym[OF antihom_prod_exp_rev[OF bl mult one]])

end
