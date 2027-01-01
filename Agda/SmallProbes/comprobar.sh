#!/bin/sh
# Type-checks, in a clean copy, the 16 files of the formalization, and then one sabotaged copy per check,
# which MUST fail with the expected message, located in the sabotaged file itself.
# Any forbidden pragma, postulate or external import counts as a failure; the Agda version must be 2.6.4.3;
# a sabotaged copy counts as rejected only if Agda exits with code 42 and its log contains the expected message.
# Usage: docker run --rm --network none -v <dir>:/src:ro agda:2.6.4.3 sh /src/comprobar.sh
mkdir -p /tmp/w && cp /src/*.agda /tmp/w/ && cd /tmp/w
BASE="Base Probes Surjective FromResizing Coverage EffectiveNames LocalWISC EdgeResizing MoreStructures Enunciados Lawvere ProbeConsequences DNSProducts SmallTests RelationalLawvere PredSet"
fallos=0

v=$(agda --version 2>&1); echo "$v"
case "$v" in
  *"version 2.6.4.3"*) ;;
  *) echo "VERSION DE AGDA INESPERADA (se exige 2.6.4.3)"; fallos=$((fallos+1)) ;;
esac

echo "--- postulados y pragmas (no debe salir nada):"
for f in $BASE; do
  [ -f $f.agda ] || { echo "$f.agda NO EXISTE"; fallos=$((fallos+1)); continue; }
  head -1 $f.agda | grep -qxF "{-# OPTIONS --safe --without-K #-}" || { echo "$f: primera línea no es el pragma esperado"; fallos=$((fallos+1)); }
  malas=$(grep -nE "postulate|\{-#|primTrustMe|TERMINATING|COMPILE|FOREIGN|REWRITE|BUILTIN" $f.agda \
      | grep -vxF "1:{-# OPTIONS --safe --without-K #-}")
  if [ -n "$malas" ]; then echo "$malas" | sed "s/^/$f: /"; fallos=$((fallos+$(echo "$malas" | wc -l))); fi
done
echo "--- importaciones externas (solo Agda.Primitive, Agda.Builtin.Equality, Agda.Builtin.Sigma):"
ext=$(for f in $BASE; do grep -hE "^open import|^import" $f.agda; done \
  | grep -vE "import (Base|Probes|Surjective|FromResizing|Coverage|EffectiveNames|LocalWISC|EdgeResizing|MoreStructures|Lawvere|ProbeConsequences|DNSProducts|SmallTests|RelationalLawvere|PredSet)( |$)" \
  | sed -E 's/^(open )?import ([A-Za-z.]+).*/\2/' | sort -u)
echo "$ext"
for m in $ext; do
  case "$m" in Agda.Primitive|Agda.Builtin.Equality|Agda.Builtin.Sigma) ;;
    *) echo "IMPORTACION NO PERMITIDA: $m"; fallos=$((fallos+1)) ;; esac
done

echo "--- compilación (copia limpia: no hay .agdai previos):"
for f in $BASE; do
  agda --safe --without-K $f.agda > $f.log 2>&1; c=$?
  echo "$f codigo $c"
  if [ $c -ne 0 ]; then tail -8 $f.log; fallos=$((fallos+1)); fi
done

# control NAME FILE SED-EXPRESSION MESSAGE: copies FILE as Control_NAME with the sabotage; it must
# fail with code 42, with the error located in Control_NAME.agda and with MESSAGE (fixed string) in its log.
control() {
  sed "s/^module $2 where/module Control_$1 where/; $3" $2.agda > Control_$1.agda
  if cmp -s $2.agda Control_$1.agda || [ "$(diff $2.agda Control_$1.agda | grep -c '^>')" -lt 2 ]; then
    echo "control $1: EL SABOTAJE NO SE APLICO"; fallos=$((fallos+1)); return
  fi
  agda --safe --without-K Control_$1.agda > Control_$1.log 2>&1; c=$?
  if [ $c -eq 0 ]; then echo "control $1 codigo 0: ACEPTADO, MAL"; fallos=$((fallos+1)); return; fi
  if [ $c -ne 42 ]; then echo "control $1 codigo $c: fallo AJENO al tipado (se exige 42)"; tail -3 Control_$1.log; fallos=$((fallos+1)); return; fi
  if ! grep -q "Control_$1.agda:[0-9]" Control_$1.log; then echo "control $1: el error no está en Control_$1.agda"; fallos=$((fallos+1)); return; fi
  if ! grep -qF -- "$4" Control_$1.log; then echo "control $1: falta el diagnóstico esperado «$4»"; tail -4 Control_$1.log; fallos=$((fallos+1)); return; fi
  echo "control $1 codigo 42, diagnóstico esperado (rechazado, bien): $(grep -m1 -F -- "$4" Control_$1.log | cut -c1-80)"
}
echo "--- controles saboteados (cada uno: código 42 y su diagnóstico):"
control base Base 's/^prop-set h = hedberg .*/prop-set h x .x refl refl = refl/' "I'm not sure if there should be a case for the constructor refl"
control probes Probes 's/tip (λ p → m p q)/tip (λ p → m q p)/' "q != p of type A"
control rank Probes 's/rank (roll q k) = Σ A (λ p → Σ (R p q)/rank (roll q k) = Σ A (λ p → Σ (R q p)/' "q != p of type A"
control surjective Surjective 's/(np , snd (use-all (Same q Y) nq X) (unit d))/(np , fst (use-all (Same q Y) nq X) (unit d))/' "!=< fst (dec q X)"
control resizing FromResizing 's/intro-all = λ F → fst (snd/intro-all = λ F → snd (snd/' "fst (fst (resize"
control coverage Coverage 's/mat (λ p q → M p q , M-prop p q)/mat (λ p q → M q p , M-prop q p)/' "p != q of type A"
control effective EffectiveNames "s/g (fst (effective a' a/g (snd (effective a' a/" "a' != a of type A"
control wisc LocalWISC 's/fst (ok i) (tr P (rev e) v)/snd (ok i) (tr P (rev e) v)/' "fst (d (right k i) One)"
control edges EdgeResizing 's/(X , h , fst (g X) (point b))/(X , h , snd (g X) (point b))/' "!=< fst (d q X)"
control magma MoreStructures 's/(rev (Copy.read-write c F)))/(Copy.read-write c F))/' "!=< fst (Copy.dec c (Copy.enc c F) X)"
control lawvere Lawvere 's/(λ x → fst (ext-law g b) (fst (law (ext g) (T b)) x))/(λ x → fst (ext-law g b) (snd (law (ext g) (T b)) x))/' "!=< (fst (ext g (T b)))"
control enunciados Enunciados 's/^§2-no-logical-copy : {u : Level} → SmallFE u → /§2-no-logical-copy : {u : Level} → /' "((a : A) → f a ≡ g a) → f ≡ g"
control dns ProbeConsequences 's/(λ p q → correct (h p q))/(λ p q → correct (h q p))/' "q != p of type A"
control retract ProbeConsequences 's/(rev (law F)))/(law F))/' "fst (F X) !=< fst (d (e F) X)"
control collision ProbeConsequences 's/(sep a b e v n)/(sep b a e v n)/' "a != b of type A"
control dnsdiag DNSProducts 's/dAA (λ ab → P (fst ab))/dAA (λ ab → P (snd ab))/' "The projections snd and fst do not match"
control families SmallTests 's/code p q = law (constant p q) one/code p q = law (constant q p) one/' "p != q of type A"
control tests SmallTests 's/law (local-profile t) (probe s)/law (local-profile s) (probe t)/' "t != s of type Σ Matrix At.Raw"
control relational RelationalLawvere 's/(snd (code p q) (unit {T = witness p q}/(fst (code p q) (unit {T = witness p q}/' "unit {T = witness p q} (read t , np , a) has type E (m p q)"
control section RelationalLawvere 's/rs g = snd (chosen-row g)/rs g = snd (chosen-row (λ x → x))/' "fst a != fst (snd (g (p , a)))"
control predset PredSet 's/(pe (snd P) (snd Q) f g)/(pe (snd P) (snd Q) g f)/' "(fst P) !=< (fst Q)"

echo "=== fallos: $fallos"
[ $fallos -eq 0 ]
