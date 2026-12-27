# Teorema #43 de MILO — `suma_valoraciones_primos_desiguales`

**Español / English**

---

## Español

### Descripción científica

Este paquete autocontenido certifica en **Lean 4.36.0 + Mathlib** y **SymPy 1.14.0** el **Teorema #43** del Índice Maestro de MILO (`suma_valoraciones_primos_desiguales`), procedente de `FORMAL/EjesMixtos.lean` (Sección `N1--N2 / Base`, líneas 37–39), dentro del programa sobre el cuadrado mágico $3 \times 3$ de nueve cuadrados perfectos estrictamente positivos ($9/9$).

En el análisis $2$-ádico de ejes mixtos para centros biprimos desiguales ($p \equiv 1 \pmod 8$, $q \equiv 5 \pmod 8$), el acoplamiento entre las valoraciones $2$-ádicas de ambos ejes genera el sistema lineal sobre $\mathbb{N}$:
$$3 + \beta = 2 + \gamma + a_k, \qquad 2 + \gamma + \alpha = 3 + b_k.$$
El Teorema #43 demuestra la ley de conservación invariante respecto de $\gamma$ y el balance desplazado exacto:
$$\alpha + \beta = a_k + b_k \;\land\; \beta + 1 = \gamma + a_k.$$

### Motores estructurales certificados (`Teorema43SumaValoracionesPrimosDesigualesVerificado.lean`)

1. **Motor 1 (`equivalencia_y_parametrizacion_exacta_43`):** Equivalencia lógica exacta entre el sistema $2$-ádico original y $(\alpha + \beta = a_k + b_k \land \beta + 1 = \gamma + a_k)$, junto con la identidad dual $\alpha + \gamma = b_k + 1$ y la simetría entera de desplazamiento $(\alpha - b_k) + (\beta - a_k) = 0$.
2. **Motor 2 (`obstruccion_umbral_y_puente_choque_42_43`):** Puente directo con el Teorema #42 (`choque_2_adico_primos_desiguales_b_impar`): para $\gamma \ge 2$ se fuerza $\beta \ge 1$, $b_k \ge 1$ y $\beta \neq 0$, junto con las cotas universales $\gamma, a_k \le \beta + 1$, $\alpha, \gamma \le b_k + 1$ y la rigidez $\gamma = 1 \iff (\alpha = b_k \land \beta = a_k)$.
3. **Motor 3 (`puente_multiplicativo_2adico_43`):** Levantamiento multiplicativo exacto a potencias de $2$ mediante inyectividad formal de $n \mapsto 2^n$ (`pow2_inj`).
4. **Motor 4 (`acoplamiento_paridad_y_simetria_dual_43`):** Conservación de paridad $(\alpha + \beta) \bmod 2 = (a_k + b_k) \bmod 2$ e identidad exacta de diferencia $\alpha - \beta = b_k - a_k + 2 - 2\gamma$ en $\mathbb{Z}$.
5. **Motor 5 (`necesidad_hipotesis_y_testigos_43`):** Necesidad constructiva de ambas hipótesis mediante los contraejemplos mínimos $(0, 0, 1, 5, 0)$ y $(0, 1, 1, 1, 5)$, más testigo de realizabilidad $(1, 2, 2, 1, 2)$ con $\gamma = 2$.
6. **Teorema Maestro (`teorema_43_maestro`):** Síntesis unificada del paquete.

### Alcance honesto

Certifica incondicionalmente el Teorema #43 y sus cinco motores sobre $\mathbb{N}$ y $\mathbb{Z}$ como pieza estructural del bloque de ejes mixtos en $N_2$. No cierra por sí solo globalmente Nivel 3 ($N_3$) ni resuelve el problema $9/9$ estrictamente positivo para $\omega(E) \ge 4$.

---

## English

### Scientific Overview

This self-contained package formally verifies in **Lean 4.36.0 + Mathlib** and **SymPy 1.14.0** **Theorem #43** of the MILO Master Index (`suma_valoraciones_primos_desiguales`), extracted from `FORMAL/EjesMixtos.lean` (`N1--N2 / Base`, lines 37–39), within the MILO program on the strictly positive $3 \times 3$ magic square of squares ($9/9$).

In the $2$-adic valuation coupling of mixed axes for unequal biprime centers ($p \equiv 1 \pmod 8$, $q \equiv 5 \pmod 8$), the linear system over $\mathbb{N}$,
$$3 + \beta = 2 + \gamma + a_k, \qquad 2 + \gamma + \alpha = 3 + b_k,$$
yields the $\gamma$-invariant conservation law and shifted balance:
$$\alpha + \beta = a_k + b_k \;\land\; \beta + 1 = \gamma + a_k.$$

The verified Lake target certifies five structural engines—exact equivalence and integer shift duality, threshold obstruction linking to Theorem #42 ($\gamma \ge 2 \implies \beta \ge 1 \land b_k \ge 1$) and $\gamma = 1$ rigidity, multiplicative $2$-adic power bridge via `pow2_inj`, parity coupling and exact integer difference law, and constructive necessity/realizability witnesses—with `0 sorry`, `0 sorryAx`, no `native_decide`, and standard axioms only.

### Honest Scope

This package unconditionally certifies Theorem #43 and its five engines over $\mathbb{N}$ and $\mathbb{Z}$ as a structural component of the mixed-axes analysis in $N_2$. It does not globally close Level 3 ($N_3$) or the strictly positive $9/9$ problem for $\omega(E) \ge 4$.

---

## Contenido del paquete (12 archivos canónicos)

1. `Articulo_Cientifico_Teorema_43.pdf` / `Articulo_Cientifico_Teorema_43.tex`
2. `Demostracion_Completa_Teorema_43.pdf` / `Demostracion_Completa_Teorema_43.tex`
3. `README.md`
4. `Teorema43SumaValoracionesPrimosDesiguales.lean`
5. `Teorema43SumaValoracionesPrimosDesigualesVerificado.lean`
6. `VERIFICACION_FINAL_LEAN.txt`
7. `verificacion_lean_registro.txt`
8. `lakefile.lean`
9. `lake-manifest.json`
10. `lean-toolchain`

**Autor / Author:** Guillermo Antonio Rojas Avilés — MILO, Honda, Tolima, Colombia (`https://cuadradosmagicos3x3.com/`)
