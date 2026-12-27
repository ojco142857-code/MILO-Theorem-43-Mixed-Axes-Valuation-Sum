import Teorema43SumaValoracionesPrimosDesiguales

namespace MILO.Teorema43Verificado

open CuadradosMagicos3x3

/-- **Motor 1:** Equivalencia exacta entre el sistema 2-ádico original y la ley de conservación
    más el balance desplazado, junto con la identidad dual `α + γ = bk + 1` y el desplazamiento
    entero simétrico `(α - bk) + (β - ak) = 0`. -/
theorem equivalencia_y_parametrizacion_exacta_43 (α β γ ak bk : Nat) :
    ((3 + β = 2 + γ + ak ∧ 2 + γ + α = 3 + bk) ↔
     (α + β = ak + bk ∧ β + 1 = γ + ak)) ∧
    (3 + β = 2 + γ + ak → 2 + γ + α = 3 + bk →
      α + γ = bk + 1 ∧
      ((α : Int) - (bk : Int)) + ((β : Int) - (ak : Int)) = 0 ∧
      (β : Int) - (ak : Int) = (γ : Int) - 1) := by
  refine ⟨⟨fun ⟨hp, hq⟩ => suma_valoraciones_primos_desiguales α β γ ak bk hp hq, ?_⟩, ?_⟩
  · intro ⟨hsum, hbal⟩
    omega
  · intro hp hq
    omega

/-- **Motor 2:** Obstrucción de umbral y puente con el Teorema `#42`
    (`choque_2_adico_primos_desiguales_b_impar`): si `γ ≥ 2`, entonces necesariamente `β ≥ 1`
    y `bk ≥ 1` (excluyendo `β = 0`), con cotas universales `γ ≤ β + 1`, `ak ≤ β + 1`,
    `α ≤ bk + 1`, `γ ≤ bk + 1` y rigidez exacta en el punto crítico `γ = 1`. -/
theorem obstruccion_umbral_y_puente_choque_42_43 (α β γ ak bk : Nat)
    (hp : 3 + β = 2 + γ + ak) (hq : 2 + γ + α = 3 + bk) :
    (2 ≤ γ → 1 ≤ β ∧ 1 ≤ bk ∧ β ≠ 0) ∧
    (γ ≤ β + 1 ∧ ak ≤ β + 1 ∧ α ≤ bk + 1 ∧ γ ≤ bk + 1) ∧
    (γ = 1 ↔ α = bk ∧ β = ak) := by
  have h := suma_valoraciones_primos_desiguales α β γ ak bk hp hq
  omega

private theorem pow2_inj : ∀ m n : Nat, 2 ^ m = 2 ^ n → m = n
  | 0, 0, _ => rfl
  | 0, n + 1, h => by
      rw [Nat.pow_zero, Nat.pow_succ] at h
      have := Nat.one_le_two_pow (n := n)
      omega
  | m + 1, 0, h => by
      rw [Nat.pow_zero, Nat.pow_succ] at h
      have := Nat.one_le_two_pow (n := m)
      omega
  | m + 1, n + 1, h => by
      rw [Nat.pow_succ, Nat.pow_succ] at h
      exact congrArg Nat.succ (pow2_inj m n (by omega))

/-- **Motor 3:** Puente multiplicativo 2-ádico en potencias de `2`: la igualdad de potencias
    `2^(3 + β) = 2^(2 + γ + ak)` y `2^(2 + γ + α) = 2^(3 + bk)` equivale a la conservación
    multiplicativa `2^(α + β) = 2^(ak + bk)` junto con `2^(β + 1) = 2^(γ + ak)` e implica
    `2^(α + γ) = 2^(bk + 1)`. -/
theorem puente_multiplicativo_2adico_43 (α β γ ak bk : Nat) :
    ((2 ^ (3 + β) = 2 ^ (2 + γ + ak) ∧ 2 ^ (2 + γ + α) = 2 ^ (3 + bk)) ↔
     (2 ^ (α + β) = 2 ^ (ak + bk) ∧ 2 ^ (β + 1) = 2 ^ (γ + ak))) ∧
    (2 ^ (3 + β) = 2 ^ (2 + γ + ak) → 2 ^ (2 + γ + α) = 2 ^ (3 + bk) →
      2 ^ (α + γ) = 2 ^ (bk + 1)) := by
  constructor
  · constructor
    · intro ⟨h1, h2⟩
      have hp : 3 + β = 2 + γ + ak := pow2_inj _ _ h1
      have hq : 2 + γ + α = 3 + bk := pow2_inj _ _ h2
      have ⟨hs, hb⟩ := suma_valoraciones_primos_desiguales α β γ ak bk hp hq
      exact ⟨congrArg (2 ^ ·) hs, congrArg (2 ^ ·) hb⟩
    · intro ⟨h1, h2⟩
      have hs : α + β = ak + bk := pow2_inj _ _ h1
      have hb : β + 1 = γ + ak := pow2_inj _ _ h2
      exact ⟨congrArg (2 ^ ·) (by omega), congrArg (2 ^ ·) (by omega)⟩
  · intro h1 h2
    have hp : 3 + β = 2 + γ + ak := pow2_inj _ _ h1
    have hq : 2 + γ + α = 3 + bk := pow2_inj _ _ h2
    exact congrArg (2 ^ ·) (by omega)

/-- **Motor 4:** Acoplamiento de paridad y ley de diferencia entera: bajo `hp` y `hq` se
    conservan la paridad de la suma `(α + β) % 2 = (ak + bk) % 2` y la congruencia de
    diferencias `2 ∣ ((α : Int) - β) - ((bk : Int) - ak)` (con expresión exacta
    `(α : Int) - β = (bk : Int) - ak + 2 - 2 * γ`). -/
theorem acoplamiento_paridad_y_simetria_dual_43 (α β γ ak bk : Nat)
    (hp : 3 + β = 2 + γ + ak) (hq : 2 + γ + α = 3 + bk) :
    (α + β) % 2 = (ak + bk) % 2 ∧
    ((α : Int) - (β : Int) = (bk : Int) - (ak : Int) + 2 - 2 * (γ : Int)) ∧
    (∃ t : Int, ((α : Int) - (β : Int)) - ((bk : Int) - (ak : Int)) = 2 * t) := by
  have h := suma_valoraciones_primos_desiguales α β γ ak bk hp hq
  refine ⟨by omega, by omega, ⟨1 - (γ : Int), by omega⟩⟩

/-- **Motor 5:** Necesidad constructiva de ambas hipótesis `hp` y `hq` y testigo explícito de
    realizabilidad en el régimen `γ ≥ 2`:
    - Sin `hp`: `(0, 0, 1, 5, 0)` satisface `hq` pero falla la conclusión.
    - Sin `hq`: `(0, 1, 1, 1, 5)` satisface `hp` pero falla la conclusión.
    - Realizabilidad: `(1, 2, 2, 1, 2)` satisface `hp`, `hq` y `γ ≥ 2`. -/
theorem necesidad_hipotesis_y_testigos_43 :
    (2 + 1 + 0 = 3 + 0 ∧ ¬ (0 + 0 = 5 + 0 ∧ 0 + 1 = 1 + 5)) ∧
    (3 + 1 = 2 + 1 + 1 ∧ ¬ (0 + 1 = 1 + 5 ∧ 1 + 1 = 1 + 1)) ∧
    (3 + 2 = 2 + 2 + 1 ∧ 2 + 2 + 1 = 3 + 2 ∧ 1 + 2 = 1 + 2 ∧ 2 + 1 = 2 + 1) := by
  omega

/-- **Teorema Maestro del paquete #43:** Síntesis unificada del Teorema `#43`
    (`suma_valoraciones_primos_desiguales`) y sus cinco motores estructurales. -/
theorem teorema_43_maestro :
    (∀ α β γ ak bk : Nat,
      3 + β = 2 + γ + ak → 2 + γ + α = 3 + bk →
      α + β = ak + bk ∧ β + 1 = γ + ak) ∧
    (∀ α β γ ak bk : Nat,
      3 + β = 2 + γ + ak → 2 + γ + α = 3 + bk → 2 ≤ γ →
      1 ≤ β ∧ 1 ≤ bk ∧ β ≠ 0) ∧
    (∀ α β γ ak bk : Nat,
      (2 ^ (3 + β) = 2 ^ (2 + γ + ak) ∧ 2 ^ (2 + γ + α) = 2 ^ (3 + bk)) ↔
      (2 ^ (α + β) = 2 ^ (ak + bk) ∧ 2 ^ (β + 1) = 2 ^ (γ + ak))) ∧
    ((2 + 1 + 0 = 3 + 0 ∧ ¬ (0 + 0 = 5 + 0 ∧ 0 + 1 = 1 + 5)) ∧
     (3 + 1 = 2 + 1 + 1 ∧ ¬ (0 + 1 = 1 + 5 ∧ 1 + 1 = 1 + 1))) := by
  refine ⟨suma_valoraciones_primos_desiguales, ?_, ?_, ?_⟩
  · intro α β γ ak bk hp hq hγ
    exact (obstruccion_umbral_y_puente_choque_42_43 α β γ ak bk hp hq).1 hγ
  · intro α β γ ak bk
    exact (puente_multiplicativo_2adico_43 α β γ ak bk).1
  · exact ⟨necesidad_hipotesis_y_testigos_43.1, necesidad_hipotesis_y_testigos_43.2.1⟩

#print axioms suma_valoraciones_primos_desiguales
#print axioms equivalencia_y_parametrizacion_exacta_43
#print axioms obstruccion_umbral_y_puente_choque_42_43
#print axioms puente_multiplicativo_2adico_43
#print axioms acoplamiento_paridad_y_simetria_dual_43
#print axioms necesidad_hipotesis_y_testigos_43
#print axioms teorema_43_maestro

end MILO.Teorema43Verificado
