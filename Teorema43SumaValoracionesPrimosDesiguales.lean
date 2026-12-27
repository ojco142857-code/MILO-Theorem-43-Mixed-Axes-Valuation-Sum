import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3

theorem suma_valoraciones_primos_desiguales (α β γ ak bk : Nat)
    (hp : 3 + β = 2 + γ + ak) (hq : 2 + γ + α = 3 + bk) :
    α + β = ak + bk ∧ β + 1 = γ + ak := by omega

#print axioms suma_valoraciones_primos_desiguales

end CuadradosMagicos3x3
