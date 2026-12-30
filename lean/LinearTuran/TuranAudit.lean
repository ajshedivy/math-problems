import Turan
import Lean
open Lean LinearTuran
#check @conjecture_5_1_false
#check @conjecture_5_2_false
#check @card_le
#check @card_le_sharp
#check @card_le_two_mul_div
#check @card_le_two_mul_div_sharp
-- control: the definitions are satisfiable, i.e. HasC3 and HasP4pp and HasP5 are not always false
example : HasC3 ({{0,1,2},{2,3,4},{0,4,5}} : Finset (Finset (Fin 6))) :=
  ⟨{0,1,2}, by decide, {2,3,4}, by decide, {0,4,5}, by decide, 2, 4, 0, by decide⟩
example : HasP4pp ({{0,1,2},{2,3,4},{4,5,6},{6,7,8},{2,9,10}} : Finset (Finset (Fin 11))) :=
  ⟨{0,1,2}, by decide, {2,3,4}, by decide, {4,5,6}, by decide, {6,7,8}, by decide, {2,9,10}, by decide, by unfold IsP4; decide, by decide⟩
example : HasP5 ({{0,1,2},{2,3,4},{4,5,6},{6,7,8},{8,9,10}} : Finset (Finset (Fin 11))) :=
  ⟨{0,1,2}, by decide, {2,3,4}, by decide, {4,5,6}, by decide, {6,7,8}, by decide, {8,9,10}, by decide, by unfold IsP4; decide, by decide⟩
-- every declaration of the file: which axioms, any sorry, any axiom declared by the file itself
run_cmd do
  let env ← getEnv
  let some i := env.getModuleIdx? `Turan | throwError "no module"
  let mut ax : Array Name := #[]; let mut n : Nat := 0
  for c in env.header.moduleData[i.toNat]!.constNames do
    n := n+1
    if let some (.axiomInfo _) := env.find? c then logInfo m!"DECLARED AXIOM {c}"
    for a in ← collectAxioms c do if !ax.contains a then ax := ax.push a
  logInfo m!"{n} declarations; axioms used by any of them: {ax}"
