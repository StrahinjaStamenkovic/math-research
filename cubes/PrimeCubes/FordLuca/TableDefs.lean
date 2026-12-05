import FordLuca.Witness
import FordLuca.TableData
import FordLuca.Numerics

/-! # Witness-table definitions and the kernel check (kept separate so it is built once) -/

namespace FordLuca

/-- The whole table is valid and complete. -/
def tableOK (r : ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a := r.1; let p₀ := r.2.2.2
  decide (p₀ ≤ 16384) && (tableFor a).all (fun t => validRow a t.1 t.2.1 t.2.2) &&
    ((List.range p₀).filter (fun n => 2 ≤ n && noSmallDiv n) == (tableFor a).map (·.1))

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
theorem table_ok : smallParams.all tableOK = true := by decide +kernel

end FordLuca
