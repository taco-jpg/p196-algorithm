# Two consecutive growths and three flat clocks

`TwoGrowthComplementRay.lean` (640d81e9b07a75cb61a562722d080e52ef252249) extends the original numeric complement-state formulation to the cyclic GGFFF calendar (equivalently GFFFG). The five-clock macro increases the padded interior width by two. Its exact actual safety gate includes both flat symmetric-interior exceptions; under perpetual gate the first two mirrored digit pairs of the reduced state are necessarily 4/4 and 6/6. An actual finite starting state satisfying the gate forever would prove decimal Lychrel existence; no such state is established here.

Dependency: `VariableClockBadDebt.lean` (98a1dbb4a5e8ba430ddeb94e6130f589a5b2bec1), with its existing recursive imports. Independent root replay: Lean 4.19.0 warnings-as-errors and official lean4checker both succeeded for all 13 printed endpoints; standard axioms only.
