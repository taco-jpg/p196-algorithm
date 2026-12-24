"""Mechanically group the five source-only proof components without running Lean."""
from pathlib import Path

root = Path(__file__).resolve().parent
components = ["ThirdWords", "ThirdPolynomial", "ThirdArithmetic", "ThirdSmallA", "ThirdNoReturn"]
text = "import P196.X07FourStep.Complete\nimport LeadingResidue\n\n"
text += "/-! SOURCE ONLY: mechanical grouping of five uncompiled proof bodies. -/\n\n"
for component in components:
    source = (root / (component + ".lean")).read_text()
    source = "\n".join(line for line in source.splitlines() if not line.startswith("import "))
    text += "/- Component: " + component + " -/\n" + source.strip() + "\n\n"
(root / "ThirdComplete.lean").write_text(text)
