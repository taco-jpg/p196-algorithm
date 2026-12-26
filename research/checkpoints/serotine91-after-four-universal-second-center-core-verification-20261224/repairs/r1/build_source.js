(original) => { const before = "    rw [hS,hSL]\n    decide\n"; if (original.split(before).length !== 2) throw Error("unique source repair"); return original.replace(before, "    rw [hS,hSL]\n"); }
