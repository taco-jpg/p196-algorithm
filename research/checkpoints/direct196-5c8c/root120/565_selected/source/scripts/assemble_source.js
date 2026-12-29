return function assemble(F) { return ["prefix","growing","predicate","public"].map(k=>F["assembly/"+k+".lean.part.txt"]).join(""); };
