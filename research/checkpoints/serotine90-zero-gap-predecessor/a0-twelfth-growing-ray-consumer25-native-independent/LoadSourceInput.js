"use strict";
function loadA0Consumer25IndependentSourceInput(raw, U) {
  const expected={bytes:3158132,computed_git_blob:"6ee35158ea0a1549a326d032de37f6a96923ae87",sha256:"99ad4559fa5618b24cd25304c3af80101dbc56a324365a899b9b69d37942bf46"};
  if(typeof raw!=="string")throw Error("Complete exact source input body required");
  const observed=U.rawIdentity(U.utf8Encode(raw,16777216));
  for(const k of ["bytes","computed_git_blob","sha256"])if(observed[k]!==expected[k])throw Error("Source input identity mismatch: "+k);
  const value=JSON.parse(raw);
  if(value.runtime.length!==12||value.inverse.pair_count!==7||value.inverse.stage_count!==23||value.inverse.position_count!==23||Object.keys(value.inverse.pool).length!==77)throw Error("Incomplete source input");
  return value;
}
