"use strict";
function run(texts,artifacts){return new Function(artifacts["reproduce.mjs"].replace("export function reproduce","function reproduce")+";return reproduce;")()(texts,artifacts);}
module.exports={run};
