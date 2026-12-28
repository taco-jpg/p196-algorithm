"use strict";
function run(texts,artifacts){const source=artifacts["reproduce.mjs"].replace("export function reproduce","function reproduce");return new Function(source+";return reproduce;")()(texts,artifacts);}
module.exports={run};
