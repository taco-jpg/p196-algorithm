"use strict";
module.exports=function runReturned(texts,artifacts){const s=artifacts["reproduce.mjs"];if(typeof s!=="string"||!s.startsWith("export function reproduce("))throw Error("Complete exported reproducer required");return Function(s.replace(/^export /,"")+"\nreturn reproduce;")()(texts,artifacts);};
