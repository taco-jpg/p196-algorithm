"use strict";
module.exports=function runReturned(texts,artifacts){
 const source=artifacts["reproduce.mjs"];
 if(typeof source!=="string"||!source.startsWith("export function reproduce("))throw Error("Complete exported current reproducer required");
 return Function(source.replace(/^export /,"")+"\nreturn reproduce;")()(texts,artifacts);
};
