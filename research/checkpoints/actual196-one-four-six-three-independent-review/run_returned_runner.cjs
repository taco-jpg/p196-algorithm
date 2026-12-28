"use strict";
function runReturned(source,texts,artifacts){
 const marker="export function reproduce";
 if(typeof source!=="string"||source.split(marker).length!==2)throw Error("One complete exported reproducer required");
 const adapted=source.replace(marker,"function reproduce");
 return Function(adapted+"\nreturn reproduce;")()(texts,artifacts);
}
module.exports={runReturned};
