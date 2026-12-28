"use strict";
function runReturnedMjs(source,files){
 const body=source.split("\n// CLI_ONLY\n")[0].replace("export function reproduce","function reproduce");
 return new Function(body+"\nreturn reproduce;")()(files);
}
module.exports={runReturnedMjs};
