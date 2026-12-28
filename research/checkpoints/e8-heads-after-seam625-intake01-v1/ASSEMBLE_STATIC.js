(function assembleHeadsIntakeStaticInputs(inventory,bodiesByGit,G){
 const B={};for(const row of inventory.inputs){const t=bodiesByGit[row.pin.git_blob];if(typeof t!=="string")throw Error("Missing complete ordinary body "+row.role);const p=G.textPin(t);for(const k of ["git_blob","sha256","bytes"])if(p[k]!==row.pin[k])throw Error("Input identity "+row.role+" "+k);B[row.role]=t;}return B;
})