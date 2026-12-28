const {H,U}=new Function(prelude+"return {H,U};")();
const run=new Function(checker+"return checkIncomingNativePackage;")();
const report=run(JSON.parse(input),H,U);
return U.json(report);
