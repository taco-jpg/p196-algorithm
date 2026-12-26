const fs=require("fs"),vm=require("vm");
const input=JSON.parse(fs.readFileSync(process.argv[2],"utf8"));
const context={TextEncoder};vm.createContext(context);
vm.runInContext(input.hash_program+"\n"+input.tree_program+"\n"+input.builder_program+"\n"+input.verifier_program,context);
context.inputs=input.inputs;context.programs={builder:input.builder_program,verifier:input.verifier_program};
vm.runInContext("globalThis.built=buildE17R2({pinText,computeGitTrees},inputs,programs); globalThis.report=verifyE17R2({pinText,computeGitTrees},inputs,built);",context);
process.stdout.write(JSON.stringify(context.report,null,2)+"\n");
