function buildFinite196Native4Workflow(){
 const old=load("finite196_native3_workflow_raw"),prior=load("finite196_native3_controller_pin"),fresh=load("finite196_native4_controller_pin");if(!fresh)throw Error("Frozen controller missing");
 let text=old.replaceAll("finite196 native3","finite196 native4").replaceAll("finite196-native3","finite196-native4").replaceAll(JSON.stringify(prior),JSON.stringify(fresh)).replace("Copy94 qualified objects and verify four fresh Lean sources","Copy106 exact existing objects and verify frozen fresh Lean sources");
 if(!text.includes(JSON.stringify(fresh))||text.includes(JSON.stringify(prior)))throw Error("Workflow exact controller pin");return text;
}