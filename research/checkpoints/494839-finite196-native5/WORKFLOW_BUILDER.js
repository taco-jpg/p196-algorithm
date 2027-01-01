function buildFinite196Native5Workflow(){
 const old=load("finite196_native4_workflow_raw"),prior=load("finite196_native4_controller_pin"),fresh=load("finite196_native5_controller_pin");if(!fresh)throw Error("Frozen controller missing");
 const text=old.replaceAll("finite196 native4","finite196 native5").replaceAll("finite196-native4","finite196-native5").replaceAll(JSON.stringify(prior),JSON.stringify(fresh));
 if(!text.includes(JSON.stringify(fresh))||text.includes(JSON.stringify(prior)))throw Error("Workflow exact controller pin");return text;
}