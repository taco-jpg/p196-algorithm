function buildFinite196Native6Workflow(){
 const old=load("finite196_native5_workflow_raw"),prior=load("finite196_native5_controller_pin"),fresh=load("finite196_native6_controller_pin");if(!fresh)throw Error("Frozen controller missing");
 const text=old.replace("Copy106 exact existing objects","Copy109 exact existing objects").replaceAll("finite196 native5","finite196 native6").replaceAll("finite196-native5","finite196-native6").replaceAll(JSON.stringify(prior),JSON.stringify(fresh));
 if(!text.includes(JSON.stringify(fresh))||text.includes(JSON.stringify(prior)))throw Error("Workflow exact controller pin");return text;
}