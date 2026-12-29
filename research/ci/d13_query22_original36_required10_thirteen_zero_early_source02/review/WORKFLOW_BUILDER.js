function buildRequired10Workflow(oldText,oldCheckout,newCheckout,oldPreflight,newPreflight,config,basePins,currentPins){
 let s=oldText;const edits=[];
 function one(a,b){const at=s.indexOf(a);if(at<0||s.indexOf(a,at+a.length)>=0)throw Error("Missing/ambiguous workflow literal");edits.push({start:at,old:a,new:b});s=s.slice(0,at)+b+s.slice(at+a.length);}
 function all(a,b){while(s.includes(a)){const at=s.indexOf(a);edits.push({start:at,old:a,new:b});s=s.slice(0,at)+b+s.slice(at+a.length);}}
 function indent(raw){return raw.replace(/\n$/,"").split("\n").map(x=>"          "+x).join("\n")+"\n";}
 one(indent(oldCheckout),indent(newCheckout));
 one(indent(oldPreflight),indent(newPreflight));
 all("research/ci/d13_query22_reviewed_remaining16_thirteen_one_source03",config.package);
 all("research/d13-query22-reviewed-remaining16-thirteen-one-source03-ci",config.branch);
 all(".github/workflows/research-d13-query22-reviewed-remaining16-thirteen-one-source03-ci.yml",config.workflow);
 all("d13-query22-reviewed-remaining16-thirteen-one-source03",config.output_prefix);
 one(basePins.caller.sha256,currentPins.caller.sha256);
 one(basePins.envelope.sha256,currentPins.envelope.sha256);
 one(basePins.manifest.sha256,currentPins.manifest.sha256);
 one(basePins.checkout.sha256,currentPins.checkout.sha256);
 one(basePins.report.sha256,currentPins.report.sha256);
 one(basePins.publisher.sha256,currentPins.publisher.sha256);
 one(basePins.gate_delta.sha256,currentPins.gate_delta.sha256);
 one('root/"deltas/GATE.json"','root/"deltas/gate.json"');
 one("Verify16 targets with reviewed first-source repair and qualified accepted dependencies","Verify10 original36-required targets with reviewed first-source repair and qualified accepted dependencies");
 return{text:s,edits};
}