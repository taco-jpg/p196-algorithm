function assembleObservationNine(base, input) {
 const patches=[];
 let output=base;
 function replace(label,before,after){
  const at=output.indexOf(before);
  if(at<0||output.indexOf(before,at+before.length)>=0)throw Error("Unique change missing: "+label);
  patches.push({label,offset_utf16:at,before,after});
  output=output.slice(0,at)+after+output.slice(at+before.length);
 }
 const oldStem="original196-prebadge-observation-prefix-three-current9-artifact-only";
 const newStem=input.live.prefix.split("/").pop();
 for(const [name,body] of Object.entries(input.adaptations))replace("function "+name,input.base_defs[name],body);
 replace("controller description",output.slice(output.indexOf('"""'),output.indexOf('"""',output.indexOf('"""')+3)+3),
  '"""Nine fresh Observation cache and remaining modules over eleven exact accepted copies.\nRoot alone reviews, freezes, activates and creates the original bindings.\nThe complete typed drivers retain 531 assertions and 13 ordered audit endpoints.\nAll source bytes and native/provider/time guards remain fixed; artifact capacity is 23 plus one fallback.\nFinite entry cutoff may leave later subjects unentered; no completion guarantee is asserted.\n"""');
 for(const [i,line]of output.split("\n").entries()){
  if(line.includes(oldStem)){
   const changed=line.split(oldStem).join(newStem);
   replace("live artifact namespace line "+i,line,changed);
  }
 }
 replace("live owner","OWNER_ANCHOR = 8297535583","OWNER_ANCHOR = "+input.live.owner);
 replace("live marker",'CLAIM_MARKER = "ORIGINAL196_PREBADGE_OBSERVATION_PREFIX_THREE_CURRENT9_HOSTED_RESERVED"','CLAIM_MARKER = '+JSON.stringify(input.live.marker));
 const oldAdmission="FFBA_ROOT_OBSERVATION_PREFIX_THREE9_FIRST_ENTRY_ADMISSIONS_V1";
 for(const [i,line]of output.split("\n").entries())if(line.includes(oldAdmission))replace("admission namespace line "+i,line,line.split(oldAdmission).join(input.live.admission));
 const sourceLine=output.split("\n").find(l=>l.startsWith("TARGET_SOURCES = "));
 replace("exact nine selected source IDs",sourceLine,"TARGET_SOURCES = ("+input.specs.map(s=>JSON.stringify(s.source.git_blob)).join(", ")+",)");
 const excludedLine=output.split("\n").find(l=>l.startsWith("EXCLUDED_PRIOR_SOURCES = "));
 replace("consumed and copied exclusions",excludedLine,"EXCLUDED_PRIOR_SOURCES = ("+input.excluded.map(x=>JSON.stringify(x)).join(", ")+",)");
 const specStart=output.indexOf("TARGET_SPECS = json.loads(r'''"),specEnd=output.indexOf("''')",specStart)+4;
 replace("complete current target specifications",output.slice(specStart,specEnd),"TARGET_SPECS = json.loads(r'''"+JSON.stringify(input.specs,null,2)+"''')");
 const constants=[
  ["SOURCE_REVIEW",input.source_review],["IMPORTED_DRIVERS",input.drivers],
  ["OBSERVATION_PROVIDER_SPECS",input.providers.compiled_proof_providers.slice(3)],
  ["OBSERVATION_EVIDENCE_PINS",input.original_pins],
  ["OBSERVATION_PHYSICAL_PINS",input.physical_pins],
  ["OBSERVATION_TRANSPORT_EXECUTIONS",input.transport_executions]
 ].map(([name,value])=>name+" = json.loads(r'''"+JSON.stringify(value,null,2)+"''')").join("\n\n")+"\n\nOBSERVATION_COPY_VALIDATED = False\n\n";
 const helpers=constants+input.original_helper+"\n\n"+input.physical_helper01+"\n\n"+input.physical_helper02+"\n\n";
 replace("bounded original and physical copied-pair validators","def hydrate_providers():",helpers+"def hydrate_providers():");
 let back=output;
 for(const p of patches.slice().reverse()){
  if(back.slice(p.offset_utf16,p.offset_utf16+p.after.length)!==p.after)throw Error("Inverse mismatch "+p.label);
  back=back.slice(0,p.offset_utf16)+p.before+back.slice(p.offset_utf16+p.after.length);
 }
 if(back!==base)throw Error("Whole inverse mismatch");
 return{controller:output,patches,exact_inverse:true};
}
