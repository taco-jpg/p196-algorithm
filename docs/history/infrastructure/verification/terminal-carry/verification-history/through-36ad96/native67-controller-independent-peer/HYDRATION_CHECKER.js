function checkHydration67(i,H,functionsFromPythonText){
 const checks=[],failures=[],canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
 const eq=(label,a,b)=>{const pass=canon(a)===canon(b);checks.push({label,pass});if(!pass)failures.push({label,actual:a,expected:b});};
 const truth=(label,b)=>eq(label,!!b,true);
 function region(label,before,after,ops,oldKey="before",newKey="after"){
  let text=before;for(const [n,o]of ops.entries()){eq(label+" old region "+n,text.slice(o.offset_utf16,o.offset_utf16+o[oldKey].length),o[oldKey]);text=text.slice(0,o.offset_utf16)+o[newKey]+text.slice(o.offset_utf16+o[oldKey].length);}eq(label+" whole forward",text,after);
  let restored=after;for(const [n,o]of [...ops].reverse().entries()){eq(label+" new region "+n,restored.slice(o.offset_utf16,o.offset_utf16+o[newKey].length),o[newKey]);restored=restored.slice(0,o.offset_utf16)+o[oldKey]+restored.slice(o.offset_utf16+o[newKey].length);}eq(label+" whole reverse",restored,before);
 }
 for(const kind of ["script","workflow"]){const doc=i.hydrationInverse[kind],old=i[kind+"Old"],current=i[kind+"Current"];eq(kind+" full original inverse text",doc.old_source,old.raw);eq(kind+" full new inverse text",doc.new_source,current.raw);eq(kind+" original pin",doc.old,old.pin);eq(kind+" current pin",doc.current,current.pin);region(kind,old.raw,current.raw,doc.operations);}
 eq("seven script substitutions",i.hydrationInverse.script.operations.length,7);eq("one workflow path substitution",i.hydrationInverse.workflow.operations.length,1);
 region("new core hydration binding",i.coreOld.raw,i.coreCurrent.raw,i.coreDelta.operations);
 region("whole held controller hydration binding",i.controllerOld.raw,i.controllerCurrent.raw,[i.coreDelta.controller_operation]);
 region("full additive controller",i.parentText,i.controllerCurrent.raw,i.wholeInverse.operations,"old","new");
 eq("executed parent pin",H.textPin(i.parentText),i.wholeInverse.parent);eq("current controller pin",i.controllerCurrent.pin,i.wholeInverse.successor);
 const oldFunctions=functionsFromPythonText(i.parentText),newFunctions=functionsFromPythonText(i.controllerCurrent.raw),currentByName=new Map(newFunctions.map(x=>[x.name,x]));
 eq("historical functions",oldFunctions.length,197);eq("current functions",newFunctions.length,205);eq("unique function names",new Set(newFunctions.map(x=>x.name)).size,205);
 for(const f of oldFunctions)eq("literal historical function "+f.name,currentByName.get(f.name)?.text,f.text);
 truth("complete artifact helper retained",i.controllerCurrent.raw.includes(i.artifactHelper.raw));
 const oldCoreFunctions=new Map(functionsFromPythonText(i.coreOld.raw).map(x=>[x.name,x]));
 for(const name of ["original66_continuation67","current_main_evidence67","main67"])eq("unchanged nontransport current function "+name,currentByName.get(name).text,oldCoreFunctions.get(name).text);
 const parseGlobals=text=>{const out={};for(const l of text.split("\n")){const q=/^([A-Z][A-Z0-9_]*)\s*=\s*(.*)$/.exec(l);if(!q)continue;try{out[q[1]]=q[2].startsWith("json.loads(")?JSON.parse(JSON.parse(q[2].slice(11,-1))):JSON.parse(q[2]);}catch{}}return out;};
 const c=parseGlobals(i.coreCurrent.raw),s=parseGlobals(i.scriptCurrent.raw);

 for(const [key,value]of Object.entries({NATIVE67_AUTHORITY_PIN:i.authorityCurrent.pin,NATIVE67_AUTHORITY_TEMPLATE_PIN:i.authorityCurrent.pin,NATIVE67_TRANSPORT_PIN:i.transportCurrent.pin,NATIVE67_WORKFLOW_PIN:i.workflowCurrent.pin,NATIVE67_HYDRATION_SCRIPT_PIN:i.scriptCurrent.pin,NATIVE67_HYDRATION_PATH:"research/checkpoints/494839-native67/prepare_archive_objects.py"}))eq("current constant "+key,c[key],value);
 const transport=JSON.parse(i.transportCurrent.raw),authority=JSON.parse(i.authorityCurrent.raw),oldAuthority=JSON.parse(i.authorityOld.raw),donor=JSON.parse(i.authorityDonor.raw),coordination=JSON.parse(i.coordination.raw);
 for(const kind of ["transport","authority"]){const d=i.metadataInverse[kind],old=i[kind+"Old"],cur=i[kind+"Current"];eq(kind+" inverse original pin",d.old,old.pin);eq(kind+" inverse current pin",d.current,cur.pin);eq(kind+" complete original value",d.old_value,JSON.parse(old.raw));eq(kind+" complete current value",d.current_value,JSON.parse(cur.raw));}
 const expected={...oldAuthority,archive_input_transport:i.transportCurrent.pin,archiving_commit:donor.archiving_commit,archiving_coordination:donor.archiving_coordination};eq("exact three-field authority correction",authority,expected);
 eq("retained archive coordination",authority.archiving_coordination,i.coordination.pin);eq("coordination exact original authority",authority.archiving_commit,s.ARCHIVING_COMMIT);
 eq("authority disabled",authority.status,"UNACTIVATED_TEMPLATE");eq("authority unauthorized until Root",authority.root_authorized_current_execution,false);eq("authority generation",authority.expected_run_number,67);
 for(const [key,value]of Object.entries({schema:"P196_NATIVE65_PINNED_ARCHIVE_OBJECT_TRANSPORT_V1",status:"ROOT_FROZEN_COORDINATED_PREENTRY_TRANSPORT",repository:"taco-jpg/p196-algorithm",archive_commit:s.ARCHIVE_COMMIT,archive_tree:s.ARCHIVE_TREE,script_path:s.SCRIPT_PATH,script:i.scriptCurrent.pin,workflow:i.workflowCurrent.pin,controller_lazy_fetch:false,worktree_replacement:false,ref_updates:false,compiler_invocations:0,provider_invocations:0,execution_generation:67,current_selection:c.NATIVE67_SELECTION_PIN,current_registry:c.NATIVE67_REGISTRY_PIN,current_consumption:c.NATIVE67_CUMULATIVE_PIN}))eq("transport field "+key,transport[key],value);
 for(const [key,value]of Object.entries({schema:"P196_ROOT_ARCHIVE_INPUT_COORDINATION_V1",status:"ROOT_COORDINATED_ROUTE_AUTHORIZED",repository:"taco-jpg/p196-algorithm",archiving_commit:s.ARCHIVING_COMMIT,archive_snapshot:s.ARCHIVE_COMMIT,live_tree_restoration:false,source_branch_restoration:false,native_owner:"/root"}))eq("coordination field "+key,coordination[key],value);
 eq("coordination evidence one",coordination.coordination_evidence,[i.coordinationEvidence.pin]);
 const script=i.scriptCurrent.raw,guard=currentByName.get("guard67").text;
 for(const fragment of ['os.environ.get("GITHUB_RUN_NUMBER") == "67"','activation["status"] == "ROOT_ACTIVATE_NATIVE67_MEASURED_CONTINUATION"','activation["previous_original_run"] == 52913307629','activation["previous_original_job"] == 163815700704','authority["schema"] == "P196_NATIVE67_CURRENT_MAIN_AUTHORITY_V1"'])truth("hydration current literal "+fragment,script.includes(fragment));
 for(const fragment of ['NATIVE67_TRANSPORT_PIN','NATIVE67_WORKFLOW_PIN','NATIVE67_HYDRATION_SCRIPT_PIN','NATIVE67_HYDRATION_PATH','"p196-native65-archive-transport.json"','"P196_NATIVE65_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1"'])truth("guard transport literal "+fragment,guard.includes(fragment));
 truth("no stale65 transport constants in current guard",!/\bNATIVE65_(?:TRANSPORT_PIN|WORKFLOW_PIN|HYDRATION_SCRIPT_PIN|HYDRATION_PATH)\b/.test(guard));
 truth("workflow calls new script",i.workflowCurrent.raw.includes("run: python3 "+s.SCRIPT_PATH));truth("workflow passes same readonly token",i.workflowCurrent.raw.includes("GITHUB_TOKEN: $"+"{{ github.token }}"));
 truth("shared inherited receipt schema",script.includes('"schema": "P196_NATIVE65_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1"'));truth("shared inherited receipt path",script.includes('"p196-native65-archive-transport.json"'));
 return{schema:"P196_NATIVE67_INDEPENDENT_HYDRATION_AND_CONTROL_COMPARISONS_V1",count:checks.length,checks,findings:failures.length,failures,scope:"Exact source text, whole inverses and literal field comparisons; no controller, guard, hydration, provider or source execution."};
}