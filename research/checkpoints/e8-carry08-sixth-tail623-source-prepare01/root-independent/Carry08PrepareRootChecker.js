function(){
const H=eval(load("RootRecoveryUtilitiesSource")),G=eval(load("RootGitObjectIntegrityUtilitiesSource")),checks=[];
const req=(ok,label,data={})=>{checks.push({label,status:ok?"PASS":"FAIL",...data});if(!ok){store("Carry08PrepareRootControlChecks",checks);throw Error(label)}};
const eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b));
const inv=load("Carry08PrepareInverses"),api=load("Carry08PrepareControlAPI"),old=load("Carry07PrepareExecutedDriverText"),cur=load("Carry08PrepareDriverText");
let work=old;
for(let i=0;i<inv.driver.edits.length;i++){const e=inv.driver.edits[i];req(work.slice(e.start_utf16,e.start_utf16+e.old_text.length)===e.old_text,"driver forward exact region",{index:i,label:e.label});const op=G.textPin(e.old_text),np=G.textPin(e.new_text);req((!e.old_pin||eq(op,e.old_pin))&&(!e.new_pin||eq(np,e.new_pin)),"driver region content identities",{index:i,old:op,current:np,declared:!!e.old_pin});work=work.slice(0,e.start_utf16)+e.new_text+work.slice(e.start_utf16+e.old_text.length);}
req(work===cur,"complete current driver reconstructed");
for(let i=inv.driver.edits.length-1;i>=0;i--){const e=inv.driver.edits[i];req(work.slice(e.start_utf16,e.start_utf16+e.new_text.length)===e.new_text,"driver reverse exact region",{index:i});work=work.slice(0,e.start_utf16)+e.old_text+work.slice(e.start_utf16+e.new_text.length);}
req(work===old,"complete executed baseline driver restored");
work=load("Carry07PrepareExecutedWorkflowText");
for(const[eindex,e]of inv.workflow.groups.entries()){req(work.split(e.old_text).length-1===e.occurrences,"workflow exact occurrence count",{index:eindex});work=work.split(e.old_text).join(e.new_text);}
req(work===load("Carry08PrepareWorkflowText"),"complete workflow forward");
for(const e of [...inv.workflow.groups].reverse())work=work.split(e.new_text).join(e.old_text);
req(work===load("Carry07PrepareExecutedWorkflowText"),"complete executed workflow reverse");
for(let i=0;i<inv.json_transforms.length;i++){const tr=inv.json_transforms[i],ot=load("Carry08PrepareJsonOld"+i+"Text"),nt=load("Carry08PrepareJsonNew"+i+"Text");req(eq(G.textPin(ot),tr.old_pin)&&eq(G.textPin(nt),tr.new_pin),"JSON whole pins",{artifact:tr.artifact});let v=JSON.parse(ot);for(const e of tr.changes){req(Object.hasOwn(v,e.key)===e.old_present&&(!e.old_present||eq(v[e.key],e.old_value)),"JSON complete old root value",{artifact:tr.artifact,key:e.key});if(e.new_present)v[e.key]=e.new_value;else delete v[e.key];}const nt2=JSON.stringify(Object.fromEntries(tr.new_key_order.map(k=>[k,v[k]])),null,2)+"\n";req(nt2===nt,"JSON whole forward",{artifact:tr.artifact});for(const e of [...tr.changes].reverse()){req(Object.hasOwn(v,e.key)===e.new_present&&(!e.new_present||eq(v[e.key],e.new_value)),"JSON complete new root value",{artifact:tr.artifact,key:e.key});if(e.old_present)v[e.key]=e.old_value;else delete v[e.key];}const ot2=JSON.stringify(Object.fromEntries(tr.old_key_order.map(k=>[k,v[k]])),null,2)+"\n";req(ot2===ot,"JSON whole reverse",{artifact:tr.artifact});}
function spans(t){const m=[...t.matchAll(/^def ([A-Za-z_]\w*)\(/gm)];return m.map((x,i)=>{const guard=t.indexOf("\nif __name__",x.index);const end=m[i+1]?.index??(guard>=0?guard:t.length);return{name:x[1],start:x.index,end,text:t.slice(x.index,end)};});}
const of=spans(old),nf=spans(cur);req(of.length===42&&nf.length===42&&api.functions.length===42,"all42 complete functions");let unchanged=0;const changed=[];
for(let i=0;i<nf.length;i++){const a=of[i],b=nf[i],f=api.functions[i];req(a.name===b.name&&b.name===f.name,"complete function order",{index:i});req(b.start===f.start_utf16&&b.end===f.end_utf16&&b.text===f.whole_text,"complete current function API span",{name:b.name});req(eq(G.textPin(a.text),f.baseline_pin)&&eq(G.textPin(b.text),f.current_pin),"function pins",{name:b.name});req((a.text===b.text)===f.unchanged,"function unchanged classification",{name:b.name});if(a.text===b.text)unchanged++;else changed.push(b.name);}
req(unchanged===36&&eq(changed,api.changed_function_names),"only six declared functions change");req(old.slice(of.at(-1).end)===cur.slice(nf.at(-1).end),"exact top-level entrypoint trailer");
const peer=load("Carry08PrepareGenuineSupplier"),rows=load("Carry08PrepareFullSupplierChecks"),p=load("Carry08PrepareSourcePacket"),f=p.full_files.find(f=>f.path.endsWith("/EightBulkPhaseNineCarryRefinement.lean"));
req(peer.schema==="p196.genuine-source-review.v1"&&peer.status==="SOURCE_REVIEW_PASS_UNCOMPILED_PENDING_FRESH_LIVE_BINDING_AND_FIRST_NATIVE","exact supplied root review schema");
req(eq(peer.source,{git_blob:f.git_blob,sha256:f.sha256,bytes:f.bytes})&&peer.source_packet.git_blob==="3e0a239c94dd9eebf471300862d38149e839b5c8","source identity across review and selected source");
req(peer.checks.count===1266&&peer.checks.status==="ALL_PASS"&&Array.isArray(rows)&&rows.length===1266&&rows.every(c=>c.status==="PASS"),"complete actual source supplier checks");
req(eq(peer.checks.payload,load("Carry08PrepareFullSupplierChecksPin")),"supplier checks entire content identity");
req(peer.new_native_acceptance===false&&peer.new_mathematical_acceptance===false,"source-only supplier status");
for(const k of ["original_artifact_acquisitions","original_log_acquisitions","ref_writes","runtime_invocations"])req(peer[k]===0,"supplier actual zero action",{key:k});
req(eq(load("Carry07PrepareExecutedOuter").limits,load("Carry08PrepareOuter").limits),"unchanged outer limits");
req(inv.resource_changes===0&&inv.mathematical_source_edits_by_this_control_derivative===0,"no resource or Lean source change");
store("Carry08PrepareRootControlChecks",checks);store("Carry08PrepareRootFunctionSpans",{baseline:of,current:nf});
return{checks:checks.length,all_pass:true,whole_driver_inverse:true,whole_workflow_inverse:true,json_units:7,complete_functions:42,unchanged_functions:unchanged,changed};
}
