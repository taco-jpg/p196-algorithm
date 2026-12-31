/* Independent Native63 static text/JSON review. No Python, Lean, source, provider, controller, guard, network-original or ref execution. Inputs: INPUTS.json. Functions use the shared static artifact loader; helpers are pinned in INPUTS.json. */

function extract63(raw,name){const m=new RegExp("^def "+name+"\\(","m").exec(raw);if(!m)throw Error(name);const lines=raw.slice(m.index).split("\n");let n=1;while(n<lines.length&&(lines[n]===""||/^\s/.test(lines[n])))n++;return lines.slice(0,n).join("\n")+(n<lines.length?"\n":"");}

function globals63(raw){
 const values={},unresolved=[],rows=[...raw.matchAll(/^([A-Za-z_]\w*)[ \t]*=[ \t]*([^\n]*)$/gm)];
 function normalize(s){let out="",quoted=false,escaped=false;for(let i=0;i<s.length;){const c=s[i];if(quoted){out+=c;i++;if(escaped)escaped=false;else if(c==="\\")escaped=true;else if(c==='"')quoted=false;continue;}if(c==='"'){quoted=true;out+=c;i++;continue;}const m=/^(True|False|None)\b/.exec(s.slice(i));if(m){out+={True:"true",False:"false",None:"null"}[m[1]];i+=m[0].length;}else{out+=c;i++;}}return out;}
 for(const r of rows){let s=r[2].trim();try{if(s.startsWith("json.loads(")&&s.endsWith(")"))values[r[1]]=JSON.parse(JSON.parse(s.slice(11,-1)));else{if(s.startsWith("(")&&s.endsWith(")"))s="["+s.slice(1,-1)+"]";values[r[1]]=JSON.parse(normalize(s));}}catch{unresolved.push(r[1]);}}
 return{values,unresolved};
}

function preservation63(){
 const H=eval("(()=>{"+load("n63_hash_helper")+";return {textPin,equal};})()"),checks=[],eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)});
 const bound=load("n63_bound_controller"),bi=JSON.parse(load("n63_binding_inverse").raw),gi=JSON.parse(load("n63_structural_inverse").raw);
 function reverse(label,text,ops){for(let i=ops.length-1;i>=0;i--){const o=ops[i];eq(label+".reverse."+i,text.slice(o.offset,o.offset+o.after.length),o.after);text=text.slice(0,o.offset)+o.before+text.slice(o.offset+o.after.length);}return text;}
 function forward(label,text,ops){for(const[i,o]of ops.entries()){eq(label+".forward."+i,text.slice(o.offset,o.offset+o.before.length),o.before);text=text.slice(0,o.offset)+o.after+text.slice(o.offset+o.before.length);}return text;}
 const structural=reverse("binding",bound.raw,bi.operations);eq("binding.parent",H.textPin(structural),bi.parent);eq("binding.current",bound.pin,bi.current);eq("binding.forwardExact",forward("binding",structural,bi.operations),bound.raw);
 const parent=reverse("generation",structural,gi.operations);eq("generation.parent",H.textPin(parent),gi.parent);eq("generation.current",H.textPin(structural),gi.current);eq("generation.forwardExact",forward("generation",parent,gi.operations),structural);
 const extract=eval("("+load("n63_extract")+")"),fn=s=>[...s.matchAll(/^def ([A-Za-z_]\w*)\(/gm)].map(m=>m[1]),ar=s=>[...s.matchAll(/^([A-Za-z_]\w*)[ \t]*=[^\n]*$/gm)].map(m=>({name:m[1],line:m[0]}));
 const of=fn(parent),nf=fn(bound.raw),oa=ar(parent),na=ar(bound.raw),nm=Object.fromEntries(na.map(x=>[x.name,x.line]));
 eq("functionCounts",[of.length,nf.length],[175,182]);eq("assignedGlobalCounts",[oa.length,na.length],[869,913]);eq("assignmentUnique",new Set(na.map(x=>x.name)).size,913);
 for(const n of of)eq("preservedFunction."+n,extract(parent,n).trimEnd(),extract(bound.raw,n).trimEnd());
 for(const r of oa)eq("preservedAssignment."+r.name,r.line,nm[r.name]);
 eq("newFunctions",nf.filter(n=>!of.includes(n)),gi.component_inverse.map(x=>x.name));
 let edits=0;for(const c of gi.component_inverse){const body=extract(structural,c.name);eq("componentPin."+c.name,H.textPin(body),c.source_pin);eq("boundBody."+c.name,body,extract(bound.raw,c.name));if(c.parent){const prior=extract(parent,c.parent);eq("componentForward."+c.name,forward(c.name,prior,c.operations),body);eq("componentReverse."+c.name,reverse(c.name,body,c.operations),prior);edits+=c.operations.length;}}
 eq("componentEditCount",edits,136);eq("bindingCount",bi.operations.length,5);eq("generationCount",gi.operations.length,2);
 eq("codeUnits",structural.length,3540280);eq("utf8Bytes",H.textPin(structural).bytes,3540282);
 const ti=JSON.parse(load("n63_transport_inverse").raw);
 eq("transportParent",H.textPin(ti.full_parent),ti.parent);eq("transportCurrent",H.textPin(ti.full_current),ti.current);eq("transportForward",forward("transport",ti.full_parent,ti.operations),ti.full_current);eq("transportReverse",reverse("transport",ti.full_current,ti.operations),ti.full_parent);
 eq("workflowParent",H.textPin(ti.workflow.full_parent),ti.workflow.parent);eq("workflowCurrent",H.textPin(ti.workflow.full_current),ti.workflow.current);eq("workflowForward",forward("workflow",ti.workflow.full_parent,[ti.workflow.operation]),ti.workflow.full_current);eq("workflowReverse",reverse("workflow",ti.workflow.full_current,[ti.workflow.operation]),ti.workflow.full_parent);
 const a=extract(bound.raw,"current_main_execution_authority63");ti.operations.forEach((o,i)=>{eq("transportBefore."+i,a.includes(JSON.stringify(o.before)),true);eq("transportAfter."+i,a.includes(JSON.stringify(o.after)),true);});
 store("n63_preservation_checks",checks);return{checks:checks.length,failures:checks.filter(x=>!x.pass)};
}

function fieldChecks63(){
 const H=eval("(()=>{"+load("n63_hash_helper")+";return {textPin,equal};})()"),E=eval("("+load("n63_extract")+")"),P=eval("("+load("n63_globals_parser")+")"),raw=load("n63_root_frozen").raw,G=P(raw).values,checks=[],joins=[],unsupported=[];
 const eq=(id,a,b)=>{const pass=H.equal(a,b);checks.push({id,pass,...(!pass?{actual:a,expected:b}:{})});},doc=n=>JSON.parse(load("n63_"+n).raw);
 const documents={authority:doc("authority"),observation:doc("observation"),chain:doc("chain"),selection:doc("selection"),plan:doc("plan"),transport:doc("descriptor"),m:doc("manifest"),confirmation:doc("confirmation")};
 const scopes=[["current_main_execution_authority63",["authority","transport"]],["offline_history_observation63",["observation","confirmation"]],["verify_current_main_evidence_ancestry63",["chain"]],["continuation63_guard",["m","selection","plan"]]];
 for(const[fn,names]of scopes){const src=E(raw,fn),rx=/\b([A-Za-z_]\w*)((?:\["[^"]+"\])+)\s*(==|is)\s*([A-Z][A-Z0-9_]*|True|False|None|"(?:[^"\\]|\\.)*"|\d+)(?=\s|[,)\]}=])/g;
 for(const m of src.matchAll(rx)){if(!names.includes(m[1]))continue;const path=[...m[2].matchAll(/\["([^"]+)"\]/g)].map(x=>x[1]);let rhs;if(Object.hasOwn(G,m[4]))rhs=G[m[4]];else if(m[4]==="True")rhs=true;else if(m[4]==="False")rhs=false;else if(m[4]==="None")rhs=null;else{try{rhs=JSON.parse(m[4]);}catch{unsupported.push({function:fn,token:m[4]});continue;}}
 let lhs=documents[m[1]];for(const k of path)lhs=lhs?.[k];const id=fn+"."+m[1]+path.map(k=>"."+k).join(".")+"=="+m[4];eq(id,lhs,rhs);joins.push({function:fn,document:m[1],path,token:m[4],pass:H.equal(lhs,rhs)});}}
 eq("noUnparsedReferencedConstants",unsupported,[]);
 const iface=doc("interface"),author=load("n63_bound_controller"),root=load("n63_root_frozen"),inv=doc("root_freeze_inverse");let forward=author.raw;
 for(const[i,[before,after]]of inv.replacements.entries()){eq("freezeUniqueBefore."+i,forward.split(before).length-1,1);forward=forward.replace(before,after);}
 eq("freezeWholeForward",H.textPin(forward),root.pin);let reverse=root.raw;
 for(let i=inv.replacements.length-1;i>=0;i--){const[before,after]=inv.replacements[i];eq("freezeUniqueAfter."+i,reverse.split(after).length-1,1);reverse=reverse.replace(after,before);}
 eq("freezeWholeReverse",H.textPin(reverse),author.pin);eq("freezePinBefore",inv.before,author.pin);eq("freezePinAfter",inv.after,root.pin);eq("freezeCount",inv.replacements.length,4);
 for(const r of iface.root_freeze_assignments)eq("freezeValue."+r.name,G[r.name],r.root_frozen_value);
 const names=[...root.raw.matchAll(/^def (\w+)\(/gm)].map(m=>m[1]);for(const n of names)eq("freezeBody."+n,E(root.raw,n),E(author.raw,n));
 store("n63_field_checks",checks);store("n63_literal_joins",joins);return{checks:checks.length,joins:joins.length,failures:checks.filter(x=>!x.pass),unresolvedGlobals:P(raw).unresolved};
}

function cohortAndChain63(){
 const H=eval("(()=>{"+load("n63_hash_helper")+";return {equal};})()"),P=eval("("+load("n63_globals_parser")+")"),G=P(load("n63_root_frozen").raw).values,checks=[],eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)}),yes=(id,a)=>checks.push({id,pass:!!a}),doc=n=>JSON.parse(load("n63_"+n).raw);
 const m=doc("manifest"),old=doc("old_manifest"),s=doc("selection"),os=doc("old_selection"),r=doc("record62"),l=doc("ledger"),o=doc("observation"),c=doc("chain"),oc=doc("old_chain"),rc=doc("root_capture"),suffix=doc("suffix"),plan=doc("plan");
 const preserved=["subjects","runtime","partial_artifact","providers","provider_count","provider_raw_bytes","stdlib_provider","limits","native_owner","execution_order","source_revision_qualification","activation_owner","retained_foundation","legacy_checkout_archive"];
 preserved.forEach(k=>eq("manifestPreserved."+k,m[k],old[k]));eq("selectionSameSubjects",s.subjects,os.subjects);eq("selectionManifestSubjects",s.subjects,m.subjects);eq("selectionDispositions",s.source_dispositions,r.source_dispositions);
 eq("limits",m.limits,{timeout_seconds:1200,address_space_bytes:6442450944,jobs:1});eq("providerCount",m.providers.length,1073);eq("ledgerCount",l.count,756);eq("ledgerUnique",new Set(l.consumed_source_ids).size,756);
 const ids=m.subjects.map(x=>x.source.git_blob),consumed=new Set(l.consumed_source_ids),acceptedIds=new Set(m.providers.map(x=>x.source.git_blob)),installed=new Set([...m.providers.map(x=>x.module),...G.OFFICIAL_SDK_MODULES]);
 eq("subjectCounts",[m.subjects.length,m.subjects.reduce((n,t)=>n+t.audits.length,0),m.subjects.reduce((n,t)=>n+t.source.bytes,0)],[71,542,1131729]);
 eq("subjectTargets",ids,G.NATIVE63_TARGETS);eq("oldTargets",G.NATIVE63_TARGETS,G.NATIVE62_TARGETS);eq("uniqueSources",new Set(ids).size,71);eq("uniqueModules",new Set(m.subjects.map(t=>t.module)).size,71);
 m.subjects.forEach((t,i)=>{eq("wholeSubject."+i,t,old.subjects[i]);yes("noConsumed."+i,!consumed.has(t.source.git_blob));yes("noAccepted."+i,!acceptedIds.has(t.source.git_blob));t.imports.forEach(im=>yes("topologicalImport."+i+"."+im,installed.has(im)));installed.add(t.module);});
 eq("zeroConsumed62",r.consumed_sources,[]);eq("zeroEntry62",[r.original_source_invocations,r.accepted_provider_invocations,r.original_controller_invocations],[0,0,1]);
 eq("same71Record",[r.selected_source_count,r.ordered_audit_count],[71,542]);
 const prep={schema:"NATIVE63_ORIGINAL62_ZERO_CONSUMPTION_CONTINUATION",selection:G.NATIVE63_SELECTION_PIN,continuation:G.NATIVE63_CONTINUATION_PIN,original62_record:G.NATIVE62_PREENTRY_RECORD_PIN,original62_index:G.NATIVE62_PREENTRY_INDEX_PIN,original62_manifest:G.NATIVE62_ORIGINAL_MANIFEST_PIN,original62_controller:G.NATIVE62_ORIGINAL_CONTROLLER_PIN,original62_selection:G.NATIVE62_SELECTION_PIN,original62_continuation:G.NATIVE62_CONTINUATION_PIN,canonical61_record:G.NATIVE61_RECORD_PIN,canonical61_adoption:G.NATIVE62_ADOPTION_PIN,current_execution_authority:G.NATIVE63_AUTHORITY_PIN,archive_input_transport:G.NATIVE63_ARCHIVE_TRANSPORT_PIN,input_custody:G.NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY,original62_evidence_commit:G.NATIVE62_EVIDENCE_COMMIT};eq("manifestPreparation",m.preparation,prep);
 eq("authorObservationController",o.controller,load("n63_bound_controller").pin);eq("authorNestedController",o.preparation.controller,load("n63_bound_controller").pin);eq("observationManifestSHA",o.manifest_sha256,load("n63_manifest").pin.sha256);eq("observationManifestPin",o.preparation.manifest,load("n63_manifest").pin);eq("observationAncestryPin",o.evidence_ancestry_pin,load("n63_chain").pin);
 eq("authorNeedsRootObservationRebind",o.root_freeze_required,true);eq("manifestHead",m.inspected_head,c.checkpoint_parent);eq("historyNotLive",o.live_history_claimed,false);eq("historyCount",o.historical_run_ids.length,62);eq("historyLast",o.historical_run_ids.at(-1),G.NATIVE62_ORIGINAL_RUN);eq("historyNext",o.expected_next_run_number,63);
 eq("chainOld631",c.records.slice(-631),oc.records);eq("root638Exact",c.records,rc.records);
 const rebind=JSON.parse(load("n63_root_capture").raw);rebind.schema="P196_NATIVE63_AUTHENTICATED_PREFIX_WITH_NATIVE47_SUFFIX_V1";rebind.current_execution_authority=G.NATIVE63_AUTHORITY_PIN;eq("wholeRootCaptureRebind",c,rebind);
 eq("strictRawRole",c.native61_evidence_commit,G.NATIVE61_EVIDENCE_COMMIT);eq("separateAdoptionRole",c.native61_canonical_adoption_commit,G.NATIVE61_CANONICAL_ADOPTION_COMMIT);eq("failedRoleLiteral",oc.native61_evidence_commit,G.NATIVE61_CANONICAL_ADOPTION_COMMIT);
 const rows=[...c.records,...suffix.records];eq("chainCounts",[c.records.length,suffix.records.length,c.prefix_record_count,c.suffix_record_count,c.full_record_count],[638,119,638,119,757]);eq("uniqueCommits",new Set(rows.map(r=>r.commit)).size,757);
 rows.forEach((x,i)=>{yes("commitIdentity."+i,/^[0-9a-f]{40}$/.test(x.commit)&&/^[0-9a-f]{40}$/.test(x.tree));if(i+1<rows.length)yes("parentLink."+i,x.parents.includes(rows[i+1].commit));});
 eq("historicalSuffixPin",c.original47_ancestry,G.NATIVE47_ORIGINAL_ANCESTRY_PIN);eq("endEvidence",rows.at(-1).commit,G.NATIVE39_EVIDENCE_COMMIT);eq("bounds",plan.ancestry_bounds,{prefix:768,suffix:128,total:896});yes("withinBounds",c.records.length<=768&&suffix.records.length<=128&&rows.length<=896);
 for(const n of ["NATIVE62_ORIGINAL_HEAD","NATIVE62_ORIGINAL_STAGE","NATIVE62_EVIDENCE_COMMIT","NATIVE61_EVIDENCE_COMMIT","NATIVE61_CANONICAL_ADOPTION_COMMIT"])yes("requiredCommit."+n,rows.some(r=>r.commit===G[n]));
 const custody=G.NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY;eq("custodyCount",custody.length,35);eq("custodyUnique",new Set(custody.map(x=>x.git_blob)).size,35);
 for(const n of ["NATIVE62_PREENTRY_RECORD_PIN","NATIVE62_PREENTRY_INDEX_PIN","NATIVE62_ORIGINAL_FAILURE_PIN","NATIVE62_ORIGINAL_CONTROLLER_PIN","NATIVE62_ORIGINAL_MANIFEST_PIN","NATIVE62_ORIGINAL_OBSERVATION_PIN","NATIVE62_ORIGINAL_ANCESTRY_PIN","NATIVE62_ORIGINAL_ACTIVATION_PIN","NATIVE62_ORIGINAL_RUN_METADATA_PIN","NATIVE62_ORIGINAL_JOBS_METADATA_PIN","NATIVE62_ORIGINAL_ARTIFACTS_METADATA_PIN","NATIVE62_ORIGINAL_LOG_PIN","NATIVE62_SELECTION_PIN","NATIVE62_CONTINUATION_PIN","NATIVE62_AUTHORITY_PIN","NATIVE62_WORKFLOW_PIN","NATIVE62_ARCHIVE_TRANSPORT_PIN"])yes("custodyRequired."+n,custody.some(x=>H.equal(x,G[n])));
 store("n63_cohort_chain_checks",checks);return{checks:checks.length,failures:checks.filter(x=>!x.pass),sourceCount:m.subjects.length,audits:m.subjects.reduce((n,t)=>n+t.audits.length,0)};
}

function metadataChecks63(){
 const H=eval("(()=>{"+load("n63_hash_helper")+";return {textPin,equal};})()"),E=eval("("+load("n63_extract")+")"),P=eval("("+load("n63_globals_parser")+")"),checks=[],eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)}),doc=n=>JSON.parse(load("n63_"+n).raw);
 function fields(raw){const matches=[...raw.matchAll(/^  "([^"\\]+)":/gm)],parts={};for(let i=0;i<matches.length;i++){let s=raw.slice(matches[i].index,i+1<matches.length?matches[i+1].index:raw.length-2);if(s.endsWith(",\n"))s=s.slice(0,-2)+"\n";parts[matches[i][1]]=s;}return{order:matches.map(x=>x[1]),parts};}
 function assemble(parts,order){return"{\n"+order.map((k,i)=>parts[k].slice(0,-1)+(i+1<order.length?",":"")+"\n").join("")+"}\n";}
 const map={selection:"selection",transport_descriptor:"descriptor",authority:"authority",ancestry:"chain",manifest:"manifest",observation:"observation"};
 for(const[name,currentName]of Object.entries(map)){const inv=doc("data_inverse_"+name),now=load("n63_"+currentName),af=fields(now.raw);eq("dataCurrentPin."+name,now.pin,inv.current);eq("dataCurrentOrder."+name,af.order,inv.current_order);eq("dataCurrentLossless."+name,assemble(af.parts,af.order),now.raw);
 const prior={...af.parts};for(const[i,e]of inv.changed_fields.entries()){eq("dataAfterField."+name+"."+i,af.parts[e.field]??null,e.after);if(e.before===null)delete prior[e.field];else prior[e.field]=e.before;}
 const before=assemble(prior,inv.parent_order);eq("dataWholeReverse."+name,H.textPin(before),inv.parent);const restored={...prior};for(const e of inv.changed_fields){if(e.after===null)delete restored[e.field];else restored[e.field]=e.after;}eq("dataWholeForward."+name,assemble(restored,inv.current_order),now.raw);
 for(const k of inv.unchanged_fields)eq("dataUnchangedField."+name+"."+k,prior[k],af.parts[k]);
 }
 const api=doc("author_api"),iface=doc("interface"),bound=load("n63_bound_controller"),G=P(bound.raw).values,rootG=P(load("n63_root_frozen").raw).values;
 eq("apiInterface",api.all_current_bindings,iface);eq("apiCurrent",api.whole_current_controller,bound.pin);eq("apiFunctionCount",api.added_functions.length,7);
 api.added_functions.forEach(f=>{eq("apiBody."+f.name,f.full_source,E(bound.raw,f.name));eq("apiBodyPin."+f.name,H.textPin(f.full_source),f.source);});
 for(const[k,v]of Object.entries(api.added_globals))eq("apiGlobal."+k,v,G[k]);
 const activation=doc("disabled_activation");eq("templateDisabled",activation.status,"DISABLED_NATIVE63_TEMPLATE_ROOT_FREEZE_REQUIRED");eq("templateUnauthorized",activation.root_authorized_original,false);eq("templateNoParent",activation.expected_plan_parent,null);
 for(const[k,v]of Object.entries({target_git_blobs:rootG.NATIVE63_TARGETS,manifest_sha256:load("n63_manifest").pin.sha256,offline_history_pin:load("n63_observation").pin,selection_pin:rootG.NATIVE63_SELECTION_PIN,continuation_pin:rootG.NATIVE63_CONTINUATION_PIN,archive_input_transport:rootG.NATIVE63_ARCHIVE_TRANSPORT_PIN,current_execution_authority:rootG.NATIVE63_AUTHORITY_PIN,previous_original_run:rootG.NATIVE62_ORIGINAL_RUN,previous_original_job:rootG.NATIVE62_ORIGINAL_JOB}))eq("templateBinding."+k,activation[k],v);
 eq("templateSchema",activation.schema,"P196_ROOT_NATIVE63_ACTIVATION_V1");
 const s=doc("selection"),r=doc("record62"),p=doc("plan");
 eq("selectionCounts",s.counts,{subjects:71,audits:542,source_bytes:1131729,explicit_original62_uninvoked:71,original62_consumed:0,accepted_providers:1073,cumulative_consumed:756});
 eq("selectionApproval",s.source_approval,rootG.NATIVE62_FROZEN_COHORT_FACTS.root_source_approval);
 eq("planApproval",p.source_approval,s.source_approval);eq("exactDispositionOrder",s.source_dispositions,r.source_dispositions);
 eq("declaredNoSourceChanges",[s.source_changes,s.audit_changes,s.import_changes],[0,0,0]);
 store("n63_metadata_checks",checks);return{checks:checks.length,failures:checks.filter(x=>!x.pass)};
}

function custodyAndFinalBindings63(){
 const H=eval("(()=>{"+load("n63_hash_helper")+";return {textPin,equal};})()"),P=eval("("+load("n63_globals_parser")+")"),E=eval("("+load("n63_extract")+")"),raw=load("n63_root_frozen").raw,G=P(raw).values,checks=[],eq=(id,a,b)=>checks.push({id,pass:H.equal(a,b)}),yes=(id,pass,detail)=>checks.push({id,pass:!!pass,...(!pass?{detail}:{})}),doc=n=>JSON.parse(load("n63_"+n).raw);
 const mp=doc("physical_map"),old=doc("parent_map"),app=doc("final_metadata_entries"),entries=[...mp.entries,...app.entries],sha=new Set(entries.map(e=>e.sha)),paths=entries.map(e=>e.path),oldsha=new Set(old.entries.map(e=>e.sha)),chain=doc("chain"),suffix=doc("suffix"),m=doc("manifest");
 eq("mapParentPin",mp.parent_map,load("n63_parent_map").pin);eq("mapCount",mp.entries.length,3557);eq("metadataAppendCount",app.entries.length,3);eq("metadataAppendParent",app.base_map,load("n63_physical_map").pin);eq("uniquePaths",new Set(paths).size,entries.length);
 const custody=mp.entries.filter(e=>e.path.startsWith("research/checkpoints/494839-native63/input-custody/"));eq("custodyCount",custody.length,3517);eq("inheritedCount",oldsha.size,3433);
 for(const e of entries)yes("path."+e.path,e.mode==="100644"&&e.type==="blob"&&/^[0-9a-f]{40}$/.test(e.sha)&&!e.path.startsWith("/")&&!e.path.split("/").includes(".."));
 for(const pin of oldsha)yes("inheritedPin."+pin,sha.has(pin),pin);
 for(const pin of G.NATIVE63_ADDITIONAL_HISTORICAL_INPUT_CUSTODY)yes("immediatePin."+pin.git_blob,sha.has(pin.git_blob),pin);
 for(const[i,r]of[...chain.records,...suffix.records].entries())yes("metadataPin."+i,sha.has(r.metadata_pin.git_blob),r.metadata_pin);
 for(const[i,t]of m.subjects.entries())yes("sourcePin."+i,sha.has(t.source.git_blob),t.source);
 yes("noActivationPath",!paths.includes("research/checkpoints/494839-native311/ACTIVATE.json"));
 const allowedLive=["research/checkpoints/494839-native311/controller.py","research/checkpoints/494839-native311/RESTORE_MANIFEST.json",".github/workflows/research-494839-native311-once.yml"];
 eq("onlyCurrentLiveChanges",mp.entries.filter(e=>!e.path.startsWith("research/checkpoints/494839-native63/")).map(e=>e.path),allowedLive);
 for(const k of ["NATIVE63_SELECTION_PIN","NATIVE63_CONTINUATION_PIN","NATIVE63_HISTORY_COMMIT_CONFIRMATION_PIN","NATIVE63_AUTHORITY_PIN","NATIVE63_ARCHIVE_TRANSPORT_PIN","NATIVE63_PREENTRY_HELPER_PIN","NATIVE63_PREENTRY_HELPER_PEER_PIN","NATIVE63_PREENTRY_ROLE_CORRECTION_PIN","NATIVE63_PREENTRY_ROLE_INVERSE_PIN"])yes("currentControlPin."+k,sha.has(G[k].git_blob),G[k]);
 const newFn=["original62_preentry_evidence_guard","continuation63_guard","current_main_execution_authority63","offline_history_observation63","verify_current_main_evidence_ancestry63","guard63"];
 const literalBlobNames=new Set(newFn.flatMap(n=>[...E(raw,n).matchAll(/\bget_blob\(([A-Z][A-Z0-9_]*)\)/g)].map(m=>m[1])));
 for(const n of literalBlobNames)yes("directGetBlob."+n,G[n]?.git_blob&&sha.has(G[n].git_blob),G[n]);
 const obs=doc("observation"),rootObs=doc("root_observation"),ri=doc("root_observation_inverse");
 eq("rootObsBefore",load("n63_observation").pin,ri.before);eq("rootObsAfter",load("n63_root_observation").pin,ri.after);
 eq("rootObsBeforeSerialization",H.textPin(JSON.stringify(obs,null,2)+"\n"),ri.before);let forward=JSON.parse(JSON.stringify(obs));
 const patch=(x,path,v)=>{const p=path.split(".");let o=x;for(const k of p.slice(0,-1))o=o[k];o[p.at(-1)]=v;},get=(x,path)=>path.split(".").reduce((o,k)=>o?.[k],x);
 ri.changes.forEach((c,i)=>{eq("rootObsBeforeField."+i,get(forward,c.path),c.before);patch(forward,c.path,c.after);});
 eq("rootObsWholeForward",H.textPin(JSON.stringify(forward,null,2)+"\n"),ri.after);let reverse=JSON.parse(JSON.stringify(rootObs));for(let i=ri.changes.length-1;i>=0;i--){const c=ri.changes[i];eq("rootObsAfterField."+i,get(reverse,c.path),c.after);patch(reverse,c.path,c.before);}eq("rootObsWholeReverse",H.textPin(JSON.stringify(reverse,null,2)+"\n"),ri.before);
 eq("rootObsAllowedPaths",ri.changes.map(x=>x.path),["controller","preparation.controller","root_freeze_required","preparation_status","preparation.status"]);
 eq("rootObsController",rootObs.controller,load("n63_root_frozen").pin);eq("rootObsNestedController",rootObs.preparation.controller,load("n63_root_frozen").pin);eq("rootObsFrozen",rootObs.root_freeze_required,false);
 const oldDocs={m:doc("old_manifest"),selection:doc("old_selection"),plan:doc("old_plan")},oldBody=E(raw,"continuation62_guard");
 let priorJoins=0;for(const x of oldBody.matchAll(/\b(m|selection|plan)((?:\["[^"]+"\])+)\s*==\s*([A-Z][A-Z0-9_]*|"(?:[^"\\]|\\.)*"|\d+)(?=\s|[,)\]}=])/g)){let actual=oldDocs[x[1]];for(const p of x[2].matchAll(/\["([^"]+)"\]/g))actual=actual?.[p[1]];const expected=Object.hasOwn(G,x[3])?G[x[3]]:JSON.parse(x[3]);eq("archivedContinuation62."+x[0],actual,expected);priorJoins++;}
 store("n63_custody_final_checks",checks);return{checks:checks.length,failures:checks.filter(x=>!x.pass),directBlobNames:literalBlobNames.size,archivedLiteralJoins:priorJoins,mapPaths:entries.length};
}

function runIndependentNative63TextReview(){
  store('n63_extract',extract63.toString());
  store('n63_globals_parser',globals63.toString());
  return {preservation:preservation63(),fields:fieldChecks63(),cohortAndChain:cohortAndChain63(),metadata:metadataChecks63(),custodyAndFinalBindings:custodyAndFinalBindings63()};
}
