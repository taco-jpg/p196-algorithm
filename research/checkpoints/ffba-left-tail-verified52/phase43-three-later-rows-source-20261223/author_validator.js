// Text/hash/API validation only. files is this packet; inheritedFiles is exact ancestor84eaae's49-file packet.
const {sha256,utf8,inspectLeanSource}=H;
const checks=[];function check(name,pass){checks.push({name,pass:!!pass});}
function read(p){if(!(p in files))throw new Error("missing "+p);return files[p];}
const src=read("RootEightPhaseFortyThreeThreeLaterRows.lean"),inputs=JSON.parse(read("input_bindings.json"));
const headers=JSON.parse(read("complete_headers.json")),defs=JSON.parse(read("complete_definitions.json")),api=JSON.parse(read("api_contracts.json"));
const parsed=inspectLeanSource(src),old=read("support/RootEightPhaseFortyThreeThreeLater.lean"),pres=JSON.parse(read("prior_result_preservation.json"));
check("subject SHA256",sha256(src)===inputs.subject.sha256);
check("subject UTF8",utf8(src).length===inputs.subject.bytes);
check("exact direct import",JSON.stringify(parsed.imports)===JSON.stringify([inputs.direct_import.module]));
check("four theorem bodies",Object.keys(parsed.declarations).length===4);
check("two public audits",parsed.audits.length===2);
check("no admission",!/\b(sorry|admit|unsafe|native_decide)\b/.test(src));
check("fixed source options",src.includes("set_option autoImplicit false")&&src.includes("set_option Elab.async false")&&src.includes("set_option maxRecDepth 10000")&&src.includes("set_option maxHeartbeats 4000000"));
for(const [name,x] of Object.entries(headers))check("complete header "+name,parsed.declarations[name]?.header===x.header);
for(const x of defs)check("complete definition "+x.name,src.includes(x.full_text));
check("three definitions",defs.length===3);
check("exact direct parent bytes",sha256(old)===inputs.direct_import.source_sha256);
check("no parent object invented",inputs.direct_import.object_sha256===null);
check("native pending subject",inputs.subject.status==="SOURCE_ONLY_NATIVE_AND_DIRECT_PARENT_GATE_PENDING");
check("full Env peer",sha256(read("adopted_parent/environment_full_peer.json"))===inputs.direct_import.peer_sha256);
check("Env peer correct subject",JSON.parse(read("adopted_parent/environment_full_peer.json")).subject.sha256===inputs.direct_import.source_sha256);
const all=JSON.parse(read("adopted_parent/author_publication_binding.json"));
for(const x of all.files){
 const p=x.path.slice((all.prefix+"/").length),text=inheritedFiles[p];
 check("inherited full text "+p,typeof text==="string"&&sha256(text)===x.sha256&&utf8(text).length===x.bytes);
}
check("all49 inherited files",all.files.length===49&&Object.keys(inheritedFiles).length===49);
const deps=JSON.parse(read("adopted_parent/dependency_bindings.json"));
const core=JSON.parse(inheritedFiles["accepted_context/core601.json"]);
for(const s of deps.full_support_sources)check("accepted601 supplier "+s.module,JSON.stringify(core.pairs[s.ordered_index])===JSON.stringify(s.accepted_tuple));
for(const x of api){
 const text=x.module===inputs.direct_import.module?old:inheritedFiles["support/"+x.module.replaceAll(".","/")+".lean"];
 check("complete API "+x.name,typeof text==="string"&&text.includes(x.full_text));
 check("API source hash "+x.name,typeof text==="string"&&sha256(text)===x.source_sha256);
}
check("28 exact inherited/current APIs",api.length===28);
const physical=parsed.declarations["UniformCapLeftTailDynamics.PhaseFortyThreeThreeLaterRows.returning_phase43_three_later_rows"].header;
check("entire old eight-field result",physical.includes(pres.parent_result_literal+" ∧ ThreeLaterHeadTrace Q"));
check("entire old constructor prefix",src.includes(pres.parent_constructor));
check("parent called once",(src.match(/have hprior := returning_phase43_three_later Q/g)||[]).length===1);
check("same actual W transport",src.includes("have hWactual : (Q 45).tail.tail=W")&&src.includes("[h45,hUword,List.tail_cons]"));
check("raw retains complete input",src.includes("NineDownstreamWords W V A D Z G H ∧ NineHeadRelations W A D Z G H"));
check("12 raw witnesses",src.includes("⟨w,n,v,z,s,P,E,F,Y,R,X,J,hWword"));
check("actual four source carry bounds",["P.reverse 1","F.reverse 1","Y.reverse 0","R.reverse 0"].every(x=>src.includes("exit_bound "+x)));
check("actual following quotient",src.includes("have hsquot : s=(z+exitCarry R.reverse 0)/10"));
const rows=defs.find(x=>x.name==="NineHeadRows").full_text;
check("ten exact row arms",(rows.match(/∨/g)||[]).length===9);
check("neutral r source retained",rows.includes("v=9 ∧ z=4+r ∧ s=0"));
check("neutral d source retained",rows.includes("v=13 ∧ z=9 ∧ s=d"));
check("nine source carry0",rows.includes("w=9 ∧ c=0 ∧ n=18"));
check("no new maps or induction",!src.includes("induction ")&&!src.includes("def phase46")&&!src.includes("def phase48")&&!src.includes("def phase50"));
check("no own private API reconstruction",!src.includes("mkPrivateNameCore"));
check("no phase51 consumed head rule",!src.includes("targetLeft")&&!src.includes("phase45_"));
check("zero proof/object calls",Object.values(inputs.calls).every(x=>x===0));
return {schema:"p196-k3-later-rows-author-checks/v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_total:checks.length,checks,source_sha256:inputs.subject.sha256,execution:"V8 text/hash checks only; no Lean or scalar enumeration"};