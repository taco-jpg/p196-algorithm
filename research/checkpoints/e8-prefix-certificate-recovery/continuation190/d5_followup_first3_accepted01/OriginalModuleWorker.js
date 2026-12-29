
const get=suffix=>{const f=manifest.files.find(f=>f.relative===("evidence/"+target.short+"/"+suffix));if(!f)throw Error("Missing "+suffix);return {pin:f,text:bodies[f.git_blob]};};
const resultFile=get("hosted01/RESULT.json"),r=JSON.parse(resultFile.text),checks=[];
const ok=(check,pass)=>checks.push({check,pass:!!pass});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const endpoint=target.endpoints[0],range=target.original_source_record.range;
const source=manifest.files.find(f=>f.relative==="input_sources/"+target.relative);
const object=manifest.files.find(f=>f.relative==="new_objects/"+target.module.replaceAll(".","/")+".olean");
ok("Source/endpoint/module retain exact original selection",r.module===target.module&&target.endpoints.length===1&&["git_blob","bytes","sha256"].every(k=>r.source[k]===target.source_pin[k]&&source?.[k]===target.source_pin[k]));
ok("Original RESULT has three accepted stages with no old proof repeat",r.status==="PASS_STRICT_REPLAY_IMPORTED_AXIOMS"&&r.old_proof_repeat===0&&r.stages.length===3);
ok("RESULT binds exact native plan and restoration",r.plan_sha256===nativePin.sha256&&r.restoration_sha256===restorePin.sha256);
ok("Original object is unchanged through replay and import",r.object_unchanged_after_replay_and_import===true&&object?.bytes===r.object.bytes&&object?.sha256===r.object.sha256&&r.object.path==="/tmp/p196-root190-d5tail34prefix5/objects/"+target.module.replaceAll(".","/")+".olean");
const allowed=["Classical.choice","Quot.sound","propext"];
ok("Exactly one endpoint with only standard axioms",eq(Object.keys(r.endpoint_axioms),[endpoint])&&r.endpoint_axioms[endpoint].every(a=>allowed.includes(a))&&new Set(r.endpoint_axioms[endpoint]).size===r.endpoint_axioms[endpoint].length);
const stageNames=["strict-build","official-same-object-replay","imported-endpoint-audit"];
const limits={as_bytes:8589934592,cpu_seconds:1200,cpus:1,wall_seconds:1260};
const expectedArgv=[
[runtime.lean,"-j1","-s131072","-Dprofiler=true","-Dprofiler.threshold=100","-o",r.object.path,target.relative],
[runtime.checker,"-v",target.module],
[runtime.lean,"-j1","-s131072","/tmp/p196-root190-d5tail34prefix5/evidence/"+target.short+"/hosted01/ImportedAudit.lean"]
];
const stages=[];
for(let i=0;i<3;i++){
 const name=stageNames[i],f=get("hosted01/"+name+".json"),st=JSON.parse(f.text),log=get("hosted01/"+name+".log"),h=hashes[log.pin.git_blob];
 ok(name+": separate original receipt matches RESULT",eq(st,r.stages[i])&&st.stage===name);
 ok(name+": PASS within unchanged limits",st.status==="PASS"&&st.exit_code===0&&st.wall_timeout===false&&eq(st.limits,limits)&&st.seconds>=0&&st.seconds<=1260&&st.cpu_user_seconds+st.cpu_system_seconds<=1200);
 ok(name+": exact executable/arguments and source cwd",eq(st.argv,expectedArgv[i])&&st.cwd==="/tmp/p196-root190-d5tail34prefix5/sources");
 ok(name+": original log identity and process receipt",h?.sha256===st.log_sha256&&h?.bytes===st.log_bytes&&st.pid>0&&st.proc_start_ticks>0);
 stages.push({stage:name,seconds:st.seconds,cpu_user_seconds:st.cpu_user_seconds,cpu_system_seconds:st.cpu_system_seconds,maxrss_kib:st.maxrss_kib,receipt:f.pin,log:log.pin});
}
const auditSource=get("hosted01/ImportedAudit.lean");
ok("Audit is exact independent import plus check and axiom print",auditSource.text==="import "+target.module+"\n#check "+endpoint+"\n#print axioms "+endpoint+"\n");
const log=get("hosted01/imported-endpoint-audit.log").text;
const actualType=log.split("\n'")[0].replace(/\s+/g," ").trim();
const expectedType=endpoint+" (hI : NeutralNineCap.EightBulkDepthChainProduction.D2Inverse) : P196.PackedRankData.ValidRange (NeutralNineCap.EightBulkDepthChainProduction.sourceCheck5 hI) "+range.start+" "+range.count;
ok("Complete imported type preserves universal inverse, exact predicate and interval",actualType===expectedType);
const prints=[...log.matchAll(/'([^']+)' depends on axioms:\s*\[([^\]]*)\]/g)];
ok("Printed imported axioms agree with standard-only endpoint record",prints.length===1&&prints[0][1]===endpoint&&eq(prints[0][2].split(",").map(x=>x.trim()).filter(Boolean).sort(),[...r.endpoint_axioms[endpoint]].sort()));
const replay=get("hosted01/official-same-object-replay.log").text;
ok("Official replay log identifies this exact module",replay==="replaying "+target.module+"\n");
ok("No hidden sorry or failed audit in published logs",manifest.files.filter(f=>f.relative.startsWith("evidence/"+target.short+"/")&&f.relative.endsWith(".log")).every(f=>!/\bsorryAx\b|declaration uses 'sorry'|\berror:/.test(bodies[f.git_blob])));
ok("Publication preserves zero old proof/original-artifact operations",manifest.old_compile===0&&manifest.old_replay===0&&manifest.original_artifact_requests===0);
return {module:target.module,short:target.short,endpoint,source:target.source_pin,object,range,finite_leaf:target.original_source_record.private_decisions===1,typed_joins:target.original_source_record.typed_joins,publication:{commit:publication.commit,prefix:publication.prefix,manifest:publication.manifest},result:r,result_pin:resultFile.pin,full_imported_type:actualType,axioms:[...r.endpoint_axioms[endpoint]].sort(),stages,checks,status:checks.every(c=>c.pass)?"CLOSED_ORIGINAL_STRICT_REPLAY_IMPORTED_FULL_TYPE":"REVIEW_FAILURE"};
