return function review245SingleRemoval(H,oldSource,newSource,audit,failed244,priorPeerRaw,deltaRaw,evidenceRaw,source244PeerRaw){
const rows=[],ck=(name,pass)=>rows.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),D=JSON.parse(deltaRaw),E=JSON.parse(evidenceRaw),P=JSON.parse(priorPeerRaw),P244=JSON.parse(source244PeerRaw),pin=x=>H.fingerprint(x);
ck("old exact245 source",pin(oldSource).git_blob_sha1==="86a56ba917550fa41d017038c32c443f09fbe6bd"&&eq(D.original,pin(oldSource)));
ck("current exact245 source",pin(newSource).git_blob_sha1==="e592ff8e8c1bb77b556475259fd916a3a1a8105d"&&eq(D.current,pin(newSource)));
ck("full audit exact unchanged",pin(audit).git_blob_sha1==="ccd5fc02686c89c3fb932f26fc770223aec13439"&&eq(D.full_unchanged_audit,pin(audit)));
ck("one exact group",D.group_count===1&&D.groups.length===1);
const g=D.groups[0];ck("only final redundant tactic selected",g.declaration==="low100_high000_forces_one"&&g.before==="  rw [uOne]\n  decide\n\n"&&g.after==="  rw [uOne]\n\n"&&g.occurrences===1);
ck("unique original span",oldSource.split(g.before).length-1===1);ck("unique successor span",newSource.split(g.after).length-1===1);
ck("exact whole forward",oldSource.replace(g.before,g.after)===newSource);ck("exact whole inverse",newSource.replace(g.after,g.before)===oldSource);
ck("exact nine byte removal",pin(oldSource).bytes-pin(newSource).bytes===9);
function declarations(s){const a=[...s.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:theorem|def|abbrev)\s+([A-Za-z0-9_']+)/gm)];return a.map((m,i)=>({name:m[1],kind:m[0].startsWith("private")?"private":m[0].startsWith("theorem")?"public_theorem":"definition",raw:s.slice(m.index,i+1<a.length?a[i+1].index:s.length)}));}
const before=declarations(oldSource),after=declarations(newSource),old244=declarations(failed244);
ck("same twenty-four declarations",before.length===24&&after.length===24&&eq(before.map(x=>x.name),after.map(x=>x.name)));
for(let i=0;i<before.length;i++){const a=before[i],b=after[i],header=x=>x.slice(0,x.indexOf(":="));ck("unchanged header "+a.name,header(a.raw)===header(b.raw));if(a.name!==g.declaration)ck("unchanged complete declaration "+a.name,a.raw===b.raw);}
const a=before.find(x=>x.name===g.declaration),b=after.find(x=>x.name===g.declaration),f=old244.find(x=>x.name===g.declaration);
ck("complete copied private proof exact",!!f&&f.raw.trimEnd()===a.raw.trimEnd()&&E.complete_declaration.trimEnd()===a.raw.trimEnd());
ck("changed private proof exact one-line removal",a.raw.replace(g.before,g.after)===b.raw);
ck("retained closing rewrite",b.raw.trimEnd().endsWith("rw [uOne]"));
ck("retained named equality and quotient goal",b.raw.includes("have uOne : u=1")&&b.raw.includes("(u+1)/10=0"));
ck("no second failed244 helper in245",!before.some(x=>x.name==="nine_zero_low_future"));
const commands=s=>s.split("\n").filter(x=>/^#(?:check|print axioms) /.test(x));
ck("source four commands unchanged",eq(commands(oldSource),commands(newSource))&&commands(newSource).length===4);
ck("audit four commands unchanged",commands(audit).length===4);
ck("three definitions and two public bodies exact",before.filter(x=>x.kind==="definition").length===3&&before.filter(x=>x.kind==="public_theorem").length===2);
ck("source imports unchanged",eq(oldSource.split("\n").filter(x=>x.startsWith("import ")),newSource.split("\n").filter(x=>x.startsWith("import "))));
ck("prior genuine172 source authority retained",P.current_comparisons.passed===172&&P.independent_mathematical_type_assessments===22&&eq(P.source,pin(oldSource))&&eq(P.full_literal_audit,pin(audit)));
ck("actual copied-failure evidence exact source",eq(E.failed244_source,pin(failed244))&&eq(E.frozen245_source,pin(oldSource))&&E.complete_declaration_byte_exact===true);
ck("actual failure belongs to244 only",E.actual244_observation.run_id===52645162643&&E.actual244_observation.returncode===1&&E.actual245_native_execution===0);
ck("reported no-goals site specific",E.actual244_observation.observed_sites.some(x=>x.lemma===g.declaration&&x.diagnostic==="no goals to be solved"));
ck("full original244 raw-log claim remains qualified",E.actual244_observation.whole_raw_log_held_here===false);
ck("current244 source peer retained without rerun",P244.source.git_blob_sha1==="5d3334f308c7cfe1424e5a88f063597bac574d79"&&P244.independent_comparisons.passed===105&&P244.independent_assessments.total===10);
ck("no new245 native-failure status",D.status==="SOURCE_ONLY_UNCOMPILED_NO245_NATIVE_FAILURE"&&D.native===0&&D.provider===0&&D.ref===0);
return {schema:"p196-source245-prefreeze-repair01-independent-current-comparisons-v1",status:rows.every(x=>x.pass)?"PASS_CURRENT_SOURCE_DELTA_NATIVE_REQUIRED":"CURRENT_FINDING",comparisons:rows.length,passed:rows.filter(x=>x.pass).length,failed:rows.filter(x=>!x.pass),observations:rows,prior172_22_suite_repeated:0,author_suite_repeated:0,native_provider_or_ref_execution:0};
};