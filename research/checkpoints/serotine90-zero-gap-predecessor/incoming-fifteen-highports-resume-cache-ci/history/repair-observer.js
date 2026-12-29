function labelRepair(I,U){
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),out=[],check=(name,pass)=>out.push({name,pass:!!pass}),O=I.original,S=I.selected,oldC=JSON.parse(O.cache.body),C=JSON.parse(S.cache.body),oldM=JSON.parse(O.manifest.body),M=JSON.parse(S.manifest.body);
check("All original and selected bodies exact",Object.values(O).concat(Object.values(S)).every(x=>{const h=U.rawIdentity(U.utf8Encode(x.body));return h.computed_git_blob===x.pin.git_blob&&h.bytes===x.pin.bytes&&h.sha256===x.pin.sha256;}));
check("Runner exactly unchanged",O.runner.body===S.runner.body);
const fixed=JSON.parse(JSON.stringify(oldC));let n=0;for(const x of fixed.entries)x.labels=x.labels.map(s=>{if(s.endsWith("-full-audit")){n++;return s.slice(0,-11)+"-audit";}return s;});
check("Exactly fifteen audit labels changed",n===15&&eq(fixed,C));
const expected=new Map(),add=(p,label)=>{let e=expected.get(p.git_blob);if(!e){e={bytes:p.bytes,git_blob:p.git_blob,sha256:p.sha256,filename:p.git_blob+".utf8",labels:[]};expected.set(p.git_blob,e);}e.labels.push(label);};
add(M.prior_failure.repair_record,"explicit-selected-repair");for(const f of M.setup_failure_403.files)add(f.pin,f.label);for(const t of M.targets){const leaf=t.module.split(".").pop();add(t.source,leaf+"-source");add(t.audit,leaf+"-audit");}
check("Exact unchanged runtime required_inputs constructor",eq(C,{schema:"p196.pinned-utf8-blob-cache.v1",entries:[...expected.values()].sort((a,b)=>a.git_blob.localeCompare(b.git_blob))})&&expected.size===34&&S.runner.body.includes('(target["audit"], leaf + "-audit")')&&S.runner.body.includes('target["module"].split(".")[-1] + "-audit"'));
oldM.input_cache.index={git_blob:S.cache.pin.git_blob,bytes:S.cache.pin.bytes,sha256:S.cache.pin.sha256};
check("Manifest only cache identity updated",eq(oldM,M));
let w=O.workflow.body;for(const k of ["cache","manifest"]){if(w.split(O[k].pin.git_blob).length!==2)throw Error("Workflow pin occurrence");w=w.replace(O[k].pin.git_blob,S[k].pin.git_blob);}
check("Workflow only two dependent pins updated",w===S.workflow.body);
check("All34 cached file identities and all15 source/audit pairs unchanged",eq(oldC.entries.map(({labels,...x})=>x),C.entries.map(({labels,...x})=>x))&&eq(JSON.parse(O.manifest.body).targets,M.targets));
check("Provider59 and complete acceptance/runtime gates unchanged",eq(JSON.parse(O.manifest.body).providers,M.providers)&&M.providers.length===59&&eq(JSON.parse(O.manifest.body).limits,M.limits)&&eq(JSON.parse(O.manifest.body).allowed_axioms,M.allowed_axioms));
return{schema:"p196.ci15.audit-label-repair.first.v1",status:out.every(x=>x.pass)?"PASS_STATIC_ONLY":"STATIC_CHECK_FAILED",passed:out.filter(x=>x.pass).length,total:out.length,checks:out,original_author_first:I.original_author_first,original_independent_first:I.independent_first,actual_candidate_defect_preserved:true,native_invocations:0,python_parser_invocations:0,lean_parser_invocations:0,activation_count:0,branch_or_ref_mutations:0};
}