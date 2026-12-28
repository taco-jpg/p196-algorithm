function repairDraftConcurrency(s,initial,H){
 const F=s.files,clone=x=>JSON.parse(JSON.stringify(x)),checks=[],eq=(name,a,b)=>checks.push({name,pass:JSON.stringify(a)===JSON.stringify(b),actual:a,expected:b});
 const put=(p,x)=>{const raw=typeof x==="string"?x:JSON.stringify(x,null,2)+"\n";F[p]={raw,pin:H.describe(raw),existing:false};};
 const before={};for(const p of ["workflow.yml.draft","plan.json","run_first_compile.py","metadata/program_source_derivations.json","metadata/named_dispatch_fields.json","activation_dispatch_contract.json"])before[p]=clone(F[p]);
 function editProgram(path,a,b,label){
   const r=F[path].raw,count=r.split(a).length-1;if(count!==1)throw Error("Expected one concurrency delta span "+path);
   const at=r.indexOf(a),next=r.slice(0,at)+b+r.slice(at+a.length),pin=H.describe(next);
   eq("new exact inverse:"+path,next.slice(0,at)+a+next.slice(at+b.length),r);
   const rec=s.derivations[path],op={kind:"exact_literal_substitution",label,before:a,after:b,count:1,utf16_offsets_before:[at],before_pin:F[path].pin,after_pin:pin};
   rec.operations.push(op);rec.operation_count++;rec.substitutions++;rec.current_pin=pin;rec.inverse_exact_proven_by_retained_prefix_and_new_delta=true;
   F[path]={raw:next,pin,existing:false};put("derivations/"+path.replaceAll("/","__")+".json",rec);
 }
 editProgram("workflow.yml.draft","group: research-41ada-nine-alias-prefix-refinement-0001-first-compile","group: "+s.config.branch,"Resolve draft stale donor concurrency group to this distinct repaired-source branch");
 s.plan.workflow_sha256=F["workflow.yml.draft"].pin.sha256;put("plan.json",s.plan);
 editProgram("run_first_compile.py","PLAN_SHA = '"+before["plan.json"].pin.sha256+"'","PLAN_SHA = '"+F["plan.json"].pin.sha256+"'","Propagate exact corrected workflow plan digest");
 const deriv=JSON.parse(F["metadata/program_source_derivations.json"].raw);deriv.programs=s.derivations;deriv.operations=Object.values(s.derivations).reduce((n,r)=>n+r.operation_count,0);deriv.substitutions=Object.values(s.derivations).reduce((n,r)=>n+r.substitutions,0);put("metadata/program_source_derivations.json",deriv);
 for(const p of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){const v=JSON.parse(F[p].raw);if(v.source)v.source=F["run_first_compile.py"].pin;for(const b of v.bindings)if(b.path!=="source_manifest.json")b.identity=F[b.path].pin;put(p,v);}
 for(const[p,row]of Object.entries(before))F["history/concurrency_correction_0001/before/"+p]={...row,existing:false};
 put("history/concurrency_correction_0001/initial_checks.json",initial);
 eq("current concurrency isolation",F["workflow.yml.draft"].raw.includes("group: "+s.config.branch),true);
 eq("current plan workflow pin",s.plan.workflow_sha256,F["workflow.yml.draft"].pin.sha256);
 eq("current coordinator plan pin",F["run_first_compile.py"].raw.includes("PLAN_SHA = '"+F["plan.json"].pin.sha256+"'"),true);
 for(const p of ["metadata/named_dispatch_fields.json","activation_dispatch_contract.json"]){const j=JSON.parse(F[p].raw);for(const b of j.bindings.filter(x=>["plan.json","run_first_compile.py","workflow.yml.draft"].includes(x.path)))eq("current dependent dispatch:"+p+":"+b.field,b.identity,F[b.path].pin);}
 for(const p of ["workflow.yml.draft","run_first_compile.py"])eq("new derivative current pin:"+p,s.derivations[p].current_pin,F[p].pin);
 const oldHashes=["workflow.yml.draft","run_first_compile.py","plan.json"].map(p=>before[p].pin.sha256);
 const affected=initial.checks.filter(c=>!c.pass||oldHashes.some(h=>JSON.stringify(c).includes(h))).map(c=>c.name);
 const incident={schema:"p196.nine_alias.repair1.author_concurrency_correction.v1",id:"NINE16919-AUTHOR-C01",status:"RESOLVED_BEFORE_OPERATIONS_PUBLICATION",finding:"Current draft workflow retained the closed donor branch concurrency group. No workflow activation occurred.",repair:"One concurrency group replacement plus the dependent plan workflow hash and coordinator PLAN_SHA; all other executable spans retained.",initial_checks:{passed:initial.passed,failed:initial.failed,affected_checks:affected,unaffected_passes:initial.checks.filter(c=>c.pass&&!affected.includes(c.name)).length},new_delta_checks:{total:checks.length,passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks},scope:{source_unchanged:true,subject_calls:0,ref_calls:0,old_validator_replays:0}};
 put("history/concurrency_correction_0001/resolution.json",incident);
 if(checks.some(c=>!c.pass))throw Error("Unresolved concurrency delta");
 const retained=initial.checks.filter(c=>c.pass&&!affected.includes(c.name));
 const final={schema:"p196.nine_alias.repair1.current_metadata_checks.v2",status:"PASS",total:retained.length+checks.length,passed:retained.length+checks.length,failed:0,checks:retained.concat(checks),historical_initial_passes:initial.passed,historical_initial_failure:1,initial_checks_replayed:0,retained_unaffected_passes:retained.length,superseded_checks:affected,resolution_record:"history/concurrency_correction_0001/resolution.json",subject_calls:0,old_checks_replayed:0};
 put("validation/current_static_checks.json",final);s.validation_check_count=final.passed;s.author_concurrency_correction=incident;return s;
}
