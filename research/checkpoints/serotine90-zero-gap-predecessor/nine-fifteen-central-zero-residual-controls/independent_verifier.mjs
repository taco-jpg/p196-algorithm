function verifyFrozenSeven(input){
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);

 const assert=(ok,msg)=>{if(!ok)throw Error(msg)},out={schema:"p196-frozen-seven-companion-mechanical-v1",status:"STATIC_SOURCE_REVIEW_MERGED_CORE_PENDING",inverse_pairs:[],targets:[],static_checks:[]};
 const add=(name,ok,details)=>{assert(ok,name);out.static_checks.push({name,pass:true,details})};
 for(const row of input.companions){
   let s=row.before;const stageRows=[];
   assert(git(s)===row.baselinePin&&git(row.after)===row.targetPin,"companion pin "+row.key);
   for(const [i,h] of row.inverse.stages.entries()){
     const count=s.split(h.old).length-1;assert(h.old.length>0&&count===h.count,"old count "+row.key+"/"+i);
     const before=git(s);s=s.split(h.old).join(h.new);
     stageRows.push({index:i,label:h.label,occurrences:h.count,before,after:git(s)});
   }
   assert(s===row.after,"full forward "+row.key);
   for(const h of [...row.inverse.stages].reverse()){assert(s.split(h.new).length-1===h.count,"new count "+row.key+"/"+h.label);s=s.split(h.new).join(h.old);}
   assert(s===row.before,"full inverse "+row.key);
   out.inverse_pairs.push({key:row.key,baseline:row.baselinePin,target:row.targetPin,stages:stageRows,forward:true,inverse:true});
 }
 const keys=input.inventory.modules.map(x=>x.module),c=input.constants;
 add("Seven source maps",keys.length===7&&JSON.stringify(keys)===JSON.stringify(Object.keys(c.module_sources)),keys);
 function analyze(header){
   let p=header.match(/^theorem\s+\w+/)[0].length,args=[];
   while(p<header.length){while(/\s/.test(header[p]))p++;if(header[p]===":")return{args,result:header.slice(p+1).trim()};
     assert(header[p]==="(","typed binder");const a=++p;let d=1;
     while(d){if(header[p]==="(")d++;if(header[p]===")")d--;p++;}
     const body=header.slice(a,p-1),colon=body.indexOf(":");assert(colon>=0,"binder colon");args.push(...body.slice(0,colon).trim().split(/\s+/));
   }throw Error("Missing theorem result");
 }
 const endpoints=[];
 for(let i=0;i<keys.length;i++){
   const m=input.inventory.modules[i],src=input.targets[i].source,audit=input.targets[i].audit;
   assert(git(src)===m.source_git_blob&&git(audit)===m.full_audit_git_blob,"target/audit identity "+m.module);
   assert(c.module_sources[m.module]===m.source_git_blob,"target map "+m.module);
   assert(JSON.stringify(Array.from(src.matchAll(/^import (\S+)$/gm),x=>x[1]))===JSON.stringify(m.direct_imports),"source imports "+m.module);
   assert(JSON.stringify(c.module_imports[m.module])===JSON.stringify(m.direct_imports),"constants imports");
   assert(JSON.stringify(Array.from(audit.matchAll(/^import (\S+)$/gm),x=>x[1]))===JSON.stringify([m.module]),"audit only imports selected target");
   const expectedSourcePrints=m.source_audits.map(x=>x.startsWith(m.module+".")?x:m.module+"."+x);
   const actualSourcePrints=Array.from(src.matchAll(/^#print axioms (\S+)$/gm),x=>x[1].startsWith(m.module+".")?x[1]:m.module+"."+x[1]);
   assert(JSON.stringify(expectedSourcePrints)===JSON.stringify(actualSourcePrints)&&JSON.stringify(c.source_audit_declarations[m.module].map(x=>x.startsWith(m.module+".")?x:m.module+"."+x))===JSON.stringify(actualSourcePrints),"source prints "+m.module);
   const examples=Array.from(audit.matchAll(/^example\b([\s\S]*?) := by\n\s+exact ([\s\S]*?)(?=\n\n|\nend |\n#print |(?![\s\S]))/gm));
   assert(examples.length===m.endpoints.length,"example count "+m.module);
   for(let j=0;j<m.endpoints.length;j++){
     const e=m.endpoints[j],p=src.indexOf("theorem "+e.name),end=src.indexOf(" := by",p),h=src.slice(p,end),a=analyze(h),ex=examples[j];
     assert(p>=0&&h===e.full_type&&h===c.public_types[e.qualified_name],"full theorem type "+e.name);
     assert(a.args.length===e.explicit_arguments&&c.explicit_argument_counts[e.qualified_name]===a.args.length,"argument count "+e.name);
     assert(a.result===c.result_types[e.qualified_name],"full result type "+e.name);
     assert(h.replace(/^theorem\s+\w+/,"example")==="example"+ex[1],"full imported example "+e.name);
     const applied=ex[2].trim().split(/\s+/);assert([e.name,e.qualified_name].includes(applied[0]),"example endpoint "+e.name);
     assert(JSON.stringify(applied.slice(1))===JSON.stringify(a.args),"example full application "+e.name);
     endpoints.push({module:m.module,endpoint:e.qualified_name,arguments:a.args.length,full_header_exact:true,full_result_exact:true,full_example_exact:true});
   }
   const contract=input.auditContract.inputs[i];
   assert(contract.module===m.module&&contract.git_blob===m.full_audit_git_blob,"audit contract binding");
   assert(contract.path===c.packet+"/imported_audits/"+m.module.split(".").at(-1)+".lean.txt","audit fixed path");
   assert(JSON.stringify(contract.endpoints)===JSON.stringify(m.endpoints.map(x=>x.qualified_name))&&JSON.stringify(contract.explicit_arguments)===JSON.stringify(m.endpoints.map(x=>x.explicit_arguments)),"audit contract endpoint list");
   out.targets.push({module:m.module,source:m.source_git_blob,audit:m.full_audit_git_blob,source_bytes:bytes(src).length,audit_bytes:bytes(audit).length});
 }
 add("Nine exact full endpoints",JSON.stringify(endpoints.map(x=>x.arguments))==="[23,17,26,13,13,0,27,5,11]",endpoints);
 add("Registered endpoint order",JSON.stringify(endpoints.map(x=>x.endpoint))===JSON.stringify(c.ordered_endpoints),c.ordered_endpoints);
 add("Fresh ordered DAG",keys.every((m,i)=>JSON.stringify(c.module_imports[m].filter(x=>keys.includes(x)))===JSON.stringify(c.fresh_module_dependencies[m])&&c.fresh_module_dependencies[m].every(x=>keys.indexOf(x)<i)),c.fresh_module_dependencies);
 const v=input.coreValues,map={...v.APPLICATION_ACCEPTED_IMPORTS,...v.APPLICATION_IMPORTS},restored=new Set(v.APPLICATION_ACCEPTED_MODULES),seen=new Set(),closure=new Set(),todo=[...keys];
 while(todo.length){const m=todo.pop();if(seen.has(m))continue;seen.add(m);assert(map[m],"import resolves "+m);for(const d of map[m]){if(["Std","Lean"].includes(d))continue;if(restored.has(d))closure.add(d);todo.push(d)}}
 add("Exact old recursive closure",closure.size===26&&JSON.stringify([...closure].sort())===JSON.stringify([...v.APPLICATION_IMPORTED_MODULES].sort()),[...closure].sort());
 add("Custody and product arithmetic",restored.size===34&&restored.size*7===238&&keys.length*7===49&&(restored.size+keys.length)*7===287&&Object.keys(v.APPLICATION_OWNER_PINS).length===21,{imported:26,restored:34,old_products:238,installed_with_ledger:239,owners:21,fresh_products:49,all_products:287});
 const mapping={APPLICATION_MODULES:keys,APPLICATION_BLOBS:c.module_sources,APPLICATION_IMPORTS:c.module_imports,APPLICATION_ENDPOINTS:c.module_endpoints,APPLICATION_SOURCE_AUDITS:Object.fromEntries(Object.entries(c.source_audit_declarations).map(([m,a])=>[m,a.map(x=>x.startsWith(m+".")?x:m+"."+x)])),APPLICATION_PUBLIC_TYPES:c.public_types,APPLICATION_RESULT_TYPES:c.result_types,APPLICATION_EXPLICIT_ARGUMENT_COUNTS:c.explicit_argument_counts,APPLICATION_FRESH_DEPENDENCIES:c.fresh_module_dependencies,APPLICATION_STANDARD_IMPORTS:c.allowed_standard_imports,APPLICATION_IMPORTED_AUDIT_INPUTS:input.auditContract.inputs};
 add("Fresh constants match the supplied core layer",Object.entries(mapping).every(([k,x])=>JSON.stringify(v[k])===JSON.stringify(x)),Object.keys(mapping));
 const runner=input.auditRunner,workflow=input.workflow,checker=input.checker,collector=input.collector;
 add("In-memory imported-example Lean invocation",runner.includes('command = ["lake", "env", "lean", str(local)]')&&runner.includes("timeout=60")&&!/\[\s*["']lake["'],\s*["']build["']/.test(runner),{output_arguments:[],compile_timeout_seconds:60,example_files:7});
 add("All287 stat and byte identities protected",runner.includes("assert after == before")&&runner.includes('assert len(before) == 287')&&checker.includes('fingerprints == full_audits["all287_product_fingerprints_before"] == full_audits["all287_product_fingerprints_after"]'),{products:287});
 add("Audit ledger unchanged",runner.includes('assert t.regular_bytes(root,t.LEDGER) == ledger_before')&&checker.includes('full_audits["ledger_before"] == full_audits["ledger_after"] == t.record(t.regular_bytes(root,t.LEDGER))'),{unchanged:true});
 add("One artifact download",Array.from(workflow.matchAll(/uses: actions\/download-artifact@v4/g)).length===1&&workflow.includes("steps.input_pins.outputs.centralone_id")&&workflow.includes("merge-multiple: true"),{one_current_original:true});
 add("Storage guard precedes download",workflow.indexOf("Require isolated GitHub-hosted storage")<workflow.indexOf("uses: actions/download-artifact")&&workflow.includes("os.environ.get('RUNNER_ENVIRONMENT')=='github-hosted'")&&workflow.includes("usage.free>=8*1024**3")&&workflow.includes("startswith('/home/runner/work/')"),{free_bytes:8589934592});
 add("Separate live copies and original hardlinks",collector.includes("if link_original:")&&collector.includes("os.link(source, destination)")&&collector.includes("shutil.copyfile(source, destination)")&&collector.includes('"original/centralone/" + name, link_original=True'),{original_root:"original/centralone/"});
 add("Old producer views are nested once",collector.includes('"uniform":"original/centralone/original/uniform/"')&&collector.includes('"history":"original/centralone/original/history/"')&&!collector.includes('"original/" + tag + "/" + name, link_original=True'),{duplicates:false});
 add("Native and audit budget split",workflow.includes("timeout-minutes: 45")&&workflow.includes("timeout 1800 python3 -B tools/verify.py")&&workflow.includes("timeout 300 python3 -B")&&workflow.includes("timeout 480 python3 -B")&&workflow.includes("ulimit -v 8388608"),{restore:300,native:1800,imported_audits:480,memory_kib:8388608});
 add("Final ledger adds exactly seven new keys",checker.includes("assert ledger == {**original_ledger, **new_keys}")&&checker.includes("len(new_keys) == 7")&&checker.includes("assert t.FOUNDATION not in original_ledger"),{single_live_ledger:true,foundation_absent:true});
 out.endpoint_contracts=endpoints;out.stage_count=out.inverse_pairs.reduce((a,x)=>a+x.stages.length,0);out.occurrence_count=out.inverse_pairs.reduce((a,x)=>a+x.stages.reduce((b,y)=>b+y.occurrences,0),0);out.executed={controller:false,python:false,lean:false,native:false,provider:false,payload:false,ref:false};return out;
}

function verifyFrozenSevenMerged(input){
 function sourceGit(s){ const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);

return git(s);}
 function assignment(source,name){const at=source.indexOf(name+" =");if(at<0)throw Error("Missing "+name);let p=at+name.length+2;while(/\s/.test(source[p]))p++;const start=p;if(!"{[".includes(source[p]))throw Error("Not container "+name);let depth=0,str=false,esc=false;for(;p<source.length;p++){const c=source[p];if(str){if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}if(c==='"'){str=true;continue;}if(c==="{"||c==="[")depth++;if(c==="}"||c==="]"){depth--;if(depth===0)return JSON.parse(trimTrailingCommas(source.slice(start,p+1)));}}throw Error("Unclosed "+name);}
function trimTrailingCommas(raw){let out="",str=false,esc=false;for(let p=0;p<raw.length;p++){const c=raw[p];if(str){out+=c;if(esc)esc=false;else if(c==="\\")esc=true;else if(c==='"')str=false;continue;}if(c==='"'){str=true;out+=c;continue;}if(c===","){let q=p+1;while(/\s/.test(raw[q]||"")&&q<raw.length)q++;if(raw[q]==="}"||raw[q]==="]")continue;}out+=c;}return out;}
 const out=verifyFrozenSeven(input);
 const checks=out.static_checks;
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const assert=(x,m)=>{if(!x)throw Error(m)};
 const add=(name,pass,details)=>{assert(pass,name);checks.push({name,pass:true,details})};
 const objects=input.originalObjects;
 for(const [name,row] of Object.entries(objects))assert(sourceGit(row.text)===row.pin,"input identity "+name);
 function replay(before,after,stages,fields,label){
   let s=before;const result=[];
   for(const [i,h] of stages.entries()){
     const a=h[fields[0]],b=h[fields[1]],count=s.split(a).length-1;
     assert(a.length>0&&count===(h.count??h.occurrences??1),label+" old count "+i);
     const pre=sourceGit(s);s=s.split(a).join(b);
     result.push({index:i,label:h.label??h.name,occurrences:count,before:pre,after:sourceGit(s)});
   }
   assert(s===after,label+" forward");
   for(const h of [...stages].reverse()){
     const a=h[fields[0]],b=h[fields[1]],count=s.split(b).length-1;
     assert(b.length>0&&count===(h.count??h.occurrences??1),label+" inverse count");
     s=s.split(b).join(a);
   }
   assert(s===before,label+" inverse");
   return {baseline:sourceGit(before),target:sourceGit(after),forward:true,inverse:true,stages:result};
 }
 out.core_derivation=replay(input.coreBaseline,input.partialCore,input.partialInverse.stages,["old","new"],"partial CORE");
 out.core_merge=replay(input.partialCore,input.mergedCore,input.mergeInverse.stages,["before","after"],"merged CORE");
 add("Complete two-layer CORE inverse",out.core_derivation.stages.length===38&&out.core_merge.stages.length===7,{partial_stages:38,adapter_stages:7,combined_baseline:sourceGit(input.coreBaseline),final:sourceGit(input.mergedCore)});
 add("CG adapter seven exact snippets",input.mergeInverse.stages.every((h,i)=>{const k=input.adapterInverse.stages[i];return h.kind===k.kind&&h.name===k.name&&h.before===k.before&&h.after===k.after}),{adapter_journal:input.adapterJournalPin,note:"Borrowed preview-carrier intermediate hashes are retained as provenance; actual merged intermediate hashes are independently recomputed above."});
 const functions=s=>Object.fromEntries([...s.matchAll(/^def (\w+)\([^\n]*\n(?:[ \t].*(?:\n|$)|\n|#.*\n)*/gm)].map(m=>[m[1],m[0].trimEnd()]));
 const bf=functions(input.coreBaseline),pf=functions(input.partialCore),mf=functions(input.mergedCore);
 const changed=Object.keys(bf).filter(n=>bf[n]!==mf[n]),added=Object.keys(mf).filter(n=>!(n in bf));
 add("Precise CORE function boundary",Object.keys(bf).length===39&&Object.keys(mf).length===47&&eq(changed,["require_producer_pins","require_application_target_pins","require_application_audit_contract","load_authorities","read_original_producer","validate_original_producer","validate_selected_inputs","expected_manifest","main","producer_history"]),{old_functions:39,new_functions:47,unchanged:29,changed,added});
 const oldValidators=["original_nested_bundle","validate_original_common","validate_uniform_original","validate_history_original"];
 add("Complete inherited original validators unchanged",oldValidators.every(n=>bf[n]===mf[n]),oldValidators);
 const rootFunctions=["require_application_target_pins","require_application_audit_contract","validate_selected_inputs","expected_manifest","main"];
 add("Root consumer functions survive adapter merge",rootFunctions.every(n=>pf[n]===mf[n]),rootFunctions);
 const v={...input.coreValues};
 for(const n of ["APPLICATION_AUDITS","APPLICATION_SUPPORT_FILES","APPLICATION_PROVENANCE_ONLY_MODULES","APPLICATION_RETAINED_NOT_IMPORTED_MODULES","PRODUCER_TAGS","PRODUCERS","CENTRALONE_PRODUCER","CENTRALONE_FAILED"])v[n]=assignment(input.mergedCore,n);
 for(const n of ["APPLICATION_PACKET","APPLICATION_PROJECT","APPLICATION_WORKFLOW","APPLICATION_RUNTIME"]){const m=input.mergedCore.match(new RegExp("^"+n+" = (.+)$","m"));assert(m,n);v[n]=JSON.parse(m[1]);}
 v.PRODUCERS.centralone=v.CENTRALONE_PRODUCER;
 for(const [n,x] of Object.entries(input.coreValues))add("Merged literal preserved: "+n,eq(assignment(input.mergedCore,n),x),{literal:n});
 const APIs=new Set(input.companionTexts.flatMap(s=>[...s.matchAll(/\bt\.([A-Za-z_][A-Za-z_0-9]*)/g)].map(m=>m[1])));
 const defined=new Set([...input.mergedCore.matchAll(/^(?:def )?([A-Za-z_][A-Za-z_0-9]*)(?:\(|\s*=)/gm)].map(m=>m[1]));
 add("All companion CORE attributes resolve",APIs.size===65&&[...APIs].every(n=>defined.has(n)),[...APIs].sort());
 const main=mf.main,checker=input.checker;
 const stateFields=new Set([...main.matchAll(/state\["([^"]+)"\]\s*=/g)].map(m=>m[1]));
 for(const name of ["schema","status","carrier_commit","source_overwrites","ledger_entries_synthesized","compiler_invocations","lake_build_invocations","kernel_replay_invocations","new_mathematical_results","used_original_files"])stateFields.add(name);
 const referenced=[...new Set([...checker.matchAll(/\bintake\["([^"]+)"\]/g)].map(m=>m[1]))].sort();
 add("All current intake literal fields resolve",referenced.every(n=>stateFields.has(n)),{literal_fields:referenced.length,fields:referenced});
 const expected={
 base_commit:null,
 targets:v.APPLICATION_MODULES.map(m=>({module:m,source_path:"lean/"+m.replaceAll(".","/")+".lean",source_git_blob:v.APPLICATION_BLOBS[m],source_checkpoint_path:v.APPLICATION_PACKET+"/"+m.split(".").at(-1)+".lean.txt",imports:v.APPLICATION_IMPORTS[m],endpoints:v.APPLICATION_ENDPOINTS[m]})),
 registry_path:"lean/registry.d/"+v.APPLICATION_PROJECT+".json",registry_key:v.APPLICATION_PROJECT,workflow_path:v.APPLICATION_WORKFLOW,
 endpoints:v.APPLICATION_AUDITS,imported_audit_inputs:v.APPLICATION_IMPORTED_AUDIT_INPUTS,
 audit_explicit_argument_counts:v.APPLICATION_EXPLICIT_ARGUMENT_COUNTS,audit_public_types:v.APPLICATION_PUBLIC_TYPES,audit_result_types:v.APPLICATION_RESULT_TYPES,
 source_audit_declarations:v.APPLICATION_SOURCE_AUDITS,allowed_standard_imports:v.APPLICATION_STANDARD_IMPORTS,fresh_module_dependencies:v.APPLICATION_FRESH_DEPENDENCIES,
 expected_fresh_modules:7,expected_fresh_replays:7,expected_audited_endpoints:9,expected_imported_project_modules:26,expected_restored_project_modules:34,
 expected_original_product_count:238,expected_installed_file_count:239,
 accepted_dependencies:v.APPLICATION_ACCEPTED_KEYS,imported_dependencies:v.APPLICATION_IMPORTED_KEYS,dependency_donors:v.APPLICATION_MODULE_DONORS,
 retained_not_imported_modules:v.APPLICATION_RETAINED_NOT_IMPORTED_MODULES,acceptance_authorities:v.APPLICATION_ACCEPTANCE_AUTHORITIES,
 ownership_files:Object.keys(v.APPLICATION_OWNER_PINS),ownership_file_blobs:v.APPLICATION_OWNER_PINS,ownership_file_donors:v.APPLICATION_OWNER_DONORS,
 support_file_blobs:v.APPLICATION_SUPPORT_FILES,authority_helper_blobs:Object.fromEntries(Object.values(v.APPLICATION_AUTHORITY_HELPERS).map(r=>[r.path,r.git_blob])),
 donors:v.PRODUCER_TAGS.map(tag=>v.PRODUCERS[tag].metadata),live_ledger_donor:"centralone",
 known_absent_accepted_ledger_keys:v.APPLICATION_KNOWN_ABSENT_KEYS,additional_ledger_membership:"OBSERVE_AUTHENTICATED_ORIGINAL_LEDGER_NO_INSERTION",
 provenance_only_modules:v.APPLICATION_PROVENANCE_ONLY_MODULES,
 resource_limits:{restore_wall_seconds:300,native_wall_seconds:1800,native_cpu_seconds:1800,virtual_memory_kib:8388608,imported_audit_wall_seconds:480,audit_file_wall_seconds:60,lean_num_threads:1},
 restorer_source_git_blob:sourceGit(input.mergedCore)};
 add("Entire 37-field NULL manifest",eq(input.manifest,expected)&&Object.keys(input.manifest).length===37,{manifest:sourceGit(input.manifestText),fields:37,base:null,self_pin:expected.restorer_source_git_blob});
 const spec=v.CENTRALONE_PRODUCER,m=spec.metadata,original=input.originalMetadata,artifact=original.artifacts[0],raw=input.originalRawpins;
 add("Exact saved original central-one metadata",m.source_commit===original.source_commit&&m.source_tree===original.source_tree&&m.base_commit===original.base_commit&&m.run_id===original.run_id&&m.job_id===original.job_id&&m.run_attempt===original.attempt&&m.id===artifact.id&&m.name===artifact.name&&m.zip_bytes===artifact.size_in_bytes&&"sha256:"+m.sha256===artifact.digest,{candidate:m.source_commit,run:m.run_id,job:m.job_id,artifact:m.id,bytes:m.zip_bytes,sha256:m.sha256,saved_metadata_only:true});
 add("All seven original raw pins",Object.keys(spec.raw_receipt_pins).length===7&&Object.entries(spec.raw_receipt_pins).every(([n,p])=>raw.pins[n]&&p.bytes===raw.pins[n].bytes&&p.sha256===raw.pins[n].sha256&&spec.raw_receipt_git_blobs[n]===raw.pins[n].computed_git_blob),Object.keys(spec.raw_receipt_pins));
 const allKeys={...spec.prior_keys,...spec.new_keys};
 add("Exact genuine prior2/new2 key partition",Object.keys(spec.prior_keys).length===2&&Object.keys(spec.new_keys).length===2&&Object.keys(spec.prior_keys).every(n=>!(n in spec.new_keys))&&Object.keys(allKeys).length===4&&Object.entries(allKeys).every(([n,k])=>spec.keys[n]===k),{prior:spec.prior_keys,new_first:spec.new_keys});
 add("Historical parent4/4/4 plan remains separate",mf.validate_centralone_manifest.includes('"expected_fresh_modules": 4, "expected_fresh_replays": 4')&&mf.validate_centralone_original.includes('replay["requested_replay_count"] == 2')&&mf.validate_centralone_original.includes('replay["accepted_unchanged_count"] == 2')&&mf.validate_centralone_original.includes('replay["accepted_module_keys"] == spec["keys"]'),{parent_plan:[4,4,4],original_current_report:[4,2,2,4],consumer:[7,7,9]});
 add("Nested original cache has correct sequence",mf.read_original_producer.includes('["_validated_original_bundles"]')===false&&mf.read_original_producer.includes('setdefault("_validated_original_bundles", {})[tag] = bundle')&&mf.validate_original_producer.includes('setdefault("_validated_original_results", {})[tag] = result')&&mf.read_centralone_original.includes('set(old_bundles) == set(old_results) == {"uniform", "history"}')&&eq(v.PRODUCER_TAGS,["uniform","history","centralone"]),{sequence:v.PRODUCER_TAGS});
 add("Whole current binding and all nested originals authenticated",mf.read_centralone_original.includes('disk_members == set(payload)')&&mf.read_centralone_original.includes('for name, pin in sorted(binding["files"].items())')&&mf.read_centralone_original.includes('prefix = "original/resume/"')&&mf.read_centralone_original.includes('old_bundles[tag]["payload"]'),{whole_archive:true,nested:["original/uniform/","original/history/","original/resume/"]});
 add("Immutable original controls and exact sources required",mf.read_centralone_original.includes('payload[name] == regular_bytes(root, name)')&&mf.validate_centralone_compilation.includes('source == payload[name] == failed[spec["source_checkpoints"][module]]')&&mf.validate_centralone_compilation.includes('original_keys == spec["keys"]'),{toolchain:"leanprover/lean4:v4.19.0",source_object_trace_bindings:4});
 add("Genuine ledger bytes and two-step history",m.ledger_pin.bytes===6535&&eq(m.ledger_pin,{bytes:raw.pins["lean/.lake/kernel-replay-ok.json"].bytes,sha256:raw.pins["lean/.lake/kernel-replay-ok.json"].sha256})&&mf.validate_centralone_original.includes('ledger == {**baseline, **spec["keys"]}')&&mf.validate_centralone_original.includes('ledger == {**partial, **spec["new_keys"]}')&&main.includes('original_ledger_raw = bundles["centralone"]["payload"][LEDGER]')&&main.includes('install[LEDGER] = original_ledger_raw'),{original_baseline:5937,original_partial:6231,current_completed:6535,synthetic_entries:0});
 add("Current no-old-build guard uses exact module tokens",checker.includes('re.escape(module)')&&checker.includes('r"(?![A-Za-z0-9_.])"')&&checker.includes('("Built ", "Rebuilt ", "Building ", "Compiling ")'),{restored_modules:34});
 add("Preflight exact additions and untouched verifier controls",input.preflight.includes('active == expected')&&input.preflight.includes('git("diff", "--name-status"')&&input.preflight.includes('ast.parse(path.read_text()')&&input.preflight.includes('"tools/verify.py", "tools/lean_source.py"'),{fresh_sources:7,new_registry:1});
 add("Failure evidence is always collected",input.workflow.includes('if: always()')&&input.collector.includes('"custody_errors": custody_errors')&&input.collector.includes('if custody_errors:')&&input.collector.includes('"ORIGINAL_BUILD_DIAGNOSTIC_TAIL"'),{current_raw_pins:["binding","verification","ledger","acceptance","intake","full-imported-audits"]});
 add("Official Lean CLI supports no-output temporary audits",input.cliEvidence.git_blob==="ba106b5349e17f088c70394170a03d230685b459"&&input.officialShell.includes('/* optional */ !olean_fn && !c_output')&&input.officialShell.includes('if (io_result_is_error(o) && optional)')&&input.officialShell.includes('if (olean_fn && ok)'),input.cliEvidence);
 out.status="COMPLETE_SOURCE_ONLY_PEER_PASS";
 out.input_identities=Object.fromEntries(Object.entries(objects).map(([n,r])=>[n,{git_blob:r.pin,bytes:unescape(encodeURIComponent(r.text)).length}]));
 out.scope={fresh_modules:7,first_replays:7,full_audits:9,arguments:[23,17,26,13,13,0,27,5,11],imported:26,restored:34,old_products:238,installed:239,owners:21,fresh_products:49,all_products:287,base:null};
 out.total_inverse_stages=out.stage_count+out.core_derivation.stages.length+out.core_merge.stages.length;
 out.total_inverse_occurrences=out.occurrence_count+out.core_derivation.stages.reduce((a,h)=>a+h.occurrences,0)+out.core_merge.stages.reduce((a,h)=>a+h.occurrences,0);
 out.native_pending=true;return out;
}
