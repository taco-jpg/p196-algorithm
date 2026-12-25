function auditWrapperJsonInputs(wrapper,raw,strictPlan,normalized,restoration42) {
 const J=Object.fromEntries(Object.entries(raw).map(([k,v])=>[k,JSON.parse(v)]));
 const cases=[],failures=[],future=[],excluded=[];
 const rows=J.inventory.modules,strictRows=strictPlan.modules,scopeProtected=rows.flatMap(r=>[{path:"/workspace/scratch/41adaf5a294f/"+r.source,sha256:r.source_sha256,bytes:r.source_bytes},{path:"/workspace/scratch/41adaf5a294f/"+r.object,sha256:r.object_sha256,bytes:r.object_bytes}]);
 const stable={source:J.endpoint,accepted:J.reachable,prior:J.anchored,joint:J.bridge,inactive:J.inactive,recovery:J.recovery,native:J.native,extra:J.extra,profile:J.profile,reverse:J.reverse,rc:J.rc,contracts:J.contracts,cr:J.compile,plan:strictPlan,rest:restoration42,restoration:restoration42};
 const parentList=Object.values(normalized),contractList=Object.values(J.contracts.groups);
 function fixtures(v,n,key){
   if(stable[v])return[stable[v]];
   if(v==="inventory")return n<325?[J.inventory]:[{protected_existing_files:scopeProtected}];
   if(v==="original")return n<57?[J.characterization_primary,J.compact_primary]:n<64?[J.characterization_primary]:[J.compact_primary];
   if(v==="acceptance")return n<64?[J.characterization_review]:[J.compact_review];
   if(v==="contract")return contractList;
   if(v==="report"||v==="primary")return parentList;
   if(v==="row"){
     if(n<89)return n<64?[J.characterization_primary.modules[0]]:[J.compact_primary.modules[0]];
     if(n>=334&&n<=337)return restoration42.protected_files;
     return strictRows;
   }
   if(v==="record"){
     if(n<260)return [...J.reachable.modules,...J.anchored.modules,...J.bridge.modules,...J.inactive.modules,...J.native.modules,...J.profile.modules,...J.reverse.modules,...J.rc.modules];
     return parentList.map(x=>x.modules[0]);
   }
   if(v==="entry"){if(n<200)return J.recovery.protected_files;if(n<230)return J.extra.protected_files;return rows;}
   if(v==="pin")return n<339?Object.values(strictPlan.files):scopeProtected;
   if(v==="r")return strictRows;
   if(v==="pins")return restoration42.modules;
   if(v==="p")return restoration42.modules.flatMap(m=>m.files);
   if(v==="objects")return restoration42.modules.map(m=>m.files.filter(p=>p.path.endsWith(".olean")));
   return null;
 }
 const local=new Set(["identity","inherited","restored","newly_restored","common_pairs","accepted_targets","allowed","out","base","environ","m"]);
 const futureFields={review:["status","plan_sha256","wrapper_sha256","helper_sha256"],rec:["status","module","before","after","endpoints","source_recompile","address_space_limit_bytes","timeout_per_step","steps"],s:["stage","returncode"],step:["stage","log_sha256"]};
 for(const m of wrapper.matchAll(/\b([A-Za-z_][A-Za-z0-9_]*)((?:\[(?:'[^']*'|[0-9]+)\])+)/g)){
   const line=wrapper.slice(0,m.index).split("\n").length,path=[...m[2].matchAll(/\[(?:'([^']*)'|([0-9]+))\]/g)].map(x=>x[1]!==undefined?x[1]:Number(x[2]));
   if(/^\s*=(?!=)/.test(wrapper.slice(m.index+m[0].length))||local.has(m[1])){excluded.push({line,access:m[0],reason:"LOCAL_ASSIGNMENT_OR_DERIVED_VALUE"});continue;}
   if(futureFields[m[1]]){const ok=futureFields[m[1]].includes(path[0]);future.push({line,access:m[0],known_producer_contract:ok,actual_value_not_asserted:true});if(!ok)failures.push("Unexpected future field "+m[0]);continue;}
   const xs=fixtures(m[1],line,path[0]);if(!xs){failures.push("Unmapped wrapper JSON read "+line+":"+m[0]);continue;}
   let ok=true;for(const x of xs){let value=x;for(const key of path){if(value===null||typeof value!=="object"||!Object.hasOwn(value,key)){ok=false;break;}value=value[key];}}
   cases.push({line,access:m[0],fixture_count:xs.length,pass:ok});if(!ok)failures.push("Missing wrapper field "+line+":"+m[0]);
 }
 const req=J.requirements,byPath=new Map(req.destinations.map(r=>[r.path,r])),root="/workspace/scratch/41adaf5a294f/";
 const complete=Object.fromEntries(Object.entries(strictPlan.files).map(([p,r])=>[p,r.sha256]));
 function check(name,pass){cases.push({name,pass});if(!pass)failures.push(name);}
 check("Accepted42 complete restoration record",restoration42.status==="PASS_42_SOURCE_BOUND_CANONICAL_IMPORTS"&&restoration42.module_count===42&&restoration42.compile_calls===0&&restoration42.kernel_replays===0&&restoration42.ledger_writes===0&&restoration42.modules.length===42);
 for(const r of restoration42.protected_files){const d=byPath.get(r.path);check("Restored original42 file "+r.path,!!d&&d.sha256===r.sha256&&d.bytes===r.bytes);complete[r.path.slice(root.length)]=r.sha256;}
 for(const r of scopeProtected){const d=byPath.get(r.path);check("Absolute import protection "+r.path,!!d&&d.sha256===r.sha256&&d.bytes===r.bytes);complete[r.path]=r.sha256;}
 for(const r of strictRows)for(const [p,pin]of [[r.source,r.source_sha256],[r.object,r.object_sha256],[r.compile_receipt,r.compile_receipt_sha256],[r.compile_log,r.compile_log_sha256],[r.source_snapshot,r.source_sha256]]){const d=byPath.get(root+p);check("Owned module original input "+p,!!d&&d.sha256===pin);complete[p]=pin;}
 complete["anchored_successor_normalization/toolchain/lean-4.19.0-linux/bin/lean"]=strictPlan.compiler_sha256;
 complete["anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"]=strictPlan.checker_sha256;
 check("Full2303 keys with172 absolute imports",Object.keys(complete).length===2303&&Object.keys(complete).filter(x=>x.startsWith(root)).length===172);
 for(const m of restoration42.modules){const objects=m.files.filter(p=>p.path.endsWith(".olean"));check("Canonical accepted42 pair "+m.module,objects.length===1&&strictPlan.accepted_module_pins[m.module]?.source===m.source_sha256&&strictPlan.accepted_module_pins[m.module]?.object===objects[0]?.sha256);}
 return{schema:"p196-family-wrapper-raw-json-consumer-audit-v1",status:failures.length?"FAIL":"PASS_RAW_JSON_FIELDS_AND_COMPLETE_PROTECTION_MAP",literal_json_reads:cases.filter(x=>x.access).length,checks:cases.length,failures,results:cases,future_execution_fields:future,excluded_local_accesses:excluded,complete_expected_protection_map:complete,subject_calls:0,wrapper_calls:0,proof_calls:0};
}
