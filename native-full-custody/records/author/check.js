function checkFullCustody(C,G,H,J){
 const checks=[],models=[];
 const eq=(a,b)=>J(a)===J(b);
 const check=(label,ok,observation)=>checks.push({label,pass:!!ok,...(observation===undefined?{}:{observation})});
 const same=(label,a,b)=>check(label,eq(a,b));
 const R=G.records;
 for(const [path,r]of Object.entries(R)){same("whole current identity "+path,H.pin(r.complete_utf8),r.identity);if(path.endsWith(".json")){let x;try{x=JSON.parse(r.complete_utf8);}catch{}check("complete JSON "+path,!!x);}}
 const helper=R["source/collect_native_zip.py"].complete_utf8,tests=R["source/test_original_custody.py"].complete_utf8,wf=R["source/original-evidence-custody.yml"].complete_utf8;
 same("literal current25/27 helper",helper,C.base["source/collect_native_zip.py"].complete_utf8);
 same("literal all22 tests",tests,C.base["source/test_original_custody.py"].complete_utf8);
 const declarations=s=>(s.match(/^\s*(?:async )?def [A-Za-z0-9_]+\(/gm)||[]).length;
 same("helper declarations remain33",declarations(helper),33);
 same("owned Python test methods22",(tests.match(/^    def test_/gm)||[]).length,22);
 const testNames=[...tests.matchAll(/^    def (test_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]);
 for(const name of testNames){const extract=s=>{const at=s.indexOf("    def "+name+"("),end=s.indexOf("\n    def ",at+1);return s.slice(at,end<0?s.indexOf("\ndef main():",at):end);};same("method literal "+name,extract(tests),extract(C.base["source/test_original_custody.py"].complete_utf8));}
 check("current helper27 literal",helper.includes('CURRENT_EXECUTOR, CURRENT_FENCE = "301", 27'));
 check("unchanged682d parent",helper.includes('PARENT = "682d49d01b369983335b0ed353319161e884b9f0"'));
 let reconstructed=C.base["source/original-evidence-custody.yml"].complete_utf8;
 for(const m of G.workflow_changes){same("workflow original occurrence "+m.label,reconstructed.split(m.old).length-1,m.occurrences);reconstructed=reconstructed.split(m.old).join(m.new);}
 same("exact limited workflow construction",reconstructed,wf);
 const marker="      - name: Check synthetic custody regressions before original acquisition";
 same("all test/acquisition/custody/upload commands byte-exact",wf.slice(wf.indexOf(marker)),C.base["source/original-evidence-custody.yml"].complete_utf8.slice(C.base["source/original-evidence-custody.yml"].complete_utf8.indexOf(marker)));
 const corr=JSON.parse(R["correspondence.json"].complete_utf8);
 same("nine complete changed pairs",corr.pair_count,9);
 let spans=0;
 for(const p of corr.pairs){
  same("pair before authentic "+p.path,p.before.complete_utf8,C.base[p.path].complete_utf8);same("pair after authentic "+p.path,p.after.complete_utf8,R[p.path].complete_utf8);
  same("before whole pin "+p.path,H.pin(p.before.complete_utf8),p.before.identity);same("after whole pin "+p.path,H.pin(p.after.complete_utf8),p.after.identity);
  const apply=(str,rows,label)=>{let v=str;for(const row of rows.slice().sort((a,b)=>b.before_offset_utf8-a.before_offset_utf8)){same(label+" preimage@"+row.before_offset_utf8,v.slice(row.before_offset_utf8,row.before_offset_utf8+row.removed_bytes),row.removed_utf8);same(label+" removed bytes@"+row.before_offset_utf8,H.utf8(row.removed_utf8).length,row.removed_bytes);same(label+" inserted bytes@"+row.before_offset_utf8,H.utf8(row.inserted_utf8).length,row.inserted_bytes);v=v.slice(0,row.before_offset_utf8)+row.inserted_utf8+v.slice(row.before_offset_utf8+row.removed_bytes);}return v;};
  same("whole forward "+p.path,apply(p.before.complete_utf8,p.forward.spans,p.path+" forward"),p.after.complete_utf8);
  same("whole inverse "+p.path,apply(p.after.complete_utf8,p.inverse.spans,p.path+" inverse"),p.before.complete_utf8);
  same("pair spans count "+p.path,p.span_count,p.forward.spans.length);same("inverse count "+p.path,p.inverse.spans.length,p.forward.spans.length);spans+=p.span_count;
 }
 same("aggregate spans",corr.span_count,spans);
 const input=JSON.parse(R["templates/input.json"].complete_utf8),request=JSON.parse(R["templates/request.json"].complete_utf8),opaque=JSON.parse(R["templates/opaque-original-backup.json"].complete_utf8),review=JSON.parse(R["templates/Root-review.json"].complete_utf8),cm=JSON.parse(R["templates/control-manifest.json"].complete_utf8),contract=JSON.parse(R["contract.json"].complete_utf8),recipe=JSON.parse(R["instantiation-recipe.json"].complete_utf8),manifest=JSON.parse(R["source-manifest.json"].complete_utf8),render=JSON.parse(R["rendering-contract.json"].complete_utf8),roles=JSON.parse(R["full-role-expectations.json"].complete_utf8);
 same("INPUT exact unchanged field domain",Object.keys(input).sort(),Object.keys(JSON.parse(C.base["templates/input.json"].complete_utf8)).sort());
 same("request exact unchanged field domain",Object.keys(request).sort(),Object.keys(JSON.parse(C.base["templates/request.json"].complete_utf8)).sort());
 same("request complete INPUT",request.input,input);
 for(const k of ["run_id","attempt","job_id","job_name","controller","head_branch","source_candidate","source_tree","evidence_kind"])same("fixed target "+k,input[k],G.fixed[k]);
 same("exact expected original artifact name",input.artifact.name,"final-integrated-migration-52378968694-1");
 same("source-qualified job name",input.job_name,"native");
 same("artifact unbound",[input.artifact.id,input.artifact.bytes,input.artifact.sha256,input.artifact.created_at],[null,null,null,null]);
 same("terminal outcomes unbound",[input.run_conclusion,input.job_conclusion,input.expected_steps],[null,null,null]);
 same("actual opaque capability unbound",input.opaque_original_backup,null);
 same("request inactive",request.enabled,false);same("request branch unbound",request.branch,null);same("request review unbound",request.independent_source_review,null);same("grant reference unbound",request.authorization.reference,null);
 same("request current ownership",[request.authorization.current_executor,request.authorization.assembly_fence,request.authorization.current_fence],["301",25,27]);
 same("one proposed ZIP budget",[request.authorization.original_zip_prior_acquisitions,request.authorization.maximum_original_zip_acquisitions],[0,1]);
 same("fixed existing native-full limits",request.limits,{entries:128,expanded_bytes:67108864,member_bytes:16777216,regular_members:null,total_seconds:660,work_seconds:480});
 same("opaque template key domain",Object.keys(opaque).sort(),Object.keys(JSON.parse(C.base["templates/opaque-original-backup.json"].complete_utf8)).sort());
 same("opaque inactive",opaque.enabled,false);same("opaque unknown fields",[opaque.original_artifact_id,opaque.original_artifact_bytes,opaque.original_artifact_sha256,opaque.original_expires_at,opaque.destination_artifact,opaque.root_authorization_reference],[null,null,null,null,null,null]);
 same("opaque frozen run",[opaque.original_run_id,opaque.original_attempt],[52378968694,1]);same("opaque one day",opaque.retention_days,1);
 same("opaque flags",[opaque.git_export_authorized,opaque.native_acceptance_authorized],[false,false]);
 same("opaque classification",opaque.access_classification,"SAME_PUBLIC_REPOSITORY_SIGNED_IN_READ_ACCESS");
 same("opaque validation label",opaque.member_validation_status,"UNVALIDATED_ORIGINAL_ARCHIVE");
 for(const k of ["reviewer_task","status","actual_source_read","evidence"])same("Root review inert "+k,review[k],null);
 same("Root review input null",review.subject.input,null);
 same("Root review helper",review.subject.source,R["source/collect_native_zip.py"].identity);same("Root review tests",review.subject.tests,R["source/test_original_custody.py"].identity);same("Root review inert workflow",review.subject.workflow,R["source/original-evidence-custody.yml"].identity);
 same("manifest inactive",cm.activation,null);same("control current five descriptor fields",Object.keys(cm.files).sort(),Object.keys(JSON.parse(C.base["templates/control-manifest.json"].complete_utf8).files).sort());
 same("control future request",cm.files["controls/request.json"],null);same("control future Root review",cm.files["controls/independent-source-review.json"],null);
 for(const [field,path]of [[".github/workflows/original-evidence-custody.yml","source/original-evidence-custody.yml"],["controls/collect_native_zip.py","source/collect_native_zip.py"],["controls/test_original_custody.py","source/test_original_custody.py"]])same("control complete source "+field,cm.files[field],R[path].identity);
 same("six exact control leaves",recipe.exact_control_files.length,6);same("required literal parent",recipe.required_parent,"682d49d01b369983335b0ed353319161e884b9f0");
 same("current ownership metadata",contract.current_ownership,{executor:"301",assembly_fence:25,transport_fence:27});
 for(const [name,ref]of [["helper","source/collect_native_zip.py"],["tests","source/test_original_custody.py"],["workflow","source/original-evidence-custody.yml"],["contract","contract.json"],["recipe","instantiation-recipe.json"],["rendering","rendering-contract.json"],["expected_roles","full-role-expectations.json"]])same("current source manifest pin "+name,manifest[name],R[ref].identity);
 same("recipe contract",recipe.contract,R["contract.json"].identity);same("recipe helper",recipe.source,R["source/collect_native_zip.py"].identity);same("recipe tests",recipe.tests,R["source/test_original_custody.py"].identity);same("recipe workflow",recipe.workflow,R["source/original-evidence-custody.yml"].identity);
 for(const doc of [manifest,recipe])for(const [path,pin]of Object.entries(doc.templates))same("template exact pin "+path,pin,R[path].identity);
 same("all expected roles source-derived",roles.source_expectations,C.findings.inventory);
 same("minimum47 regular required",roles.source_expectations.minimum_archive_regular_files,47);same("consumer50 roles",roles.source_expectations.required_consumer_original_roles,50);same("all archive role paths unique",new Set(roles.source_expectations.archive_roles).size,roles.source_expectations.archive_roles.length);
 same("no observed inventory",roles.actual_original_inventory,null);same("no actual fit",roles.actual_profile_fit,null);same("no consumer admission",roles.actual_consumer_admission,null);
 same("exact small source receipts",input.prior_evidence,G.priors);same("prior count2",input.prior_evidence.length,2);
 for(const v of input.prior_evidence){check("prior<=2MiB "+v.role,v.bytes>0&&v.bytes<=2097152);check("prior role "+v.role,/^[a-z][a-z0-9_-]{0,79}$/.test(v.role));check("prior complete descriptor "+v.role,/^[0-9a-f]{40}$/.test(v.git_blob)&&/^[0-9a-f]{64}$/.test(v.sha256));}
 same("no larger SOURCE packet in original prior list",input.prior_evidence.some(x=>x.git_blob==="70839ea112120b0fba02a13165d3dfd3fadb4b3d"),false);
 let tokenCount=0;for(const t of render.tokens){same("exact pending token count "+t.token,wf.split(t.token).length-1,t.occurrences);tokenCount+=t.occurrences;}
 same("six pending token families",render.tokens.length,6);same("eight terminal substitutions",tokenCount,8);same("render contract count",render.total_exact_substitutions,8);
 for(const old of ["52388701836","18089755675","162047441163","e1b86cb80a3a6934d3da88331e71c40694f64eb8","maintenance-regressions"])check("old fixture target absent from current workflow "+old,!wf.includes(old));
 check("native full profile explicit",wf.includes('assert subject["evidence_kind"] == "native-full"'));
 check("frozen artifact name independently asserted",wf.includes('assert subject["artifact"]["name"] == "final-integrated-migration-52378968694-1"'));
 check("full backup required",wf.includes('assert isinstance(opaque, dict) and opaque["enabled"] is True'));
 check("fixed current fences retained",wf.includes('assert request["authorization"]["current_fence"] == 27')&&wf.includes('assert request["authorization"]["assembly_fence"] == 25'));
 same("unchanged no new Python methods",recipe.new_Python_methods,0);same("unchanged22 source",recipe.unchanged_Python_methods,22);
 same("full bounds numerical",contract.bounds,{central_entries_max:128,regular_members:null,compressed_max:8388608,expanded_max:67108864,member_max:16777216,metadata_and_each_prior_max:2097152,prior_descriptors_max:4,command_stream_bytes_max:1048576,ordinary_backup_bytes_max:134217728,disk_reserve_bytes:536870912,work_seconds:480,total_seconds:660,outer_seconds:690,outer_grace_seconds:10,job_minutes:20,synthetic_methods:22,synthetic_seconds:45,synthetic_grace_seconds:5,opaque_retention_days:1,opaque_expiry_margin_seconds:87600});
 for(const [name,v]of Object.entries(manifest.actual))same("unissued current actual "+name,v,null);
 same("author forbidden action counters",contract.author_actions,{original_requests:0,Python_executions:0,native_executions:0,control_issuances:0,ref_mutations:0,worker_reruns:0});
 // Explicit source-only models of already-frozen profile selection; not Python execution.
 const legacy={entries:128,expanded_bytes:33554432,member_bytes:16777216,regular_members:null,total_seconds:660,work_seconds:480},full={...legacy,expanded_bytes:67108864};
 function model(limits,kind,capability){if(limits===null||eq(limits,legacy))return[33554432,67108864,268435456];if(!eq(limits,full))throw Error("CAPACITY_PROFILE_EXACT");if(kind!=="native-full"||!capability)throw Error("FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");return[67108864,134217728,536870912];}
 function modelCase(name,fn,expected){try{const got=fn();const ok=eq(got,expected);models.push({name,pass:ok,observed:got});check("qualified JS model "+name,ok);}catch(e){const got=String(e.message),ok=got===expected;models.push({name,pass:ok,error:got});check("qualified JS model "+name,ok);}}
 modelCase("legacy unchanged",()=>model(legacy,"maintenance-regressions",null),[33554432,67108864,268435456]);
 modelCase("full explicit",()=>model(full,"native-full",{}),[67108864,134217728,536870912]);
 modelCase("full needs opaque",()=>model(full,"native-full",null),"FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");
 modelCase("full kind exact",()=>model(full,"maintenance-regressions",{}),"FULL_CAPACITY_REQUIRES_OPAQUE_ORIGINAL");
 for(const [key,val]of [["expanded_bytes",67108865],["expanded_bytes",67108863],["member_bytes",16777217],["entries",129],["regular_members",47],["work_seconds",481],["total_seconds",661]])modelCase("bound rejected "+key+"="+val,()=>model({...full,[key]:val},"native-full",{}),"CAPACITY_PROFILE_EXACT");
 return{status:checks.every(x=>x.pass)?"PASS_STATIC_SOURCE_ONLY":"FAIL",checks,check_count:checks.length,failed:checks.filter(x=>!x.pass),qualified_models:models,actual_Python:null,actual_original_calls:0,actual_fit:null,summary:{pairs:9,spans,helper_changed_bytes:0,test_changed_bytes:0,test_methods:22,new_test_methods:0,workflow_token_occurrences:tokenCount}};
}
