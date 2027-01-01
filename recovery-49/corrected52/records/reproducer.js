return function(H,sourceRaw,external,mode="check"){
const S=JSON.parse(sourceRaw),checks=[],models=[],cache=new Map();let hashes=0,reused=0;
const pin=s=>{if(cache.has(s)){reused++;return cache.get(s);}hashes++;const p=H.pin(s);cache.set(s,p);return p;};
const ok=(v,label)=>{checks.push({label,pass:!!v});if(!v)throw Error(label)},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),eq=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),enc=v=>JSON.stringify(v,null,2)+"\n";
ok(S.schema==="p196.canonical52.compatibility-source.v2"&&S.status==="SOURCE_ONLY_UNSELECTED_RUNTIME_PENDING","EXACT_SOURCE_SCOPE");
ok(Array.isArray(S.records)&&S.records.length===S.record_count,"COMPLETE_RECORD_CENSUS");
const raw={},roles=new Set();
for(const row of S.records){ok(typeof row.role==="string"&&!roles.has(row.role),"UNIQUE_ROLE:"+row.role);roles.add(row.role);const body=row.complete_utf8??external[row.role];ok(typeof body==="string"&&eq(pin(body),row.pin),"WHOLE_ROLE:"+row.role);raw[row.role]=body;}
const prior=JSON.parse(raw["inputs/prior-SOURCE.json"]),before={};
for(const row of prior.records)if(typeof row.complete_utf8==="string"){ok(eq(pin(row.complete_utf8),row.pin),"WHOLE_PRIOR_INLINE:"+row.role);before[row.role]=row.complete_utf8;}
const oldP=JSON.parse(raw["inputs/prior-proposal.json"]),oldC=JSON.parse(raw["inputs/prior-closure.json"]),oldS=JSON.parse(before["selection.json"]),newS=JSON.parse(raw["selection.json"]),pairs=JSON.parse(raw["pairs.json"]).pairs,projection=JSON.parse(raw["projection.json"]);
const header=new Function(raw["helpers/text-headers.js"])(),headerProof=JSON.parse(raw["headers.json"]);let publicCount=0,privateCount=0;
ok(pairs.length===2,"EXACT_TWO_COMPATIBILITY_PAIRS");
for(const p of pairs){
 const old=oldP.pairs.find(x=>x.canonical_module===p.module),span=p.spans[0];
 ok(old&&old.after_complete_utf8===p.before_complete_utf8&&old.canonical_path===p.path,"EXACT_ACCEPTED_CANONICAL_BEFORE");
 ok(eq(pin(p.before_complete_utf8),p.before)&&eq(pin(p.after_complete_utf8),p.after),"WHOLE_TWO_IMAGES");
 ok(p.spans.length===1,"ONE_TOKEN_SPAN");
 const allowed=p.module.endsWith(".CofinalProfiles")?["List.length_eq_zero.mp","List.length_eq_zero_iff.mp"]:["simpa only [Nat.add_zero, hm]","simp only [Nat.add_zero, hm]"];
 ok(same([span.before,span.after],allowed),"EXACT_REPORTED_COMPATIBILITY_TOKEN");
 ok(p.before_complete_utf8.indexOf(span.before)===span.before_offset&&p.before_complete_utf8.lastIndexOf(span.before)===span.before_offset,"UNIQUE_BEFORE_TOKEN");
 ok(p.after_complete_utf8===p.before_complete_utf8.slice(0,span.before_offset)+span.after+p.before_complete_utf8.slice(span.before_offset+span.before.length),"WHOLE_MATH_FORWARD");
 ok(p.before_complete_utf8===p.after_complete_utf8.slice(0,span.after_offset)+span.before+p.after_complete_utf8.slice(span.after_offset+span.after.length),"WHOLE_MATH_INVERSE");
 const a=header(p.before_complete_utf8),b=header(p.after_complete_utf8),report=headerProof.rows.find(x=>x.module===p.module);
 ok(same(a,b),"ALL_HEADERS_IMPORTS_OPTIONS_NAMESPACES_LITERAL");
 for(const d of a.declarations){ok(b.declarations.find(x=>x.name===d.name)?.header===d.header,"LITERAL_DECLARATION:"+p.module+":"+d.name);d.private?privateCount++:publicCount++;}
 ok(same(report.declarations,a.declarations)&&same(report.imports,a.imports)&&same(report.options,a.options)&&same(report.namespaces,a.namespaces),"EXACT_TEXTUAL_HEADER_REPORT");
 ok(eq(pin(raw["math/"+p.module+".lean"]),p.after),"HOSTED_CURRENT_AFTER_BODY");
}
ok(publicCount===20&&privateCount===9,"COMPLETE_29_TEXTUAL_DECLARATIONS");
const construction=new Function(raw["builders/source.js"])()(H,{proposal:raw["inputs/prior-proposal.json"],closure:raw["inputs/prior-closure.json"],selection:before["selection.json"],pairs:raw["pairs.json"],projection:raw["projection.json"]});
for(const k of ["proposal","closure","selection"])ok(construction[k]===raw[k+".json"],"EXACT_SOURCE_CONSTRUCTOR:"+k);
ok(newS.new_sources.length===33&&newS.current_dependencies.length===19&&newS.operations.length===36,"EXACT_33_19_36_DOMAIN");
for(const row of oldS.new_sources){const changed=pairs.find(x=>x.module===row.module),expected={...row,...(changed?{source:changed.after}:{})};ok(same(newS.new_sources.find(x=>x.module===row.module),expected),"EXACT_CURRENT_SOURCE_ROW:"+row.module);}
ok(same(oldS.current_dependencies,newS.current_dependencies),"ALL_19_CURRENT_DEPENDENCY_ROWS_LITERAL");
ok(same(oldS.registry,newS.registry),"ALL_THREE_WHOLE_REGISTRY_ROWS_LITERAL");
const changedKeys=new Set(["canonical_proposal","source_closure","target_lean_tree","new_sources","operations"]);
for(const k of Object.keys(oldS))if(!changedKeys.has(k))ok(same(oldS[k],newS[k]),"LITERAL_SELECTION_POLICY:"+k);
for(const op of newS.operations){const prev=oldS.operations.find(x=>x.path===op.path),pair=pairs.find(x=>x.path===op.path);ok(op.operation==="A"&&op.before===null&&Object.keys(op.after).sort().join(",")==="bytes,git_blob,mode,type","EXACT_FOUR_KEY_A_TUPLE");ok(same(op,pair?{...prev,after:{mode:"100644",type:"blob",git_blob:pair.after.git_blob,bytes:pair.after.bytes}}:prev),"ONLY_TWO_LEAF_PINS_CHANGED");}


const T=new Function(raw["helpers/raw-tree.js"])(),A=JSON.parse(before["actual/Root-detached33.json"]),dirs=new Map(),oldDirs=new Map();
ok(projection.root_directories.length===10&&projection.after.commit===null&&projection.after.files===112046&&projection.after.sole_parent===oldP.base.commit,"COMPUTED_TEN_DIRECTORY_BOUNDARY");
const leaf=x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,...(x.size!==undefined?{size:x.size}:{})});
for(const d of projection.root_directories){
 const original=A.actual_directory_providers.find(x=>x.path===d.path);ok(original?.provider.complete_provider_utf8===d.complete_provider_utf8&&eq(pin(d.complete_provider_utf8),d.original_provider),"EXACT_RETAINED_ACTUAL_PROVIDER:"+d.path);
 const provider=JSON.parse(d.complete_provider_utf8);ok(provider.truncated===false&&same(provider.tree.map(leaf),d.before_entries),"COMPLETE_BEFORE_DIRECTORY:"+d.path);
 ok(T(H,d.before_entries).sha===d.before_tree&&T(H,d.after_entries).sha===d.after_tree&&provider.sha===d.before_tree,"NATIVE_DIRECTORY_HASH:"+d.path);
 ok(d.before_entries.length===d.after_entries.length,"DIRECTORY_DOMAIN_LITERAL");
 for(const e of d.before_entries){const a=d.after_entries.find(x=>x.path===e.path),full=d.path?d.path+"/"+e.path:e.path,p=pairs.find(x=>x.path===full);
 ok(a&&a.mode===e.mode&&a.type===e.type,"PATH_MODE_TYPE_PRESERVED:"+full);
 if(p)ok(e.sha===p.before.git_blob&&a.sha===p.after.git_blob&&a.size===p.after.bytes&&e.size===p.before.bytes,"EXACT_TWO_COMPATIBILITY_LEAVES");
 else if(e.type==="tree"&&dirs.has(full))ok(a.sha===dirs.get(full)&&e.sha===oldDirs.get(full),"CHANGED_CHILD_JOIN:"+full);
 else ok(same(a,e),"UNSELECTED_DIRECTORY_ENTRY_LITERAL:"+full);
 }
 dirs.set(d.path,d.after_tree);oldDirs.set(d.path,d.before_tree);
}
ok(dirs.get("")==="1e4cefc9adc7ba736ea4bba60b023c519441d20b"&&dirs.get("lean")==="e51eb99c6230e559add7d33d51da7213ea4e4f6d","EXACT_COMPUTED_CORRECTED_ROOT_AND_LEAN");
ok(oldDirs.get("")==="0dff31cc9976b7caebdab318237996ccaebeefd5"&&oldDirs.get("lean")==="3ab9d4ab1c2e9364b443db3730f9974c3986c5bb","EXACT_FAILED_PREDECESSOR_ROOT");
const controls=new Function(raw["builders/controls.js"])()(H,{selection:raw["selection.json"],old_selection:before["selection.json"],contract:before["canonical_delta_contract.py"],tests:before["test_canonical_delta.py"],driver:before["canonical_delta_verify.py"],renderer:before["renderer.js"],previous_render:raw["prior-render.json"],diagnostics:raw["diagnostics.py"],type_query_plan:before["type-query-plan.json"]});
for(const[k,name]of Object.entries({contract:"canonical_delta_contract.py",tests:"test_canonical_delta.py",driver:"canonical_delta_verify.py",renderer:"renderer.js",type_query_plan:"type-query-plan.json",binding_template:"binding-template.json"}))ok(controls[k]===raw[name],"EXACT_CONTROLS_CONSTRUCTOR:"+name);
const pmap={closure:[raw["inputs/prior-closure.json"],raw["closure.json"]],selection:[before["selection.json"],raw["selection.json"]],contract:[before["canonical_delta_contract.py"],raw["canonical_delta_contract.py"]],tests:[before["test_canonical_delta.py"],raw["test_canonical_delta.py"]],driver:[before["canonical_delta_verify.py"],raw["canonical_delta_verify.py"]],renderer:[before["renderer.js"],raw["renderer.js"]],"type-query-plan":[before["type-query-plan.json"],raw["type-query-plan.json"]]};
const corr=JSON.parse(raw["control-pairs.json"]);let spanCount=0;ok(corr.pairs.length===7,"SEVEN_WHOLE_CONTROL_PAIRS");
for(const row of corr.pairs){const[a,b]=pmap[row.role];ok(eq(pin(a),row.before)&&eq(pin(b),row.after),"WHOLE_CONTROL_PAIR:"+row.role);let f=a,g=b;for(const s of row.spans.slice().reverse()){ok(f.slice(s.before_offset,s.before_offset+s.before.length)===s.before&&g.slice(s.after_offset,s.after_offset+s.after.length)===s.after,"CONTROL_SPAN_PREIMAGES");f=f.slice(0,s.before_offset)+s.after+f.slice(s.before_offset+s.before.length);g=g.slice(0,s.after_offset)+s.before+g.slice(s.after_offset+s.after.length);spanCount++;}ok(f===b&&g===a,"WHOLE_CONTROL_FORWARD_INVERSE:"+row.role);}
ok(raw["canonical_delta_contract.py"]===before["canonical_delta_contract.py"].replace(oldS.target_lean_tree,newS.target_lean_tree),"ALL_CONTRACT_PREDICATES_LITERAL");
const maskedTests=x=>x.replace(/^CONTRACT_PIN=.*$/m,"CONTRACT_PIN=BOUND").replace(/^SELECTION_PIN=.*$/m,"SELECTION_PIN=BOUND");
ok(maskedTests(raw["test_canonical_delta.py"])===maskedTests(before["test_canonical_delta.py"]),"ALL_24_METHODS_AND_TEST_MECHANICS_LITERAL");
ok(raw["canonical_delta_verify.py"].replace(/^PINS=.*$/m,"PINS=BOUND")===before["canonical_delta_verify.py"].replace(/^PINS=.*$/m,"PINS=BOUND"),"NATIVE_COMMANDS_RESOURCE_POLICY_OBJECT_GATES_LITERAL");
const q=JSON.parse(raw["type-query-plan.json"]),oq=JSON.parse(before["type-query-plan.json"]);let publicQueries=0;
ok(q.records.length===33,"EXACT_33_TYPE_QUERY_DOMAIN");
for(const row of q.records){const old=oq.records.find(x=>x.module===row.module);ok(row.complete_utf8===old.complete_utf8&&same(row.identity,old.identity)&&same(row.public_names,old.public_names),"LITERAL_TYPE_AXIOM_QUERY:"+row.module);publicQueries+=row.public_names.length;}


const files={};for(const name of ["public_common.py","public_products.py","public_native_call.py"])files[name]=before[name];
for(const name of ["canonical_delta_contract.py","selection.json","test_canonical_delta.py","canonical_delta_verify.py"])files[name]=raw[name];
const binding=JSON.parse(raw["model-binding.json"]),render=new Function(raw["renderer.js"])(),model=render(H,files,binding.value);
ok(binding.qualification.startsWith("Qualified JavaScript")&&same(model,JSON.parse(raw["model-render.json"]).value),"QUALIFIED_EXACT_RENDER_NO_AUTHORITY");
const priorRender=JSON.parse(raw["prior-render.json"]),priorBinding=JSON.parse(priorRender.binding),priorPaths=new Map(priorRender.operations.map(x=>[x.path,x.after]));
ok(model.operations.length===7&&model.operations.every(x=>x.operation==="M"&&x.before!==null),"EXACT_SEVEN_M_TEN_EXISTING_PATHS");
for(const op of model.operations)ok(same(op.before,priorPaths.get(op.path)),"GENUINE_PRIOR_PATH_PREIMAGE:"+op.path);
const index=model.workflow.indexOf("      - name: Print complete bounded selected native diagnostics\n");
ok(index>model.workflow.indexOf("      - name: Retain complete diagnostics for every outcome"),"AFTER_ORIGINAL_ARTIFACT_RETENTION");
const expected=priorRender.workflow.split(priorBinding.target.commit).join(binding.value.target.commit)
.split(pin(before["canonical_delta_verify.py"]).sha256).join(pin(raw["canonical_delta_verify.py"]).sha256)
.split(pin(priorRender.manifest).sha256).join(pin(model.manifest).sha256);
ok(model.workflow.slice(0,index)===expected,"ENTIRE_NATIVE_WORKFLOW_PREFIX_LITERAL_EXCEPT_THREE_BINDINGS");
const segment=model.workflow.slice(index),script=segment.split(" <<'PY'\n")[1]?.split("\n          PY\n")[0]?.split("\n").map(x=>x.slice(10)).join("\n")+"\n";
ok(script===raw["diagnostics.py"],"WHOLE_DIAGNOSTIC_SCRIPT_EMBEDDED");
ok(segment.includes("        if: always()\n")&&segment.includes("        timeout-minutes: 2\n")&&segment.includes("ulimit -v 524288")&&segment.includes("ulimit -t 90")&&segment.includes("ulimit -s 65536"),"BOUNDED_ALWAYS_RUN_DIAGNOSTICS");
const lengths=model.workflow.split("run: |\n").slice(1).map(x=>x.split("      - name:")[0].length);
ok(lengths.length===2&&lengths.every(x=>x<=21000),"BOTH_RUN_STEPS_WITHIN_LITERAL_21000_CAP");
ok(model.workflow.includes("permissions:\n  contents: read\n")&&!model.workflow.includes("contents: write"),"READ_ONLY_WORKFLOW");
const ds=raw["diagnostics.py"];
for(const s of ["FILE_MAX=4194304","WIRE_MAX=8388608","CHUNK=16384","MAX_FILES=128","os.O_RDONLY|os.O_NOFOLLOW|os.O_CLOEXEC","fields(first)==fields(last)==fields(current)","same_pin(pin(records[name]),row[\"identity\"])","same_pin(pin(records[target]),expected)","type(expected[\"bytes\"]) is int","set(expected)=={\"bytes\",\"sha256\",\"git_blob\"}","\"truncation\":False","sys.stdout.buffer.write(row)"])
ok(ds.includes(s),"DIAGNOSTIC_GUARD:"+s);
ok(!/\b(?:subprocess|requests|urllib|socket|exec|eval|chmod|unlink|replace)\b/.test(ds),"DIAGNOSTICS_NO_NETWORK_NATIVE_OR_FILE_MUTATION");
ok(ds.indexOf("need(sum(len(row) for row in wire)<=WIRE_MAX")<ds.indexOf("for row in wire:sys.stdout.buffer.write(row)"),"WHOLE_WIRE_BOUND_BEFORE_FIRST_OUTPUT");
const methods=[...raw["test_canonical_delta.py"].matchAll(/^    def (test[0-9]+_[A-Za-z0-9_]+)\(/gm)].map(x=>x[1]).sort();
ok(methods.length===24&&ds.includes("EXPECTED_METHODS="+JSON.stringify(methods)),"EXACT_24_CASE_DOMAIN");
function modelCase(name,fn,refuse=false){let error=null;try{fn();}catch(e){error=String(e);}ok(refuse?error!==null:error===null,"MODEL:"+name);models.push({name,pass:true,refused:refuse,scope:"Qualified JavaScript source model only, not Python/native execution."});}
modelCase("valid synthetic renderer",()=>render(H,files,binding.value));
for(const[name,edit]of [
["missing Root SOURCE",b=>b.Root_source_adoption=null],["missing actual tree",b=>b.physical_actual=null],
["stale selection",b=>b.selection=pin(before["selection.json"])],["old Lean tree",b=>b.target.lean_tree=oldS.target_lean_tree],
["boolean file count",b=>b.target.files=true],["extra authority field",b=>b.grant="not selected"],
["ref write",b=>b.remote_ref_writes=true],["claimed native acceptance",b=>b.whole_repository_native_acceptance=true]
]){const b=JSON.parse(JSON.stringify(binding.value));edit(b);modelCase(name,()=>render(H,files,b),true);}
modelCase("changed driver rejected",()=>render(H,{...files,"canonical_delta_verify.py":files["canonical_delta_verify.py"]+"\n"},binding.value),true);
const log=raw["original-log.txt"],frames=log.split("\n").filter(x=>x.includes("PUBLIC_NATIVE_FAILURE_BODY ")).map(x=>JSON.parse(x.slice(x.indexOf("PUBLIC_NATIVE_FAILURE_BODY ")+"PUBLIC_NATIVE_FAILURE_BODY ".length)));
const stdout=frames.find(x=>x.path==="phases/028-literal-changed-verifier/stdout.log");
ok(stdout&&stdout.complete_display===false&&stdout.displayed_bytes===65536&&pin(stdout.utf8).bytes===65536&&stdout.whole.bytes===68922,"WHOLE_RETAINED_LOG_PARTIAL_STDOUT_BOUNDARY");
ok(stdout.utf8.includes("List.length_eq_zero_iff")&&stdout.utf8.includes("Family.lean:93:4: try 'simp' instead of 'simpa'"),"BOTH_REPORTED_ERRORS");
const p=JSON.parse(raw["proposal.json"]);ok(p.failed_diagnostic_boundary.stdout.unread_bytes===3386&&p.failed_diagnostic_boundary.stdout.complete_diagnostic_list===false&&p.current_native_acceptance===null,"UNREAD_TAIL_AND_NO_CURRENT_ACCEPTANCE");
const peer=new Function(raw["independent/checker.js"])()(H,raw["pairs.json"]);
ok(typeof peer==="string"?peer===raw["independent/result.json"]:enc(peer)===raw["independent/result.json"],"EXACT_31_CONDITION_INDEPENDENT_PAIR_REPLAY");


function safePath(s){return typeof s==="string"&&s.length>0&&!s.startsWith("/")&&!s.split("/").some(x=>x===""||x==="."||x==="..");}
function pathModel(s){if(!safePath(s))throw Error("EXACT_PATH");}
modelCase("ordinary selected phase path",()=>pathModel("phases/028-literal-changed-verifier/stdout.log"));
for(const s of ["../stdout.log","/tmp/stdout.log","phases//stdout.log"])modelCase("refuse diagnostic path "+s,()=>pathModel(s),true);
const chunkModel=(size)=>{if(!Number.isSafeInteger(size)||size<0||size>4194304)throw Error("FILE_BOUND");const spans=[];for(let at=0;at<size;at+=16384)spans.push({offset:at,bytes:Math.min(16384,size-at)});if(spans.reduce((n,x)=>n+x.bytes,0)!==size||spans.some((x,i)=>x.offset!==i*16384))throw Error("CHUNK_COVERAGE");return spans;};
modelCase("complete 262144-byte sixteen-chunk coverage",()=>{if(chunkModel(262144).length!==16)throw Error("COUNT");});
modelCase("complete 68922-byte five-chunk coverage",()=>{const rows=chunkModel(68922);if(rows.length!==5||rows[4].bytes!==3386)throw Error("TAIL_COVERAGE");});
modelCase("empty file remains a complete zero-chunk file",()=>{if(chunkModel(0).length)throw Error("ZERO");});
modelCase("per-file overbound refusal",()=>chunkModel(4194305),true);
modelCase("boolean file size refusal",()=>chunkModel(false),true);
modelCase("encoded wire overflow refused before output",()=>{const encodedMinimum=2*Math.ceil(4194304/3)*4;if(encodedMinimum>8388608)throw Error("WIRE_BOUND");},true);
const fileMap=JSON.parse(raw["file-map.json"]),iface=JSON.parse(raw["interface.json"]);
ok(fileMap.fixed_files.length===7&&same(fileMap.expected_delta,{A:0,M:7,D:0}),"EXACT_CURRENT_MATERIALIZATION_DOMAIN");
for(const row of fileMap.fixed_files){const name=row.path.split("/").pop();ok(row.mode==="100644"&&eq(pin(files[name]),row.identity),"CURRENT_FIXED_FILE:"+name);}
ok(eq(iface.controls.renderer,pin(raw["renderer.js"]))&&eq(iface.selection,pin(raw["selection.json"]))&&iface.evidence_limits.python_execution_here===0&&iface.evidence_limits.native_execution_here===0&&iface.evidence_limits.original_endpoint_requests_here===0,"EXACT_INTERFACE_SOURCE_ONLY");
ok(iface.evidence_limits.original_new_stdout.unread_tail_bytes===3386&&iface.evidence_limits.old_object_acceptance===null,"BOTH_FAILED_RUNS_NO_INHERITED_OBJECT_CREDIT");
const recovery=JSON.parse(raw["history/reset.json"]);ok(recovery.mutation_in_reset_cell===false&&recovery.native_execution===false&&recovery.original_endpoints===false,"PRESERVED_RESET_BOUNDARY");
ok(mode==="check","EXACT_REPRODUCER_MODE");
return enc({schema:"p196.canonical52.compatibility-source-result.v2",status:"PASS_SOURCE_ONLY_UNSELECTED",record_count:S.records.length,whole_role_bytes:S.records.reduce((n,x)=>n+x.pin.bytes,0),source_conditions:checks.length,all_conditions_pass:true,qualified_js_models:models.length,models,math_pairs:2,math_spans:2,control_pairs:7,control_spans:spanCount,textual_declarations:{public:publicCount,private:privateCount,total:29},native_domain:{new:33,unchanged_dependencies:19,unchanged_preexisting:7492,registry_fragments:3,public_query_names:publicQueries},independent_pair_conditions:31,computed_target:projection.after,owned_case_methods:methods,diagnostic_bounds:{per_file_bytes:4194304,encoded_total_bytes:8388608,max_files:128,chunk_bytes:16384,run_block_characters:lengths},hashing:{memo_scope:"Exact complete byte-string keys within this source replay only",new_hashes:hashes,reused_identical_hashes:reused},failed_original_stdout:{whole_bytes:68922,displayed_bytes:65536,unread_tail_bytes:3386,complete_error_list:false},actual_corrected24:null,actual_corrected52:null,old7492_acceptance:null,python_executions:0,native_executions:0,original_endpoint_requests:0,ref_updates:0,qualification:"Whole source/projection/inverse/header checks and explicitly qualified JavaScript models. No Python parse/execution, current native acceptance, original tail completion, materialized target, or cross-run same-object join."});
};