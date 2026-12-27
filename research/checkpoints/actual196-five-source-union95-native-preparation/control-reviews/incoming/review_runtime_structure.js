function reviewRuntimeStructure(I,H){
const C=[],a=(name,ok)=>C.push({name,passed:!!ok}),f=I.files,S=f["prepare_five_union95_gate.py"],R=f["git_origin_cache.py"],W=f["research-serotine95-five-source-union95.yml.txt"];
const blocks=(s,m=false)=>{const re=m?/^    def (\w+)\(/gm:/^(?:def (\w+)\(|class (\w+):)/gm,x=[...s.matchAll(re)];return Object.fromEntries(x.map((v,i)=>[v[1]||v[2],s.slice(v.index,x[i+1]?.index??s.length)]));};
const old=blocks(I.baseline_controller),cur=blocks(S),om=blocks(old.NativeGate,true),cm=blocks(cur.NativeGate,true),D=JSON.parse(f["CONTROL_DELTA.json"]);
const eq=(x,y)=>JSON.stringify(x)===JSON.stringify(y),pin=(x,y)=>["bytes","sha256","git_blob"].every(k=>x[k]===y[k]);
function change(s,d,inv){const before=inv?d.after:d.before,after=inv?d.before:d.after,part=d.callable?blocks(s)[d.callable]:s;if(typeof part!=="string"||part.split(before).length!==2)throw Error(d.label);const next=part.replace(before,after);if(next.replace(after,before)!==part)throw Error("inverse "+d.label);return d.callable?s.replace(part,next):next;}
a("50_complete_reversible_frames",D.frames.length===50);
const before={controller:I.baseline_controller,reader:I.baseline_reader,workflow:I.baseline_workflow},after={controller:S,reader:R,workflow:W};
for(const name of Object.keys(before)){let v=before[name];for(const d of D.frames.filter(x=>x.file===name)){let ok=true;try{v=change(v,d,false);}catch{ok=false;}a("frame:"+name+":"+d.label,ok);}a("whole_forward:"+name,v===after[name]);v=after[name];let ok=true;try{for(const d of D.frames.filter(x=>x.file===name).reverse())v=change(v,d,true);}catch{ok=false;}a("whole_inverse:"+name,ok&&v===before[name]);}
a("28_complete_controller_blocks",Object.keys(old).length===28&&eq(Object.keys(old),Object.keys(cur)));
for(const name of Object.keys(old))a("controller_block:"+name,(old[name]!==cur[name])===["load_scope","bind_control_review","preflight","prepare","NativeGate"].includes(name));
a("seven_native_methods",Object.keys(om).length===7&&eq(Object.keys(om),Object.keys(cm)));
for(const name of Object.keys(om))a("native_method:"+name,(om[name]!==cm[name])===["__init__","execute"].includes(name));
a("literal_reader_callable_bodies",eq(blocks(R),blocks(I.baseline_reader)));
const FB=JSON.parse(f["FUNCTION_BINDINGS.json"]);a("all_published_function_pins",FB.top_level_blocks.every(x=>pin(H(old[x.name]),x.before)&&pin(H(cur[x.name]),x.after))&&FB.native_methods.every(x=>pin(H(om[x.name]),x.before)&&pin(H(cm[x.name]),x.after)));
for(const p of I.literal_pipeline_files)a("literal_old94_file:"+p,f[p]===I.inherited_files[p]);
const P=cur.prepare,N=cm.__init__,F=cur.preflight,G=f["restore_received_git1.py"];
const guards={
verified91:P.includes('restoration["status"]=="VERIFIED" and restoration["provider_count"]==91 and restoration["source_object_files"]==182'),
verified94:P.includes('assert len(old)==94 and set(old)==set(EXPECTED_PREVIOUS_MODULES)'),
normalized94:P.includes('"source_object_files":188,')&&P.includes('"source":{"bytes":old[m]["source_bytes"],"sha256":old[m]["source_sha256"]}')&&P.includes('"object":{"bytes":old[m]["object_bytes"],"sha256":old[m]["object_sha256"]}'),
five_argument_installer:P.includes("restore_received_git1.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration94)"),
received_result_shape:P.includes('received_result["base_provider_count"]==94 and received_result["extra_provider_count"]==1')&&P.includes('received_result["provider_count"]==95 and received_result["source_object_files"]==2'),
literal_old94_map:P.includes("assert canonical_json({m:old[m] for m in EXPECTED_PREVIOUS_MODULES})==previous_old"),
accepted174_exclusion:P.includes("assert module not in old and module not in EXPECTED_MODULES")&&P.includes('assert list(received_result["providers"])==EXPECTED_RECEIVED_ONE_MODULES'),
context95:P.includes('"old_module_count":95,"provider_union_count":95')&&P.includes('"source_object_files":190'),
native95:N.includes('self.bound["old_module_count"]==self.bound["provider_union_count"]==95')&&N.includes('self.bound["source_object_files"]==190'),
native_all95_pairs:N.includes("for result in (restored_result,extra_result,received_result):")&&N.includes('assert item[role]==self.bound["dependencies"][module][role]'),
process_zero:P.includes('received_result["original_artifact_requests"]==received_result["accepted_proof_processes"]==received_result["native_processes"]==received_result["ref_mutations"]==0'),
exact_plan:G.includes('plan = read_pinned(here / "EXTRA_RECEIVED_GIT1_PLAN.json", PLAN_PIN)')&&G.includes('plan["schema"] == "p196-five-received-git1-restoration-plan-v1"'),
original_validator:G.includes("output = validator.validate_original_members(case, members)")&&G.includes('require(output == descriptor["providers"] and list(output) == list(MODULES)'),
actual94_dependencies:G.includes('require(row[role] == pair_pin(by[module][role])')&&G.includes('pair_pin(original_context["dependencies"][module][role]) == pair_pin(row[role])'),
no_overwrite:G.includes('require(not path.exists() and not path.is_symlink()')&&G.includes('with path.open("xb")'),
fixed_caps:G.includes("MAX_OBJECT_BYTES = 4194304")&&G.includes("MAX_METADATA_BYTES = 1048576")&&G.includes("MAX_TOTAL_BYTES = 8388608"),
qualified_print:F.includes('if command in target["endpoints"]:\n                resolved.append(command)\n            else:')&&F.includes("assert namespace_start < match.start() < namespace_end"),
derived_cache_prefix:R.includes('str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")'),
head_only_cache:R.includes('target = "HEAD:" + entry["cache_path"]')&&!R.includes('"fetch"'),
distinct_current_controls:F.includes("assert len(reviewers)==len(set(reviewers))==2"),
workflow_route:W.includes("    branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&!W.includes("workflow_dispatch"),
workflow_permissions:W.includes("  contents: read\n  actions: read\n")&&W.includes("  cancel-in-progress: false"),
resources:W.includes("ulimit -v 8388608")&&W.includes("ulimit -s 65536")&&W.includes("ulimit -t 1200")&&W.includes("taskset -c")&&W.includes("fetch-depth: 2"),
failure_preservation:cur.collect===old.collect&&W.includes("      - name: Preserve actual receipts, sources, objects, and failures\n        if: always()"),
strict_stage:cm.stage===om.stage,
strict_cli:S.includes('FLAGS=["-j1","-DautoImplicit=false","-DElab.async=false","-DwarningAsError=true"]')
};
for(const [name,ok]of Object.entries(guards))a("behavior_guard:"+name,ok);
return C;
}
