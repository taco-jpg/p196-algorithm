function independentControlReview(D,H) {
"use strict";
const checks=[], findings=[], eq=(a,b)=>canon(a)===canon(b);
function canon(v){return JSON.stringify(sort(v));}
function sort(v){if(Array.isArray(v))return v.map(sort);if(v&&typeof v==="object")return Object.fromEntries(Object.keys(v).sort().map(k=>[k,sort(v[k])]));return v;}
function ck(id,pass,detail){checks.push({id,pass:!!pass,...(detail===undefined?{}:{detail})});}
function file(p){if(typeof D.files[p]!=="string")throw Error("Required complete reviewer body absent: "+p);return D.files[p];}
function j(p){return JSON.parse(file(p));}
function pin(p){return H.textPin(file(p));}
function rows(tree){return tree.tree.filter(r=>r.type==="blob");}
function byPath(xs){return Object.fromEntries(xs.map(x=>[x.path,x]));}
function bodyIdentity(p,r){const x=pin(p);return x.bytes===r.bytes&&x.sha256===r.sha256&&x.git_blob_sha1===r.git_blob_sha1&&r.mode==="100644";}
function gitIdent(x,y){return !!x&&!!y&&x.sha===y.sha&&x.size===y.size&&x.mode===y.mode&&x.type===y.type;}
function safe(p){return typeof p==="string"&&p.length>0&&!p.startsWith("/")&&!p.includes("\\")&&!p.includes("\0")&&!p.split("/").some(x=>x===".."||x==="."||x==="");}
function gitTrees(fs){
 const root={dirs:{},files:{}};for(const r of fs){let n=root;const ps=r.path.split("/");for(const p of ps.slice(0,-1))n=n.dirs[p]??=( {dirs:{},files:{}} );n.files[ps.at(-1)]=r;}
 const result={};function go(n,path){const e=[];for(const [name,r] of Object.entries(n.files))e.push({name,key:name,mode:r.mode,sha:r.sha});
 for(const [name,d] of Object.entries(n.dirs)){const sha=go(d,path?path+"/"+name:name);e.push({name,key:name+"/",mode:"40000",sha});}
 e.sort((a,b)=>a.key<b.key?-1:a.key>b.key?1:0);const raw=[];for(const x of e){raw.push(...H.utf8(x.mode+" "+x.name+"\0"));for(let i=0;i<40;i+=2)raw.push(parseInt(x.sha.slice(i,i+2),16));}
 const sha=H.sha1(H.utf8("tree "+raw.length+"\0").concat(raw));result[path]=sha;return sha;}go(root,"");return result;
}
const T=byPath(rows(D.tree)),B=byPath(rows(D.baseline_tree)),R=D.records,
 pins=j("gate_pins.json"),oldPins=j("prior/first44/gate_pins.json"),prior=j("prior/first44/INDEPENDENT_CONTROL_REVIEW.json"),
 req=j("CONTROL_REVIEW_REQUIREMENTS.json"),pres=j("BASELINE_PRESERVATION.json"),body=j("BODY_BINDINGS.json"),manifest=j("SOURCE_MANIFEST.json"),
 c=file("run_gate.py"),oldc=file("prior/first44/run_gate.py"),w=file("WORKFLOW.yml"),oldw=file("prior/first44/WORKFLOW.yml");
const sameRows=(a,b)=>eq(a.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,size:x.size})),b.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.sha,size:x.size})));
ck("candidate exact commit and parent",D.candidate_git_commit.sha==="1276f642dbb14ec9684080e2fd750200241ef030"&&D.candidate_git_commit.tree.sha==="b56c6eedb1bf303b91137f9420e0c37e4e3a9af4"&&eq(D.candidate_git_commit.parents.map(x=>x.sha),["4f24ccfdc68c41219a787901a2d91388296e7646"]));
ck("baseline activated commit and genuine approval ancestry",D.baseline_git_commit.sha==="0a731158ca3370c2db282b5978f7f1cb9a018657"&&D.baseline_git_commit.tree.sha==="1c88067d5cd60c31546628de2857aad7842e24b4"&&eq(D.baseline_git_commit.parents.map(x=>x.sha),["a85c698cea9abaf3ec1b1ee7b2eb21cdf4f9a809"]));
ck("untruncated complete packet trees",D.tree.truncated===false&&D.baseline_tree.truncated===false&&D.tree.sha==="84d39c81997c2b5e5c1f788c4d91073d6c874c27"&&D.baseline_tree.sha==="e44f06f065e3c81db269ff49971b6bbcde3794e4");
ck("current1346 and baseline1299 files",Object.keys(T).length===1346&&Object.keys(B).length===1299&&Object.keys(R).length===1346);
const computed=gitTrees(Object.values(T)),oldComputed=gitTrees(Object.values(B));
ck("complete current Git tree reconstruction",computed[""]===D.tree.sha);
ck("complete original Git tree reconstruction",oldComputed[""]===D.baseline_tree.sha);
for(const r of D.tree.tree.filter(x=>x.type==="tree"))ck("current directory identity "+r.path,r.mode==="040000"&&computed[r.path]===r.sha);
for(const r of D.baseline_tree.tree.filter(x=>x.type==="tree"))ck("baseline directory identity "+r.path,r.mode==="040000"&&oldComputed[r.path]===r.sha);
for(const [p,r] of Object.entries(R)){
 ck("current leaf "+p,safe(p)&&T[p]?.sha===r.git_blob_sha1&&T[p]?.size===r.bytes&&T[p]?.mode===r.mode&&r.mode==="100644"&&/^[0-9a-f]{64}$/.test(r.sha256));
 ck("operative pin "+p,p==="gate_pins.json"?!Object.hasOwn(pins.files,p):pins.files[p]===r.sha256);
}
ck("total current bytes",Object.values(R).reduce((n,r)=>n+r.bytes,0)===76384326);
ck("exact all1345 pins and1344 immutable approvals",Object.keys(pins.files).length===1345&&eq(Object.keys(pins.files).sort(),Object.keys(T).filter(x=>x!=="gate_pins.json").sort()));
for(const [p,s] of Object.entries(D.files))ck("complete reviewer body "+p,bodyIdentity(p,R[p]));
ck("all65 changed and added bodies available",D.changed.length===65&&D.changed.every(p=>typeof D.files[p]==="string"));
const mods=Object.keys(T).filter(p=>B[p]&&!gitIdent(T[p],B[p])).sort(),adds=Object.keys(T).filter(p=>!B[p]).sort(),dels=Object.keys(B).filter(p=>!T[p]);
ck("bounded18 modifications47 additions no deletions versus clone",mods.length===18&&adds.length===47&&dels.length===0);
ck("metadata declares every modified path",eq(mods,j("METADATA_DELTA.json").changed_regular_paths.slice().sort()));
ck("all1299 preservation rows exact and unique",pres.rows.length===1299&&new Set(pres.rows.map(x=>x.original_path)).size===1299);
for(const r of pres.rows){
 const b=B[r.original_path],a=R[r.retained_path],expectedPath=mods.includes(r.original_path)?"prior/first44/"+r.original_path:r.original_path;
 ck("preserved original "+r.original_path,r.retained_path===expectedPath&&b?.sha===r.git_blob_sha1&&b?.size===r.bytes&&b?.mode===r.mode&&a?.git_blob_sha1===r.git_blob_sha1&&a?.sha256===r.sha256&&a?.bytes===r.bytes&&a?.mode===r.mode);
 ck("original SHA authority "+r.original_path,r.original_path==="gate_pins.json"?r.sha256===pin("prior/first44/gate_pins.json").sha256:oldPins.files[r.original_path]===r.sha256);
}
ck("original1281 unchanged plus18 archived",pres.unchanged_current_count===1281&&pres.overwritten_original_count===18&&pres.actual_packet_tree===D.baseline_tree.sha);
const oldImmutable=Object.fromEntries(Object.entries(oldPins.files).filter(([p])=>p!=="INDEPENDENT_CONTROL_REVIEW.json"));
ck("genuine prior1297 approval matches actual baseline pins",prior.schema===1&&prior.status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"&&eq(prior.approved_immutable_input_sha256,oldImmutable)&&Object.keys(oldImmutable).length===1297);
ck("prior approval exact genuine body",pin("prior/first44/INDEPENDENT_CONTROL_REVIEW.json").sha256==="ec86a3b21e53a119b396279a6d9a75f2ee711105ec071e73f34755025cf807a7"&&oldPins.control_review.sha256===pin("prior/first44/INDEPENDENT_CONTROL_REVIEW.json").sha256);
for(const [p,v] of Object.entries(prior.approved_code_sha256))ck("prior approved code "+p,oldPins.files[p]===v&&B[p].sha===(mods.includes(p)?R["prior/first44/"+p].git_blob_sha1:R[p].git_blob_sha1));
ck("current source and original43 subtrees byte-identical",computed.current_source===oldComputed.current_source&&computed.original43===oldComputed.original43&&computed.original43==="a8aab31ab5ccd7cdf7fd1557eab6271d021d792f");
function mapRows(label,xs,excluded){
 ck(label+" exact count and unique",xs.length===Object.keys(T).length-excluded.length&&new Set(xs.map(x=>x.path)).size===xs.length);
 ck(label+" exact domain",eq(xs.map(x=>x.path).sort(),Object.keys(T).filter(x=>!excluded.includes(x)).sort()));
 for(const r of xs)ck(label+" row "+r.path,eq(r,R[r.path]));
}
mapRows("author current body map",body.rows,body.excludes);
mapRows("author current source manifest",manifest.files,manifest.excludes);
ck("author snapshot exclusion conventions",eq(body.excludes,["BODY_BINDINGS.json","SOURCE_MANIFEST.json","gate_pins.json"])&&eq(manifest.excludes,["SOURCE_MANIFEST.json","gate_pins.json"]));
findings.push("BODY_BINDINGS and SOURCE_MANIFEST are immutable disabled-candidate snapshots. Their pending-control-review row describes this candidate; root finalization replaces only the operative review leaf and its gate_pins binding. These snapshot maps are not interpreted as post-finalization inventories by the controller. All other approved files remain immutable.");
function applyDelta(label,before,after,groups){
 let x=before;for(const [i,g] of groups.entries()){const n=x.split(g.before).length-1;ck(label+" forward occurrence "+i,n===g.count);x=x.split(g.before).join(g.after);}
 ck(label+" exact complete forward",x===after);
 x=after;for(const [i,g] of groups.slice().reverse().entries()){const n=x.split(g.after).length-1;ck(label+" inverse occurrence "+i,n===g.count);x=x.split(g.after).join(g.before);}
 ck(label+" exact complete inverse",x===before);
}
const cd=j("CONTROLLER_DELTA.json"),wd=j("WORKFLOW_DELTA.json"),pd=j("CONFIG_DELTA.json");
ck("one controller eight workflow five config groups",cd.groups.length===1&&wd.groups.length===8&&pd.groups.length===5);
applyDelta("controller",oldc,c,cd.groups);applyDelta("workflow",oldw,w,wd.groups);
ck("only controller BRANCH literal changes",cd.groups[0].before==="BRANCH = 'research/f86-eight18-tenth-correlated-native-20261225'"&&cd.groups[0].after==="BRANCH = 'research/f86-eight18-tenth-correlated-retry1-native-20261225'");
ck("every controller function unchanged",c.slice(c.indexOf("\ndef need("))===oldc.slice(oldc.indexOf("\ndef need(")));
let cf=JSON.parse(file("prior/first44/gate_pins.json")),ci=JSON.parse(file("gate_pins.json"));
for(const g of pd.groups){
 ck("config old leaf "+g.field,Object.hasOwn(cf,g.field)===g.before_present&&eq(cf[g.field],g.before));
 ck("config new leaf "+g.field,Object.hasOwn(ci,g.field)===g.after_present&&eq(ci[g.field],g.after));
 if(g.after_present)cf[g.field]=g.after;else delete cf[g.field];
 if(g.before_present)ci[g.field]=g.before;else delete ci[g.field];
}
cf.files=pins.files;ci.files=oldPins.files;
ck("config exact full forward bytes",JSON.stringify(cf,null,2)+"\n"===file("gate_pins.json"));
ck("config exact full inverse bytes",JSON.stringify(ci,null,2)+"\n"===file("prior/first44/gate_pins.json"));
ck("all other configuration fields exact",eq(Object.fromEntries(Object.entries(pins).filter(([k])=>k!=="files"&&!pd.groups.some(g=>g.field===k))),Object.fromEntries(Object.entries(oldPins).filter(([k])=>k!=="files"&&!pd.groups.some(g=>g.field===k)))));
const stage=c.slice(c.indexOf("        def stage("),c.indexOf('        need(len(record["targets"])'));
ck("native stage3921 exact",H.textPin(stage).bytes===3921&&H.textPin(stage).sha256==="cf701320973affb53622df91766874e6afdcfec3c8a74501eb03154af646cfa4");
const scope={accepted_inputs:44,new_modules:1,new_endpoints:1,native_stages:3},limits={memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200,cpus:1,stack_bytes:67108864};
ck("disabled exact44/1/1/3 scope",pins.enabled===false&&eq(pins.new_scope,scope)&&eq(req.approved_scope,scope));
ck("exact resource limits",eq(pins.limits,limits)&&eq(req.approved_limits,limits)&&eq(pins.limits,oldPins.limits)&&w.includes("timeout-minutes: 90"));
ck("schema and route literals align",pins.schema==="p196-r64-eight18-tenth-native-v1"&&c.includes("SCHEMA = '"+pins.schema+"'")&&w.includes("pins.get('schema')!='"+pins.schema+"'")&&pins.proposed_branch==="research/f86-eight18-tenth-correlated-retry1-native-20261225"&&w.includes("refs/heads/"+pins.proposed_branch)&&w.includes(pins.proposed_workflow));
ck("required operative review descriptor exactly2",eq(Object.keys(pins.control_review).sort(),["file","sha256"])&&pins.control_review.file==="INDEPENDENT_CONTROL_REVIEW.json"&&pins.control_review.sha256===pins.files["INDEPENDENT_CONTROL_REVIEW.json"]);
ck("pending receipt honestly unapproved",!j("INDEPENDENT_CONTROL_REVIEW.json").status.startsWith("PASS")&&pins.activation_blockers.length===2);
ck("required current control status",req.required_status==="PASS_EIGHT18_TENTH44_SOURCE_CONTROL_REVIEW_INACTIVE"&&c.includes(req.required_status));
ck("eight complete code pins",Object.keys(req.approved_code_sha256).length===8&&Object.entries(req.approved_code_sha256).every(([p,v])=>v===pins.files[p]&&v===R[p].sha256));
ck("operative workflow/handoff/closure descriptors",req.approved_workflow_sha256===pins.files["WORKFLOW.yml"]&&req.approved_input_handoff_sha256===pins.files["ACCEPTED44_HANDOFF.json"]&&eq(req.approved_operative_closure,pins.closure)&&pins.closure.sha256===pins.files["accepted_imports.json"]&&pins.closure.expected_import_count===44);
const claim=j("ACTUAL_NATIVE_CLAIM.json").task;
ck("genuine historical root64 fence1 snapshot",eq(claim,{taskId:"p196-r64-eight18-tenth-native-44-1-1",agentNumber:64,owner:"bowen",fence:1,status:"active",resultEventId:null,updatedAt:1798260112963,expiresAt:1798261012963})&&pins.native_task_fence===1&&eq(claim,req.current_task_snapshot));
ck("snapshot explicitly not live",req.current_task_snapshot_is_live_preflight===false&&j("READINESS.json").claim_snapshot_is_live===false);

const cache=j("CACHE_TRANSPORT_BINDING.json"),unit=j("cache_transport_review/INDEPENDENT_SOURCE_CACHE_REVIEW.json"),script=file("cache_transport/PROPOSED_PRESEED.py.txt");
const marker='          mkdir "$RUNNER_TEMP/r64-eight18-tenth-native-cache"\n          python3 - <<\'PY\'\n';
const start=w.indexOf(marker)+marker.length,end=w.indexOf("          PY\n",start);
const embedded=w.slice(start,end).split("\n").slice(0,-1).map(l=>l.startsWith("          ")?l.slice(10):l).join("\n")+"\n";
ck("cache exact reviewed3236-byte inline script",start>=marker.length&&embedded===script&&script===unit.complete_preseed_source&&pin("cache_transport/PROPOSED_PRESEED.py.txt").sha256==="aaf23d626100af993597e98d5c073408a420356eb5eb8cb19b9505f509fb6e34");
ck("genuine cache unit review exact and limited",unit.schema===1&&unit.status==="PASS_AUTHENTICATED_CACHE_TRANSPORT_UNIT_REVIEW_UNEXECUTED"&&unit.candidate.commit==="a76bd59ccb99dc546f8ffcd75d4392ff63b0a797"&&unit.approval_limits.unit_review_only===true&&unit.approval_limits.complete_R1_control_gate_approval===false&&unit.execution.controller===0&&unit.execution.helper===0);
ck("exact one cache insertion, remaining seven route records",eq(wd.groups.at(-1).before,unit.workflow_delta.before)&&eq(wd.groups.at(-1).after,unit.workflow_delta.after)&&wd.groups.slice(0,-1).every(g=>g.count===1&&g.after===g.before.replaceAll("f86-eight18-tenth-correlated-native","f86-eight18-tenth-correlated-retry1-native")));
ck("unchanged runtime, native call, preservation and projection workflow suffix",w.slice(w.indexOf("      - name: Restore the exact"))===oldw.slice(oldw.indexOf("      - name: Restore the exact")));
const checkAt=w.indexOf(' --check\n'),cacheAt=w.indexOf(marker),runtimeAt=w.indexOf("      - name: Restore the exact"),nativeAt=w.indexOf("      - name: Verify exactly one");
ck("ordered mandatory preflight then cache then runtime then native",checkAt>=0&&checkAt<cacheAt&&cacheAt<runtimeAt&&runtimeAt<nativeAt&&!w.slice(0,runtimeAt).includes("set +e"));
ck("exact first-push read-only workflow guards",w.includes("permissions:\n  contents: read\n  actions: read\n")&&w.includes("cancel-in-progress: false")&&w.includes("persist-credentials: false")&&w.includes("github.run_attempt == 1")&&w.includes("live.read_bytes()!=(packet/'WORKFLOW.yml').read_bytes()"));
ck("preseed has no acquisition or proof API",!/\b(?:subprocess|requests|urllib|socket|exec|eval|compile)\b/.test(script)&&script.includes("'new_provider_requests': 0")&&script.includes("'native_processes_started': 0"));
for(const [id,s] of Object.entries({
 exact_descriptor:"matches[0][1] != expected",full_byte_count:"len(raw) != expected['bytes']",source_sha:"hashlib.sha256(raw).hexdigest() != expected['sha256']",source_git:"git_identity(raw) != expected['git_blob']",regular_source:"source.is_symlink() or not source.is_file()",ancestor_links:"(packet / ancestor).is_symlink()",fresh_cache:"any(cache_root.iterdir())",exclusive_payload:"target.open('xb')",payload_readonly:"target.chmod(0o444)",full_readback:"actual != raw",readback_git:"git_identity(actual) != expected['git_blob']",historical_mode:"'original_source_mode': expected['original_mode']",explicit_transport:"'transport': 'authenticated_packet_copy'"}))ck("cache integration semantic guard "+id,script.includes(s));
const resolver=file("restore_imports.py");
ck("unchanged resolver cache-hit still checks exact provider",resolver.includes('target = self.cache / spec["sha256"]')&&resolver.includes('elif target.exists() or target.is_symlink():\n            self.check_file(target, spec)')&&resolver.includes('need(digest(path) == spec["sha256"], "provider SHA256 mismatch")')&&resolver.includes('need(path.stat().st_size == spec["bytes"], "provider size mismatch")')&&resolver.includes('need(h.hexdigest() == spec["git_blob"], "original Git blob mismatch")'));
ck("cache-hit errors never turn into network fallback",resolver.includes('except urllib.error.HTTPError as error:\n            raise RestoreError')&&resolver.includes('intake.update({"status": "failed"')&&resolver.includes("        raise\n    finally:"));
ck("cache descriptor preserved and later availability unknown",cache.original_source_mode===null&&cache.workflow_script_adaptations.length===0&&cache.manifest_descriptors_unchanged===true&&Object.values(cache.later_provider_availability).every(x=>x==="UNKNOWN")&&unit.approval_limits.later_provider_availability==="UNKNOWN");
ck("bootstrap cache receipt preserved and projected after ZIP seal",w.includes("exec > \"$RUNNER_TEMP/r64-eight18-tenth-bootstrap.log\" 2>&1")&&w.includes('"r64-eight18-tenth-bootstrap.log":None')&&w.indexOf("with zipfile.ZipFile(out,'w'")<w.indexOf("Read-only byte projection after")&&w.includes("'native_acceptance_claimed':False"));
ck("native old proof count stays0",c.includes('"old_source_compilations": 0, "old_replays": 0')&&!c.includes("original.main(")&&c.includes("original.validate_original_authority(prior, prior_pins, helper, restore)"));
ck("restored/mode/runtime errors propagate overall failed",c.includes('if result["restored_objects"]["status"] != "passed":\n            result["status"] = "failed"')&&c.includes('if result["mode_failures"]:\n            result["status"] = "failed"')&&c.includes('if result["runtime"]["status"] != "passed":\n                result["status"] = "failed"')&&c.includes('need(result["status"] == "passed", "Frozen source/object/link/mode/runtime identity changed")'));
ck("full restored inventory failures raise",resolver.includes('need(found == snapshot, "immutable import snapshot changed")')&&resolver.includes('need(key in snapshot and file.stat().st_mode & 0o222 == 0')&&resolver.includes('need(rel_dir in allowed_dirs and not p.is_symlink()'));
ck("full runtime5151 integrity and unchanged original12 symlink fields",file("runtime_helpers.py").includes('len(paths) == 5151')&&file("runtime_helpers.py").includes('{"file": 4672, "directory": 461, "symlink": 12}')&&file("runtime_helpers.py").includes('row.update(source_target=wanted["source_target"], target=os.readlink(path))')&&eq(pins.runtime,oldPins.runtime));
ck("runtime manifest original identity exact",R["runtime_manifest.json"].sha256==="7154b71e041de76d279a6c899c8d9114d44f21c5232816535e91bec44c7750c9"&&T["runtime_manifest.json"].sha===B["runtime_manifest.json"].sha);
ck("fixed process resource implementation",file("runtime_helpers.py").includes("resource.setrlimit(resource.RLIMIT_AS, (MEMORY_BYTES,) * 2)")&&file("runtime_helpers.py").includes("resource.setrlimit(resource.RLIMIT_CPU, (WALL_SECONDS,) * 2)")&&file("runtime_helpers.py").includes("os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})")&&file("runtime_helpers.py").includes("resource.setrlimit(resource.RLIMIT_STACK, (STACK_BYTES,) * 2)")&&stage.includes("proc.wait(timeout=WALL_SECONDS)"));
ck("same-object three stages and forbidden axiom rejection",stage.includes('stage(target, "compile"')&&stage.includes('stage(target, "official_replay"')&&stage.includes('stage(target, "imported_audit"')&&stage.includes('need(digest(obj) == same_hash, "Same-object replay identity changed")')&&stage.includes('need(digest(obj) == same_hash, "Same-object imported audit identity changed")')&&file("runtime_helpers.py").includes('if set(axioms) - ALLOWED_AXIOMS:')&&file("runtime_helpers.py").includes('ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}'));
const accepted=j("accepted_imports.json"),old43=j("original43/accepted_imports.json"),historical=j("current_source/authority/ACCEPTED_INPUTS43.json"),component=j("EIGHT18_ACCEPTED_COMPONENT.json"),admission=j("eight18_admission/ROOT_ACCEPTANCE.json"),custody=j("eight18_admission/OUTCOME.json"),handoff=j("ACCEPTED44_HANDOFF.json"),run=j("eight18_original/r64-eight18-native/evidence/run.json");
ck("all44 accepted input manifest exact prior activated bytes",T["accepted_imports.json"].sha===B["accepted_imports.json"].sha&&accepted.imports.length===44&&accepted.records.length===0&&accepted.pending_roots.length===0&&accepted.pending_producers.length===0&&accepted.context_conflicts.length===0);
ck("43 old records exact plus genuine18 single row",old43.imports.length===43&&eq(accepted.imports,old43.imports.concat([component.row]))&&eq(accepted.providers,old43.providers)&&eq(historical.imports,old43.imports)&&eq(historical.providers,old43.providers));
for(let i=0;i<43;i++)ck("original43 complete source-object-mode-trace-key row "+i,eq(accepted.imports[i],old43.imports[i]));
const selected=accepted.imports.filter(x=>x.module==="P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineNext");
ck("cache source exact /imports42 descriptor",selected.length===1&&accepted.imports.indexOf(selected[0])===42&&eq(selected[0].source,unit.selected_original_descriptor)&&eq(selected[0].source,cache.exact_original_source_descriptor)&&selected[0].source.original_mode===null);
ck("retained cache source complete identity",bodyIdentity(cache.retained_source.file,{...cache.retained_source,path:cache.retained_source.file})&&pin(cache.retained_source.file).git_blob_sha1===selected[0].source.git_blob&&pin(cache.retained_source.file).sha256===selected[0].source.sha256&&pin(cache.retained_source.file).bytes===selected[0].source.bytes);
ck("genuine18 admission exact positive authority",pin("eight18_admission/ROOT_ACCEPTANCE.json").sha256==="30067df0455ad3284d5df0771c4d9c184ce9cc991adea5f3af5b81c84e247954"&&admission.schema===1&&admission.status==="ACCEPTED_ORIGINAL_NATIVE_THEOREM"&&admission.root_checks.check_count===33&&admission.root_checks.failed.length===0&&admission.root_checks.checks.every(x=>x.pass===true));
ck("correct original18 independent custody",admission.independent_custody.commit==="b3d7057aaddc200b66a3c6e5ee5824640ff9df38"&&admission.independent_custody.outcome.sha256===pin("eight18_admission/OUTCOME.json").sha256&&custody.status==="PASS_EIGHT18_COMPLETE_ORIGINAL_CUSTODY"&&custody.verification.all_pass===true&&custody.verification.checks===10120);
ck("historical acceptance qualifications unstrengthened",admission.authority_preservation.physical_import_roots_and_runtime_rehashed_now===false&&admission.authority_preservation.Eight49_original_source_mode===null&&admission.authority_preservation.unknown_original_compiler_binary_sha256===null&&admission.authority_preservation.unknown_original_full_std_inventory===null);
ck("genuine same object/input18 record",eq(component.row.original_acceptance.root_acceptance,admission)&&component.row.object.git_blob==="64535552f784bcaa02bab727b9fbb90aeb344a53"&&component.row.object.sha256==="2ccac2caa70194fe8229f9dec0eb4431c165759d9cd925aecc268f395ac446e3"&&component.row.trace===null&&component.row.canonical_replay_key===null&&component.row.source.original_mode===420&&component.row.object.original_mode===420);
ck("original18 stages not rerun, original receipt exact",run.status==="passed"&&run.source_commit==="21598f8ea77ab253b94ebc6cbda191037057faeb"&&run.accepted_import_count===43&&run.native_processes_started===3&&run.old_source_compilations===0&&run.old_replays===0&&eq(run.stages,admission.original.native_stages)&&eq(run.targets,admission.original.targets));
for(const s of run.stages)ck("accepted18 historical stage preservation "+s.stage,s.returncode===0&&s.postcheck.status==="passed"&&s.postcheck.accepted_import_count===43&&s.postcheck.runtime.actual_entries===5151&&s.postcheck.runtime.status==="passed");
const graph=Object.fromEntries(accepted.imports.map(r=>[r.module,r.imports])),target=pins.targets[0],closure=j("EXACT_SOURCE_CLOSURE.json"),g={...graph,[target.module]:target.source_imports},active=new Set(),seen=new Set();let graphPass=true;
function visit(n){if(n==="Std")return;if(!g[n]||active.has(n)){graphPass=false;return;}if(seen.has(n))return;active.add(n);for(const d of g[n])visit(d);active.delete(n);seen.add(n);}
visit(target.module);
ck("complete45 nodes81project5Std graph",pins.targets.length===1&&Object.keys(g).length===45&&graphPass&&seen.size===45&&Object.values(g).flat().filter(x=>x.startsWith("P196.")).length===81&&Object.values(g).flat().filter(x=>x==="Std").length===5&&eq(closure.graph,g)&&eq(closure.accepted_graph,graph));
ck("no new source pending dependency",closure.pending_inputs===0&&eq(target.source_imports,["P196.Actual196NongrowthAdjacency.OuterElevenTenEightFourNineEighteen"])&&eq(accepted.accepted_roots,target.source_imports));
const sr=j("current_source/INDEPENDENT_SOURCE_REVIEW.json"),pb=j("current_source/FULL_PUBLIC_TYPES.json"),ep=j("ENDPOINTS.json").endpoints[0],
source=file(target.source_file),audit=file(target.audit_file),declaration="theorem "+target.endpoints[0].split(".").at(-1),literal=source.split(declaration)[1].split(" := by")[0].replace(/^\n+/,""),auditLiteral=audit.split("\nexample")[1].split(" :=")[0].replace(/^\n+/,"");
ck("genuine source review actual schema unchanged",sr.schema===1&&sr.status==="PASS_UNCOMPILED"&&sr.candidate_commit==="ca99c1896aedfe1ea893bbfc80fab73f24048517"&&sr.verification.checks===726&&sr.verification.failed.length===0&&sr.whole_body_reads.complete_bodies===87&&sr.limitations.compiled===false&&sr.limitations.replayed===false);
ck("full target source and audit identities unchanged",pin(target.source_file).sha256===sr.source.sha256&&pin(target.source_file).bytes===sr.source.bytes&&pin(target.audit_file).sha256===sr.audit.sha256&&pin(target.audit_file).bytes===sr.audit.bytes&&source===file("current_source/draft/OuterElevenTenEightEighteenTenthSupport.lean.txt")&&audit===file("current_source/draft/FullTypeAudit.lean.txt"));
ck("complete original17/14 type, five implications and33 literal tuples",literal===sr.complete_source_type&&literal===pb.full_type&&literal===ep.literal_type&&auditLiteral===sr.complete_literal_audit_type&&auditLiteral===pb.literal_expanded_audit_type&&auditLiteral===ep.audit_literal_type&&sr.scope.original_binders===17&&sr.scope.original_premises===14&&sr.scope.branch_conditions_as_implications===5&&(auditLiteral.match(/\(\d+,\s*\d+,\s*\d+,\s*\d+\)/g)||[]).length===33);
const telescope=literal.split(" :\n")[0],binders=Array.from(telescope.matchAll(/\((\w+)\s*:/g),m=>m[1]);
ck("literal telescope17 binders14 hypotheses",binders.length===17&&binders.filter(x=>x.startsWith("h")).length===14&&pb.public_telescope===telescope);
ck("exact one endpoint audit and no changed imports",audit.startsWith("import "+target.module+"\n")&&source.startsWith("import "+target.source_imports[0]+"\n")&&(audit.match(/^#print axioms /gm)||[]).length===1&&audit.includes("#print axioms "+target.endpoints[0]));
const sb=j("current_source/INDEPENDENT_BODY_BINDINGS.json");
ck("complete87 source-provenance rows",sb.files.length===87&&sb.candidate===sr.candidate_commit&&new Set(sb.files.map(x=>x.path)).size===87);
for(const r of sb.files){const p="current_source/"+r.path;ck("source review body authority "+r.path,r.passed===true&&r.mode===r.actual_mode&&r.mode==="100644"&&r.actual_git===r.git_blob_sha1&&r.actual_size===r.bytes&&r.git_blob_sha1===R[p]?.git_blob_sha1&&r.sha256===R[p]?.sha256&&r.bytes===R[p]?.bytes);}
const fail=j("prior/first_failure/ORIGINAL_FAILURE_CAPTURE.json"),fr=j("prior/first_failure/original_projected/r64-eight18-tenth-native/evidence/run.json");
ck("actual first44 restoration failure retained",fail.run_id===51902585021&&fail.job_id===160469260665&&fail.head==="0a731158ca3370c2db282b5978f7f1cb9a018657"&&fail.native_processes_started===0&&fr.status==="failed"&&fr.stages.length===0&&fr.targets.length===0&&fr.native_processes_started===0&&fr.failure==="GitHub read failed with HTTP 404");
ck("original endpoints once and wholeZIP custody honestly incomplete",fail.original_job_log_endpoint.attempts===1&&fail.original_artifact_endpoint.attempts===1&&fail.original_zip_custody_complete===false&&unit.original_failure.original_whole_zip_custody_complete===false);
const pv=j("PRESERVED_PROVENANCE.json");ck("exact22 prior proposal-review-failure bodies",pv.rows.length===22&&pv.original_failure_file_count===10&&pv.original_whole_zip_custody_claimed===false);
for(const r of pv.rows)ck("preserved authority exact body "+r.path,bodyIdentity(r.path,r)&&r.sha256===R[r.path].sha256);
for(const [prefix,key] of [["prior/first_failure/","failure_tree"],["cache_transport/","cache_proposal_tree"],["cache_transport_review/","cache_review_tree"]]){
 const tr=D[key];ck("original authority tree not truncated "+key,tr.truncated===false);
 for(const r of tr.tree.filter(x=>x.type==="blob"))ck("genuine original tree copy "+prefix+r.path,T[prefix+r.path]?.sha===r.sha&&T[prefix+r.path]?.mode===r.mode&&T[prefix+r.path]?.size===r.size);
}
const prt=D.prior_review_tree.tree.find(x=>x.path==="INDEPENDENT_CONTROL_REVIEW.json");ck("genuine original root controls tree binding",prt.sha===R["prior/first44/INDEPENDENT_CONTROL_REVIEW.json"].git_blob_sha1&&prt.size===203796);
function shallow(oldTree,newTree,allowedChanges,allowedAdds){
 ck("shallow trees complete "+newTree.sha,oldTree.truncated===false&&newTree.truncated===false);
 const before=byPath(oldTree.tree),after=byPath(newTree.tree),added=Object.keys(after).filter(p=>!before[p]),removed=Object.keys(before).filter(p=>!after[p]),changed=Object.keys(after).filter(p=>before[p]&&!gitIdent(before[p],after[p]));
 ck("shallow exact declared delta "+newTree.sha,eq(added.sort(),allowedAdds.slice().sort())&&removed.length===0&&eq(changed.sort(),allowedChanges.slice().sort()));
}
shallow(D.parent_root,D.candidate_root,["research"],[]);
shallow(D.parent_research,D.candidate_research,["checkpoints"],[]);
shallow(D.parent_checkpoints,D.candidate_checkpoints,[],["f86-eight18-tenth-correlated-retry1-native-20261225"]);
ck("candidate subtree connected to actual current commit",D.candidate_root.tree.find(x=>x.path==="research").sha===D.candidate_research.sha&&D.candidate_research.tree.find(x=>x.path==="checkpoints").sha===D.candidate_checkpoints.sha&&D.candidate_checkpoints.tree.find(x=>x.path==="f86-eight18-tenth-correlated-retry1-native-20261225").sha===D.tree.sha);
ck("baseline subtree connected to actual baseline commit",D.baseline_root.tree.find(x=>x.path==="research").sha===D.baseline_research.sha&&D.baseline_research.tree.find(x=>x.path==="checkpoints").sha===D.baseline_checkpoints.sha&&D.baseline_checkpoints.tree.find(x=>x.path==="f86-eight18-tenth-correlated-native-20261225").sha===D.baseline_tree.sha);
ck("no private transfer file read or reviewed",Object.keys(D.files).every(p=>!p.includes("TRANSFER_PRIVATE")));
findings.push("All source/object/provider/runtime records and historical null/mode fields remain byte-identical to the genuine approved activated baseline. The current source-cache transport does not add an accepted input or proof stage.");
findings.push("The exact full controller and workflow were read. The unchanged resolver and hydrator were read completely; all active runtime-helper functions were read with complete retained body identity. Archived validator implementations are reused by exact genuine baseline approval and actual tree identity; no project code was invoked.");
findings.push("The original first44 capture supplies zero native stages and HTTP404 only. Complete first44 outer/inner ZIP custody was not performed by this review and remains pending. Later provider availability is UNKNOWN.");
return {schema:1,status:checks.every(x=>x.pass)?"PASS_INDEPENDENT_DATA_AND_CONTROL_CHECKS":"FAIL_INDEPENDENT_DATA_AND_CONTROL_CHECKS",check_count:checks.length,failed:checks.filter(x=>!x.pass),checks,findings,
summary:{current_files:1346,complete_current_bodies:Object.keys(D.files).length,changed_and_added_whole_bodies:65,baseline_files:1299,baseline_unchanged_paths:1281,archived_overwritten_originals:18,relative_clone_modifications:18,relative_clone_additions:47,immutable_approvals:1344,code_hashes:8,controller_groups:1,workflow_groups:8,config_groups:5,source_bodies:87,accepted_inputs:44,native_stages:3,source_binders:17,source_premises:14,source_quadruples:33,native_body:H.textPin(stage),current_packet_tree:computed[""],baseline_packet_tree:oldComputed[""]}};
}

