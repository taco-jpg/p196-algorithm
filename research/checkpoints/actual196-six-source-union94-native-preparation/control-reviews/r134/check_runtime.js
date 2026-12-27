function reviewSixRuntime(I,H){
 const F=I.files,A=I.author,S=I.metadata,X=I.supplement;
 const checks=[],c=(name,ok)=>checks.push({name,passed:!!ok});
 const stable=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(stable).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+stable(x[k])).join(",")+"}";
 const eq=(a,b)=>stable(a)===stable(b), J=n=>JSON.parse(F[n]), pin=t=>H(t), pin3=p=>({bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob});
 const blocks=s=>{const m=[...s.matchAll(/^(?:def|class) ([A-Za-z_]\w*)\b[^\n]*\n/gm)];return m.map((x,i)=>({name:x[1],body:s.slice(x.index,i+1<m.length?m[i+1].index:s.length)}));};
 const method=(s,name)=>{const i=s.indexOf("    def "+name+"(");if(i<0)return null;const j=s.indexOf("\n    def ",i+1);return s.slice(i,j<0?s.length:j);};
 const prefix="research/checkpoints/actual196-six-source-union94-native-preparation",core="7638d53c5a6e78b7289f4de9c327a153460c7b49";
 const C=F["prepare_six_union94_gate.py"],W=F["research-serotine95-six-source-union94.yml.txt"],reader=F["git_origin_cache.py"];
 const scope=J("scope.json"),base=J("PROVIDER_UNION.json"),union=J("PROVIDER_UNION94.json"),project=J("PROJECT_CLOSURE.json"),contract=JSON.parse(I.bound.contract);
 const actualLeaves=new Map(S.core_tree.tree.filter(e=>e.type==="blob").map(e=>[e.path,e]));
 const manifest=J("CURRENT_CORE_FILE_MANIFEST.json");
 c("actual core metadata and DATA sole parent",S.core.sha===core&&S.core.tree.sha==="0079a9954cd3316d6e90152c22ab8a802a6b675d"&&eq(S.core.parents.map(p=>p.sha),["c83babb9eefec1f03a8a3caf4dec8e41efc1d191"]));
 let tree=S.core.tree.sha;for(const p of S.core_path){c("current tree path "+p.path,p.parent_tree_sha===tree&&p.type==="tree"&&p.mode==="040000");tree=p.sha;}
 c("current complete subtree",tree===S.core_tree.sha&&S.core_tree.sha==="f9736ba4b5504f796313835fda8e4755364f5390"&&S.core_tree.truncated===false);
 c("159 complete active text versions",manifest.files.length===158&&Object.keys(F).length===159);
 for(const f of [...manifest.files,{path:"CURRENT_CORE_FILE_MANIFEST.json",...pin(F["CURRENT_CORE_FILE_MANIFEST.json"])}]){
   const leaf=actualLeaves.get(f.path);
   c("complete current text "+f.path,typeof F[f.path]==="string"&&eq(pin(F[f.path]),pin3(f))&&leaf?.sha===f.git_blob&&leaf?.size===f.bytes&&leaf?.mode==="100644");
 }
 c("DATA core exact research-only delta",S.data_core_delta.length===238&&S.data_core_delta.filter(d=>d.status==="added").length===235&&S.data_core_delta.filter(d=>d.status==="modified").length===3&&S.data_core_delta.every(d=>d.path.startsWith(prefix+"/")));
 c("actual documentary chain",eq(S.binding.parents.map(p=>p.sha),[core])&&S.binding.sha==="144c1036de7490cfe87b648e10abdcf085617d5f"&&eq(S.final.parents.map(p=>p.sha),[S.binding.sha])&&S.final.sha==="7d4f08b5c7b971b15023f941f11cfb2c5b1c70fe");
 c("binding exact seven adds two modifications",S.core_binding_delta.length===9&&S.core_binding_delta.filter(d=>d.status==="added").length===7&&eq(S.core_binding_delta.filter(d=>d.status==="modified").map(d=>d.path).sort(),[prefix+"/CONTROL_REVIEW_CONTRACT.json",prefix+"/READINESS.json"].sort()));
 c("final receipt-only delta",S.binding_final_delta.length===1&&S.binding_final_delta[0].status==="added"&&S.binding_final_delta[0].path===prefix+"/runtime_assembly/PUBLICATION_READBACK.json"&&pin(I.bound.receipt).git_blob===S.binding_final_delta[0].after.sha);
 const oldContract=J("CONTROL_REVIEW_CONTRACT.json"),readiness=JSON.parse(I.bound.readiness),oldReadiness=J("READINESS.json");
 c("four documentary values only",eq({...contract,reviewed_commit:null,source_identity_binding_pending:true},oldContract)&&eq({...readiness,source_commit:null,source_identity_binding_pending:true},oldReadiness)&&contract.reviewed_commit===core&&readiness.source_commit===core&&!contract.source_identity_binding_pending&&!readiness.source_identity_binding_pending);
 c("actual bound contract pin",eq(pin(I.bound.contract),{bytes:11472,git_blob:"7fec002ad07e8f5a202d193056a2b6d8f7eda468",sha256:"6b3a0c8a10fa68cdde19fc5535cbcf16263436c3c3f5ccbf5b5e52a79aabbe3b"}));
 c("inactive scope and future controls",scope.status==="PREPARED_INACTIVE"&&["source_commit","activation_base","root_control_review","independent_control_review"].every(k=>scope[k]===null)&&readiness.activation_base===null&&readiness.current_root_control===null&&readiness.current_independent_control===null&&!readiness.extra3_runtime_restoration_performed);
 c("fixed six full endpoints and eighteen stages",scope.new_module_count===6&&scope.new_endpoint_count===6&&scope.new_native_stages===18&&scope.old_module_count===94&&scope.provider_union_count===94&&scope.targets.length===6&&scope.targets.every(t=>t.endpoints.length===1));
 c("fixed target descriptor",H(stable(scope.targets)).sha256==="4331002752342728f539b59e2433c46ceeee621ad7f231afb30ae392c15399bc"&&contract.target_descriptor_sha256===H(stable(scope.targets)).sha256);
 c("24 current role names",Object.keys(contract.roles).length===24&&eq(Object.keys(contract.roles).sort(),Object.keys(oldContract.roles).sort()));
 for(const [role,p]of Object.entries(contract.roles)){const name=p.path.slice(prefix.length+1),leaf=actualLeaves.get(name);c("actual current control role "+role,p.path.startsWith(prefix+"/")&&eq(H(F[name]),pin3(p))&&leaf?.sha===p.git_blob&&leaf?.size===p.bytes&&leaf?.mode==="100644");}
 const delta=J("CONTROL_DELTA.json"),fb=J("FUNCTION_BINDINGS.json");
 let cc=A.assembly.baseline.controller,ww=A.assembly.baseline.workflow;
 for(const fr of delta.frames){let s=fr.file.endsWith(".py")?cc:ww;c("unique forward frame "+fr.id,s.split(fr.before).length===2);s=s.replace(fr.before,fr.after);if(fr.file.endsWith(".py"))cc=s;else ww=s;}
 c("whole current controller and workflow reconstruction",cc===C&&ww===W&&delta.frames.length===22);
 for(const fr of [...delta.frames].reverse()){let s=fr.file.endsWith(".py")?cc:ww;c("unique inverse frame "+fr.id,s.split(fr.after).length===2);s=s.replace(fr.after,fr.before);if(fr.file.endsWith(".py"))cc=s;else ww=s;}
 c("whole historical controller and workflow inverse",cc===A.assembly.baseline.controller&&ww===A.assembly.baseline.workflow);
 const cb=blocks(C),bb=blocks(A.assembly.baseline.controller),changed=cb.filter(b=>bb.find(x=>x.name===b.name)?.body!==b.body).map(x=>x.name);
 c("only five named controller blocks changed",eq(changed,["load_scope","bind_control_review","preflight","prepare","NativeGate"])&&cb.length===28&&eq(cb.map(x=>x.name),bb.map(x=>x.name))&&eq(changed,fb.changed_controller_callables));
 for(const b of cb){const old=bb.find(x=>x.name===b.name),row=fb.callables.find(x=>x.name===b.name);c("whole callable binding "+b.name,eq(H(b.body),row.after)&&eq(H(old.body),row.before)&&(changed.includes(b.name)||old.body===b.body));}
 c("official strict stage body literal",method(C,"stage")!==null&&method(C,"stage")===method(A.assembly.baseline.controller,"stage"));
 c("fixed resources flags and official suppliers",["FLAGS","CAP","BUDGET","VERIFIER_SHA","PROVIDER_SHA","CLOSURE_SHA","BRANCH"].every(k=>{const re=new RegExp("^"+k+"=.*$","m");return C.match(re)?.[0]===A.assembly.baseline.controller.match(re)?.[0];})&&C.includes('"-DwarningAsError=true"')&&C.includes("CAP=8*1024**3")&&C.includes("BUDGET=1200"));
 for(const name of ["restore_original_members.py","restore_union91.py","original_provider.py","PROVIDER_UNION.json"])c("literal inherited program or base "+name,F[name]===A.assembly.baseline.support[name]);
 c("received installer exact ready authority",F["restore_received_git3.py"]===X.received.installer&&eq(H(F["restore_received_git3.py"]),pin3(A.assembly.extra3_authority.restorer)));
 c("ready plan exact authority",F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]===X.received.plan&&eq(H(F["EXTRA_PROVIDER_RESTORATION_PLAN.json"]),pin3(A.assembly.extra3_authority.plan)));
 c("unchanged complete91 prefix and exact received3 order",base.provider_count===91&&union.provider_count===94&&union.providers.length===94&&eq(union.providers.slice(0,91),base.providers)&&eq(union.order.slice(0,91),base.order)&&eq(union.order.slice(91),JSON.parse(X.received.plan).providers.map(p=>p.module)));
 c("exact seven-field project old projection",eq(project.old_modules,union.providers.map(p=>Object.fromEntries(["module","imports","source","object","restoration","accepted_key","acceptance_kind"].map(k=>[k,p[k]])))));
 c("complete100 topological nodes",project.project_order.length===100&&new Set(project.project_order).size===100&&eq(project.project_order,[...union.order,...scope.targets.map(t=>t.module)])&&project.unselected_dependencies.length===0);
 const seen=new Set();let dag=true;for(const row of [...project.old_modules,...project.new_modules]){const deps=row.imports.filter(s=>s.startsWith("P196."));dag=dag&&deps.every(d=>seen.has(d))&&eq(project.project_edges[row.module],deps);seen.add(row.module);}
 c("all P196 dependency edges earlier with only external Std",dag&&seen.size===100&&[...project.old_modules,...project.new_modules].every(r=>r.imports.every(x=>x.startsWith("P196.")||x==="Std")));
 const ip=JSON.parse(C.match(/INPUT_PINS=(\{[\s\S]*?\n\})\nCONTROL_PATHS/)[1]);
 for(const [name,p]of Object.entries(ip))c("actual embedded input pin "+name,Object.entries(p).every(([k,v])=>H(F[name])[k]===v));
 const beforeProject=JSON.parse(X.prepared_project),afterProject=project;
 c("prepublication only project Std edge repair",eq({...beforeProject,project_edges:afterProject.project_edges},afterProject)&&Object.keys(beforeProject.project_edges).filter(k=>!eq(beforeProject.project_edges[k],afterProject.project_edges[k])).length===3&&Object.entries(beforeProject.project_edges).every(([k,v])=>eq(afterProject.project_edges[k],v.filter(x=>x.startsWith("P196.")))));
 c("prepared controller inverse only project input pin",C.split(X.prepared_frame.after).length===2&&C.replace(X.prepared_frame.after,X.prepared_frame.before)===X.prepared_controller);
 const CM=J("GIT_ORIGIN_CACHE_MANIFEST.json"),CB=J("ORIGIN_CACHE_BINDING.json");
 c("exact current180 thirty-origin seventeen-opaque inventory",CM.entries.length===180&&Object.keys(CM.original_api_commits).length===30&&CM.entries.filter(e=>e.content_kind==="opaque_binary").length===17&&CM.scope.addresses===180&&CM.scope.original_commits===30&&CM.scope.opaque_binary_entries===17);
 c("actual DATA cache subtree retained",CB.snapshot_commit==="c83babb9eefec1f03a8a3caf4dec8e41efc1d191"&&CB.snapshot_cache_tree==="fad68916deb58889ff5a948b56d9fe8fc041f2f7"&&S.core_tree.tree.find(e=>e.path==="origin-cache")?.sha===CB.snapshot_cache_tree&&CM.entries.every(e=>e.cache_path.startsWith(prefix+"/origin-cache/")));
 const addresses=new Set(),paths=new Set();
 for(const e of CM.entries){
   const addr=e.original_commit+"\n"+e.original_path,segments=e.original_path.split("/");let t=CM.original_api_commits[e.original_commit]?.tree.sha,ok=t===e.original_root_tree&&segments.length===e.original_path_chain.length&&!addresses.has(addr)&&!paths.has(e.cache_path);
   e.original_path_chain.forEach((q,i)=>{ok=ok&&q.parent_tree_sha===t&&q.path===segments[i]&&q.type===(i===segments.length-1?"blob":"tree")&&q.mode===(i===segments.length-1?"100644":"040000");t=q.sha;});
   const leaf=actualLeaves.get(e.cache_path.slice(prefix.length+1)),last=e.original_path_chain.at(-1);
   ok=ok&&e.cache_path===prefix+"/origin-cache/"+e.original_commit+"/"+e.original_path&&last.sha===e.expected.git_blob_sha1&&last.size===e.expected.bytes&&leaf?.sha===last.sha&&leaf?.size===last.size&&leaf?.mode==="100644"&&["path","mode","type","sha","size"].every(k=>e.original_leaf[k]===last[k]);
   c("actual cache authority and leaf "+addr,ok);addresses.add(addr);paths.add(e.cache_path);
 }
 c("153 inherited cache addresses and identities exact",CM.entries.slice(0,153).every((e,i)=>eq({...e,cache_path:A.proof.baseline_cache.entries[i].cache_path},A.proof.baseline_cache.entries[i])));
 const extraAddresses=[...scope.targets.slice(0,1).flatMap(t=>[[t.source_origin_commit,t.source_origin_path],[t.original_source_review.commit,t.original_source_review.path]]),...A.proof.new3_readbacks.map(x=>[x.commit,x.path])];
 c("exact27 additional addresses only",extraAddresses.length===27&&eq(CM.entries.slice(153).map(e=>e.original_commit+"\n"+e.original_path).sort(),extraAddresses.map(x=>x.join("\n")).sort()));
 for(const r of A.proof.new3_readbacks){const e=CM.entries.find(e=>e.original_commit===r.commit&&e.original_path===r.path);c("received text or opaque leaf pin "+r.path,!!e&&e.expected.bytes===r.bytes&&e.expected.sha256===r.sha256&&e.expected.git_blob_sha1===r.git_blob&&(r.kind==="opaque_binary"?!Object.hasOwn(r,"text"):eq(H(r.text),pin3(r))));}
 c("new3 opaque bodies absent",A.proof.new3_readbacks.length===25&&A.proof.new3_readbacks.filter(r=>r.kind==="opaque_binary").length===3&&A.proof.new3_readbacks.filter(r=>typeof r.text==="string").length===22);
 for(const [sha,record]of Object.entries(S.new_origin_metadata))c("fresh original API metadata "+sha,eq(CM.original_api_commits[sha],record));
 const grafts=J("ORIGINAL_GIT_BINDINGS.json").grafts;c("exact111 legacy graft rows",grafts.length===111);
 for(const g of grafts){const leaf=actualLeaves.get(g.path);c("actual legacy graft "+g.path,leaf?.sha===g.git_blob&&leaf?.size===g.bytes&&leaf?.mode==="100644");}
 let rr=A.proof.baseline_reader;for(const fr of A.assembly.reader_frames){c("reader unique frame "+fr.id,rr.split(fr.before).length===2);rr=rr.replace(fr.before,fr.after);}c("whole reader reconstruction",rr===reader);
 for(const fr of [...A.assembly.reader_frames].reverse()){c("reader inverse frame "+fr.id,rr.split(fr.after).length===2);rr=rr.replace(fr.after,fr.before);}c("whole original reader inverse",rr===A.proof.baseline_reader&&H(rr).git_blob==="b777295cdd4c4cd557cb09f554e595f841386ef2");
 const rb=blocks(rr),ra=blocks(reader);c("reader only changed class guard plus globals",eq(ra.filter(r=>r.body!==rb.find(o=>o.name===r.name)?.body).map(x=>x.name),["ApiOriginCache"])&&A.assembly.reader_frames.length===3);
 c("reader exact derived preparation prefix guard",reader.includes('str(relative(origin["path"])).startswith(CACHE_PREFIX.rsplit("/", 1)[0] + "/")')&&reader.includes('CACHE_PREFIX = "'+prefix+'/origin-cache"')&&reader.includes("ADDRESS_COUNT, ORIGIN_COUNT, OPAQUE_COUNT = 180, 30, 17"));
 function pathGuard(p){return typeof p==="string"&&p.length>0&&!/[\0\\:\n\r]/.test(p)&&!p.startsWith("/")&&p.split("/").every(s=>s!==""&&s!=="."&&s!==".."&&s!==".git")&&p.startsWith(prefix+"/");}
 const cases=[
 ["actual",prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",true],["current nested namespace",prefix+"/sub/file.json",true],
 ["sibling",prefix+"-other/GIT_ORIGIN_CACHE_MANIFEST.json",false],["EIGHT","research/checkpoints/actual196-eight-exterior-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
 ["FIVE","research/checkpoints/actual196-five-exterior-union93-native-preparation/GIT_ORIGIN_CACHE_MANIFEST.json",false],
 ["old NINE","research/checkpoints/nine-source-git-transport-recovery/GIT_ORIGIN_CACHE_MANIFEST.json",false],
 ["absolute","/"+prefix+"/GIT_ORIGIN_CACHE_MANIFEST.json",false],["parent escape",prefix+"/../file.json",false],
 ["dot normalization",prefix+"/./file.json",false],["double slash",prefix+"//file.json",false],
 ["backslash",prefix+"/x\\file.json",false],["NUL",prefix+"/file\0.json",false]];
 for(const[n,p,want]of cases)c("proper-slash canonical prefix boundary "+n,pathGuard(p)===want);
 const block=name=>cb.find(x=>x.name===name).body,prepare=block("prepare"),gate=block("NativeGate"),preflight=block("preflight"),control=block("bind_control_review"),loadScope=block("load_scope");
 c("91/182 checked before exact3 restore and94/188 completion",prepare.indexOf('restoration["provider_count"]==91 and restoration["source_object_files"]==182')<prepare.indexOf("restore_received_git3.restore(")&&prepare.indexOf("restore_received_git3.restore(")<prepare.indexOf('"source_object_files":188'));
 c("exact received call and result schema",prepare.includes("restore_received_git3.restore(HERE,CONTEXT,EVIDENCE,origin_cache(),restoration)")&&[prepare,gate].every(s=>s.includes('extra_result["status"]=="VERIFIED_RECEIVED_GIT3_DATA_ONLY"')&&s.includes('extra_result["provider_count"]==94 and extra_result["source_object_files"]==6')));
 c("actual old-map append is base-preserving",prepare.includes('base_old=canonical_json(old)')&&prepare.includes('assert module not in old')&&prepare.includes('canonical_json({m:old[m] for m in EXPECTED_BASE_MODULES})==base_old')&&prepare.includes('assert len(old)==94 and set(old)==set(EXPECTED_OLD_MODULES)'));
 c("exact old-map eight-field transport",["source_bytes","source_sha256","object_bytes","object_sha256","imports","restoration","accepted_key","acceptance_kind"].every(k=>prepare.includes('"'+k+'"'))&&prepare.includes('entry[role]=={k:row[role][k] for k in ("bytes","sha256")}')&&prepare.includes('row["accepted_key"] is None'));
 c("extra action zero guards in prepare and native constructor",["original_artifact_requests","accepted_proof_processes","native_processes","ref_mutations","canonical_keys_created","trace_files_created"].every(k=>prepare.includes('extra_result["'+k+'"]')&&gate.includes('extra_result["'+k+'"]')));
 c("native constructor rebinds both result layers",gate.includes('set(restored_result["providers"])==set(EXPECTED_BASE_MODULES)')&&gate.includes('set(extra_result["providers"])==set(EXPECTED_EXTRA_MODULES)')&&gate.includes('item[role]==self.bound["dependencies"][module][role]')&&gate.includes('self.bound["source_object_files"]==188'));
 c("new3 result order versus serialized keyset handled",prepare.includes('list(extra_result["providers"])==EXPECTED_EXTRA_MODULES')&&gate.includes('set(extra_result["providers"])==set(EXPECTED_EXTRA_MODULES)'));
 c("only exact two source review schemas",preflight.includes('["p196-independent-source-api-review-v1","p196-r126-ten-seventeen-four-measured-source-review-v1"]')&&preflight.includes('reviewed["schema"]==target["source_review_schema"]==schemas["per_module"][target["module"]]'));
 c("qualified print resolution with bare-name namespace guard",preflight.includes('if command in target["endpoints"]:')&&preflight.includes('assert namespace_start < match.start() < namespace_end')&&preflight.includes('resolved.append(target["module"]+"."+command)'));
 c("distinct two current24-role approvals required",preflight.includes('len(reviewers)==len(set(reviewers))==2')&&control.includes('review["reviewed_commit"]==scope["source_commit"]')&&control.includes('review["checks_failed"]==0 and review["checks_passed"]>0')&&control.includes('git("show",scope["source_commit"]+":"+tracked)==path.read_bytes()'));
 c("runtime still requires explicit frozen scope",loadScope.includes('FROZEN')&&loadScope.includes('BLOCKED: fixed SIX scope is not frozen'));
 c("workflow same branch shallow checkout and resource shell",W.includes("branches: [research/serotine95-affine-nine-consumers-r1-native-20261224]")&&W.includes("fetch-depth: 2")&&W.includes("timeout-minutes: 40")&&W.includes("ulimit -v 8388608")&&W.includes("ulimit -s 65536")&&W.includes("ulimit -t 1200")&&W.includes('taskset -c "$R95_CPU" timeout --signal=TERM --kill-after=10s 1200'));
 c("workflow read-only token plus three-program syntax check",W.includes("contents: read")&&W.includes("actions: read")&&!W.includes("contents: write")&&W.split("\n").find(x=>x.includes("python3 -m py_compile")).includes("restore_received_git3.py"));
 c("failure evidence collection retained",W.includes("if: always()")&&W.includes("include-hidden-files: true")&&W.includes('prepare_six_union94_gate.py collect'));
 c("six-only strict process completion",gate.includes('len(self.receipts)==18 and len(self.accepted)==6')&&gate.includes('"strict_compilations":6,"official_same_object_replays":6,"native_processes":18')&&gate.includes('"old_source_object_files_unchanged":188'));
 return {schema:"p196-r134-six-independent-runtime-checks-v1",status:checks.every(x=>x.passed)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.passed).length,checks_failed:checks.filter(x=>!x.passed).length,checks,boundary_cases:cases.map(([name,path,expected])=>({name,path,expected,actual:pathGuard(path)})),qualification:"Independent current source, byte-delta, protocol, actual-tree and boundary checks. No Python/Lean/native process or original/log/opaque payload read."};
}
