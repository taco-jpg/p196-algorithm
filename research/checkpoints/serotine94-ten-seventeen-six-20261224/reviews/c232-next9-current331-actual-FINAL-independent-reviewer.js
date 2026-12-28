(function reviewActualNext9(H,I){
const T=(function(){
const enc=s=>Array.from(new TextEncoder().encode(s));
function sha1bytes(input){
 const n=input.length,a=new Uint8Array(Math.ceil((n+9)/64)*64);a.set(input);a[n]=128;
 const bits=BigInt(n)*8n;for(let k=0;k<8;k++)a[a.length-1-k]=Number((bits>>BigInt(8*k))&255n);
 const H=new Int32Array([0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0]),w=new Int32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let o=0;o<a.length;o+=64){for(let i=0;i<16;i++)w[i]=(a[o+4*i]<<24)|(a[o+4*i+1]<<16)|(a[o+4*i+2]<<8)|a[o+4*i+3];for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let[b,c,d,e,f]=H;
 for(let i=0;i<80;i++){let F,K;if(i<20){F=(c&d)|(~c&e);K=0x5a827999;}else if(i<40){F=c^d^e;K=0x6ed9eba1;}else if(i<60){F=(c&d)|(c&e)|(d&e);K=0x8f1bbcdc;}else{F=c^d^e;K=0xca62c1d6;}const t=(rol(b,5)+F+f+K+w[i])|0;f=e;e=d;d=rol(c,30);c=b;b=t;}const v=[b,c,d,e,f];for(let i=0;i<5;i++)H[i]=(H[i]+v[i])|0;}
 return Array.from(H,x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function tree(entries,utf8){
 const list=entries.slice().sort((a,b)=>{const x=a[0]+(a[2]==="tree"?"/":""),y=b[0]+(b[2]==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const raw=[];for(const [name,mode,type,sha]of list){raw.push(...utf8((mode==="040000"?"40000":mode)+" "+name+"\0"));for(let j=0;j<40;j+=2)raw.push(parseInt(sha.slice(j,j+2),16));}
 return sha1bytes([...utf8("tree "+raw.length+"\0"),...raw]);
}
return {sha1bytes,tree};
})();

const results=[];const check=(name,value,detail)=>{results.push({name,pass:Boolean(value),...(detail===undefined?{}:{detail})});if(!value)throw Error("FINAL: "+name);};
const eq=H.eq,lit=(a,b)=>JSON.stringify(a)===JSON.stringify(b),parse=k=>JSON.parse(I.artifacts[k].raw),sort=a=>a.slice().sort((a,b)=>a.path.localeCompare(b.path));
for(const[k,a]of Object.entries(I.artifacts))check("authenticated "+k,H.git(a.raw)===a.pin.blob&&H.bytes(a.raw)===a.pin.bytes&&H.sha256(a.raw)===a.pin.sha256);
const F=parse("root_identity"),R=parse("recipe"),M=parse("manifest"),S=parse("selection"),P=parse("previous_manifest"),C=parse("checkpoint_manifest"),V=parse("inventory"),Q=parse("READY"),K=parse("controls"),D=parse("DATA"),registry=JSON.parse(K.registry.complete_source),wf=I.artifacts.workflow.raw,template=K.workflow_template.complete_source,runner=I.artifacts.runner.raw;
check("fixed candidate",F.candidate.sha==="94d79eec3289312c2036d08723009c120e01a946"&&F.candidate.tree.sha==="b23cb83da9e1f64fce04c6e33522fd7aa48d7a07");
check("independent immutable Git commit",I.direct.git_commit.sha===F.candidate.sha&&I.direct.git_commit.tree.sha===F.candidate.tree.sha&&I.direct.git_commit.parents.length===1&&I.direct.git_commit.parents[0].sha===R.parent_commit);
check("fixed execution parent",R.parent_commit==="110cabf7e5d4ed451704d7307e600bc045b58fa6"&&R.parent_tree==="dacc76c727ceaafc238782b3be8efdebed703653"&&F.actual_execution_parent.commit===R.parent_commit&&F.actual_execution_parent.tree===R.parent_tree);
check("fixed detached checkpoint",R.checkpoint.commit==="b1b3f880f2766a98a4335e62d5db9882f0f6cfe4"&&R.checkpoint.tree==="0f8a1e7c9eabd40ccb219c97e1078f8c2420642a"&&F.source_checkpoint.commit===R.checkpoint.commit&&F.source_checkpoint.tree===R.checkpoint.tree);
check("binary tree hash sanity",T.sha1bytes(H.utf8("abc"))===H.sha1("abc")&&T.sha1bytes(H.utf8(""))===H.sha1(""));
const N=new Map();for(const n of [...F.actual_parent_delta.metadata,...F.source_checkpoint_delta.metadata]){if(n.truncated||T.tree(n.entries,H.utf8)!==n.sha)throw Error("Invalid Git tree "+n.sha);if(N.has(n.sha)&&!eq(N.get(n.sha),n.entries))throw Error("Conflicting tree "+n.sha);N.set(n.sha,n.entries);}
check("all47 Git-tree objects",N.size===47);
for(const[label,tree,sha]of [["candidate",I.direct.candidate_root,F.candidate.tree.sha],["parent",I.direct.parent_root,R.parent_tree],["checkpoint",I.direct.checkpoint_root,R.checkpoint.tree]])check("direct root metadata "+label,tree.sha===sha&&!tree.truncated&&eq(tree.tree.map(e=>[e.path,e.mode,e.type,e.sha,e.size??null]),N.get(sha)));
const pack=e=>e?{sha:e[3],mode:e[1],type:e[2],size:e[4]}:null;
function expand(sha,path,change){const rows=N.get(sha);if(!rows)throw Error("Missing tree "+sha);return rows.flatMap(e=>e[2]==="tree"?expand(e[3],path+"/"+e[0],change):[{path:path+"/"+e[0],change,before:change==="DELETE"?pack(e):null,after:change==="ADD"?pack(e):null}]);}
function diff(x,y,path=""){if(x===y)return[];const aa=N.get(x),bb=N.get(y);if(!aa||!bb)throw Error("Missing changed tree "+path);const A=new Map(aa.map(e=>[e[0],e])),B=new Map(bb.map(e=>[e[0],e])),out=[];for(const key of [...new Set([...A.keys(),...B.keys()])].sort()){const u=A.get(key),v=B.get(key),p=path?path+"/"+key:key;if(u&&v&&lit(u.slice(1,4),v.slice(1,4)))continue;if(u&&v&&u[2]==="tree"&&v[2]==="tree"){out.push(...diff(u[3],v[3],p));continue;}if(!u&&v?.[2]==="tree"){out.push(...expand(v[3],p,"ADD"));continue;}if(!v&&u?.[2]==="tree"){out.push(...expand(u[3],p,"DELETE"));continue;}if(u?.[2]==="tree"||v?.[2]==="tree")throw Error("Unexpected tree/blob swap "+p);out.push({path:p,change:!u?"ADD":!v?"DELETE":"MODIFY",before:pack(u),after:pack(v)});}return out;}
function at(path){let sha=F.candidate.tree.sha;for(const p of path.split("/")){const e=N.get(sha)?.find(x=>x[0]===p);if(!e)return null;sha=e[3];if(e[2]==="blob")return{blob:sha,bytes:e[4],mode:e[1]};}return null;}
const dp=diff(R.parent_tree,F.candidate.tree.sha),dc=diff(R.checkpoint.tree,F.candidate.tree.sha);
check("whole execution-parent delta",eq(sort(dp),sort(F.actual_parent_delta.diffs))&&dp.filter(x=>x.change==="ADD").length===179&&dp.filter(x=>x.change==="MODIFY").length===5&&dp.every(x=>x.change!=="DELETE"));
check("whole checkpoint delta",eq(sort(dc),sort(F.source_checkpoint_delta.diffs))&&dc.filter(x=>x.change==="ADD").length===5&&dc.filter(x=>x.change==="MODIFY").length===5&&dc.every(x=>x.change!=="DELETE"));
check("ordinary compare agrees",I.direct.parent_compare.total_commits===1&&I.direct.parent_compare.behind_by===0&&I.direct.parent_compare.files.length===184&&eq(I.direct.parent_compare.files.map(x=>({path:x.filename,status:x.status})).sort((a,b)=>a.path.localeCompare(b.path)),dp.map(x=>({path:x.path,status:x.change==="ADD"?"added":"modified"})).sort((a,b)=>a.path.localeCompare(b.path))));


const active=R.active_paths;
check("only five intended active modifications",eq(dp.filter(x=>x.change==="MODIFY").map(x=>x.path).sort(),Object.values(active).sort()));
check("additions confined to immutable checkpoint",dp.filter(x=>x.change==="ADD").every(x=>x.path.startsWith("research/checkpoints/serotine94-ten-seventeen-six-20261224/")));
check("lean and other root siblings unchanged",N.get(R.parent_tree).filter(x=>x[0]!==".github"&&x[0]!=="research").every(x=>eq(x,N.get(F.candidate.tree.sha).find(y=>y[0]===x[0]))));
for(const[k,path]of [["manifest",active.manifest],["workflow",active.workflow],["READY",active.READY],["runner",active.runner]])check("actual active bytes "+k,at(path)?.blob===I.artifacts[k].pin.blob&&at(path)?.bytes===I.artifacts[k].pin.bytes);
check("actual active registry",at(active.registry)?.blob===K.registry.pin.blob&&at(active.registry)?.bytes===K.registry.pin.bytes&&H.git(K.registry.complete_source)===K.registry.pin.blob);
check("genuine DATA119",I.artifacts.DATA.pin.blob==="48fffe3c01eeb826bdbb5f915c1784daa51e7f34"&&D.all_checks_pass&&D.check_count===119&&D.status==="PASS_CURRENT331_SOURCE_DATA_CONTROLLER_REVIEW_NO_NATIVE"&&eq(R.genuine_DATA,I.artifacts.DATA.pin));
check("current external review authority",eq(M.provenance.independent_DATA,I.artifacts.DATA.pin)&&eq(S.genuine_current_DATA,I.artifacts.DATA.pin)&&eq(M.provenance.independent_control_delta,I.artifacts.DATA.pin));
for(const k of ["inventory","READY","controls"])check("selected prepared "+k,eq(R.prepared[k],I.artifacts[k].pin));
check("runner byte-literal DATA subject",K.runner.complete_source===runner&&eq(K.runner.pin,I.artifacts.runner.pin));
check("READY exactcopy retains historical flags",Q.final_controls_prepared===false&&Q.native_launch_ready===false&&M.provenance.active_READY_immutable_copy===true&&eq(M.provenance.active_READY_preparation_metadata,D.active_READY_boundary)&&S.READY_byte_copy_exact===true);
check("external FINAL required",S.actual_FINAL===null&&S.actual_candidate===null&&S.required_before_activation.includes("Genuine actual immutable candidate FINAL")&&M.provenance.external_actual_candidate_review.includes("does not substitute for FINAL"));
const base=[...C.complete_nonself_bindings,R.checkpoint.manifest,R.checkpoint.publication,I.artifacts.recipe.pin],B=new Map(base.map(p=>[p.path,p]));
check("complete checkpoint basis unique",base.length===8947&&B.size===8947&&C.complete_nonself_bindings.length===8944);
for(const[path,pin]of [[active.READY,R.prepared.READY],[active.runner,K.runner.pin],[active.registry,K.registry.pin]])B.set(path,{...pin,path});
const files=[...B.values()].filter(p=>p.path!==active.manifest&&p.path!==active.workflow).sort((a,b)=>a.path.localeCompare(b.path));
check("M complete8945 bindings derived independently",M.files.length===8945&&eq(M.files,files));
const bindings=[...M.files,{...I.artifacts.manifest.pin,path:active.manifest},{...I.artifacts.workflow.pin,path:active.workflow},I.artifacts.manifest.pin,I.artifacts.workflow.pin,I.artifacts.selection.pin].sort((a,b)=>a.path.localeCompare(b.path)),FM=new Map(F.complete_bindings.map(p=>[p.path,p]));
check("complete8950 candidate binding list",eq(bindings,F.complete_bindings)&&bindings.length===8950&&FM.size===8950);
check("checkpoint bindings preserved",[...C.complete_nonself_bindings,R.checkpoint.manifest].filter(p=>!Object.values(active).includes(p.path)).every(p=>eq(p,FM.get(p.path))));
check("canonical safe paths and exact hash forms",bindings.every(p=>!p.path.startsWith("/")&&p.path.split("/").every(s=>s!==""&&s!=="."&&s!=="..")&&/^[0-9a-f]{40}$/.test(p.blob)&&/^[0-9a-f]{64}$/.test(p.sha256)&&Number.isInteger(p.bytes)&&p.bytes>=0));
check("nine whole selected records",M.targets.length===9&&lit(M.targets,V.targets)&&lit(S.selected_targets,V.targets));
check("ordered9 target names",eq(M.targets.map(t=>t.module),Q.selected_target_order)&&eq(Q.selected_target_order,registry.modules)&&eq(registry.modules,registry.roots));
check("13 exact endpoint names",M.targets.flatMap(t=>t.endpoints).length===13&&eq(M.targets.flatMap(t=>t.endpoints),registry.endpoints));
const counts=[[8,12,5],[19,19],[15,6],[15],[27],[6],[23],[23],[19]];
check("full197 inputs",eq(Q.fresh_scope.full_argument_counts,counts)&&counts.flat().reduce((a,b)=>a+b,0)===197&&Q.fresh_scope.explicit_inputs===197&&M.execution.full_explicit_audit_arguments===197);
check("all endpoint module mappings",registry.endpoints.every(e=>M.targets.find(t=>t.endpoints.includes(e))?.module===registry.endpoint_modules[e]));
check("all18 selected source-audit actual-tree joins",M.targets.flatMap(t=>[t.source,t.audit]).every(p=>at(p.path)?.blob===p.blob&&at(p.path)?.bytes===p.bytes&&eq(FM.get(p.path),p)));


check("selected229 original restoration scope",Q.modules.length===229&&Q.requested_roots.length===35&&Q.archives.length===32&&Q.raw_intakes.length===21&&Q.reports.length===1);
check("originals and fresh modules disjoint",M.targets.every(t=>!Q.modules.some(o=>o.module===t.module)));
check("complete origin scope literal",eq(M.provenance.original_scope,{selected_modules:229,legacy:166,RAW:62,canonical:1,archives:32,raw_intakes:21,full_reports:1,requested_roots:35,current_global_pool:331,current_rows:108,current_contexts:42,historical_selected_catalog_rows:107,historical_selected_catalog_contexts:41})&&eq(S.original_scope,M.provenance.original_scope));
check("current331 overlay and validator selected",Q.original_current_accepted_total===331&&eq(M.provenance.current_global_availability,R.prepared.overlay)&&eq(M.provenance.mandatory_current331_validator,R.prepared.helper));
check("all mandatory current-original inputs bound",Object.values(D.runtime_required_ordinary_files).every(p=>FM.get(p.path)?.blob===(p.blob??p.git_blob)&&FM.get(p.path)?.bytes===p.bytes&&FM.get(p.path)?.sha256===p.sha256));
check("mandatory guard precedes every stage",runner.includes("try:\n        next9_current331_original_binding()\n        globals()[args.stage]()")&&runner.includes('choices=["preflight","restore","official_checker","verify","collect"]'));
check("historical330 view explicitly separated",M.provenance.historical_interface.includes("exactly two counters")&&M.provenance.historical_interface.includes("before every stage")&&eq(K.current_validator.pin,R.prepared.helper));
check("all pending100 records literal",M.pending_later_targets.length===100&&lit(M.pending_later_targets,[...V.pending_queues.current_same11.complete_target_records,...V.pending_queues.earlier65.selected_target_records,...V.pending_queues.future25.complete_target_records])&&new Set(M.pending_later_targets.map(t=>t.module)).size===100);
check("pending100 disjoint selected9",M.pending_later_targets.every(t=>!M.targets.some(x=>x.module===t.module)));
check("measured pending10 repair and peer retained",V.pending_queues.current_same11.complete_target_records.length===10&&V.pending_queues.current_same11.complete_target_records[0].source.blob==="cadd67902dfd1dcb917e4007144e00f401e27dc9"&&D.runtime_required_ordinary_files.pending_repair_peer.blob==="2e2fcd0d92d462c967472ac8874bb8204b9add8d");
check("new accepted head5 remains unselected",!M.targets.some(t=>t.module==="P196.Direct196Nongrowth.FiveLargeFourthIncoming")&&!Q.modules.some(t=>t.module==="P196.Direct196Nongrowth.FiveLargeFourthIncoming"));
check("runtime parser policy literal",lit(M.runtime,P.runtime)&&lit(M.source_parser,P.source_parser)&&lit(M.policy,P.policy));
check("fixed numeric resource limits",Object.entries({maximum_address_space_bytes:8589934592,stack_bytes:67108864,per_stage_wall_seconds:1200,affinity_cpus:1,lean_threads:1}).every(([k,v])=>M.execution[k]===v&&P.execution[k]===v));
check("no accepted proof or canonical run",["accepted_dependency_source_rebuilds","accepted_dependency_kernel_replays","project_lake_build_commands","canonical_verifier_commands"].every(k=>M.execution[k]===0&&P.execution[k]===0));
const ex=new Set(["native_targets","official_target_replays","explicit_imported_type_examples","full_explicit_audit_arguments","theorem_endpoints","fresh_target_imported_audit_processes"]);
check("other execution fields literal",Object.keys(M.execution).filter(k=>!ex.has(k)).every(k=>lit(M.execution[k],P.execution[k]))&&Object.keys(M.execution).length===Object.keys(P.execution).length);
const top=new Set(["schema","targets","pending_later_targets","files","execution","provenance","evidence_publication"]);
check("other manifest fields literal",Object.keys(M).filter(k=>!top.has(k)).every(k=>lit(M[k],P[k]))&&Object.keys(M).length===Object.keys(P).length);
check("publisher behavior literal",Object.keys(M.evidence_publication).filter(k=>k!=="original_packet_review").every(k=>lit(M.evidence_publication[k],P.evidence_publication[k]))&&Object.keys(M.evidence_publication).length===Object.keys(P.evidence_publication).length);
const marker="__P196_NEXT9_MANIFEST_SHA256__",digest=I.artifacts.manifest.pin.sha256;
check("one workflow digest substitution",template.split(marker).length===2&&wf===template.replace(marker,digest));
check("whole workflow inverse",wf.replace(digest,marker)===template&&wf.split(digest).length===2);
const watches=[...wf.matchAll(/^      - '([^']+)'$/gm)].map(x=>x[1]).filter(x=>/\/(sources|audits)\//.test(x));
check("18 ordered watches",watches.length===18&&eq(watches,M.targets.flatMap(t=>[t.source.path,t.audit.path])));
check("controller bound before execution",wf.indexOf('assert hashlib.sha256(raw).hexdigest()==os.environ["P196_EXPECTED_MANIFEST_SHA256"]')<wf.indexOf("id: preflight")&&wf.includes('for row in manifest["files"]:'));
check("workflow exact checkout and guards",wf.includes("cancel-in-progress: false")&&wf.includes("persist-credentials: false")&&wf.includes("ref: "+"$"+"{{ github.sha }}")&&wf.includes('assert acceptance["endpoint_count"]==13')&&wf.includes('canonical_verifier_invoked"] is False'));
check("full-success and partial-outcome distinction",wf.includes('test "$GATE_OUTCOME" = success')&&wf.includes('test "$COLLECT_OUTCOME" = success')&&wf.includes('test "$PERSIST_OUTCOME" = success')&&wf.includes("mathematical_acceptance_present")&&wf.includes("module_acceptances"));
check("no manufactured native verdict",S.native_result===null&&M.provenance.native_result===null&&M.provenance.p196==="UNDECIDED"&&S.p196==="UNDECIDED");
check("fresh root activation boundary retained",S.required_before_activation.includes("Fresh root policy/ref/workflow guards")&&S.required_before_activation.includes("Single CAS on existing branch")&&Object.values(S.actions).every(x=>x===false));
check("exact author reproduction separately corroborates",I.author_reproduction.manifest&&I.author_reproduction.workflow&&I.author_reproduction.selection);
return{status:"PASS_ACTUAL_NEXT9_FINAL_NO_ACTIVATION",check_count:results.length,all_checks_pass:results.every(x=>x.pass),checks:results,subject:{candidate:F.candidate.sha,tree:F.candidate.tree.sha,parent:R.parent_commit},scope:{fresh:9,endpoints:13,full_inputs:197,originals:229,roots:35,current_pool:331,current_rows:108,current_contexts:42,pending:100,bindings:8950,manifest_bindings:8945},tree_metadata_count:N.size,parent_delta:{ADD:179,MODIFY:5,DELETE:0},checkpoint_delta:{ADD:5,MODIFY:5,DELETE:0}};

})