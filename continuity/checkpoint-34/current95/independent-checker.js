return function independentCustodyActual(H,T,hierarchy,I){
"use strict";
const checks=[],models=[],need=(v,k)=>{if(v!==true)throw Error(k);checks.push(k);};
const pinSame=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const A=JSON.parse(I.actual_source),S=JSON.parse(I.runtime_source),R=JSON.parse(I.root_source),U=JSON.parse(I.root_input);
const fixed={actual:"389d990cf961e0af29b08e5802208cbe4d4d8583",source:"594e2920909237e20084c549fb4e2bdcb2ed9b6b",root_source:"27ecd9871ee7077af8b5bfb61ba5bc7bfe716817",root_input:"4b7c31c10257b2ec57f7a86a0907db3dadf00801"};
for(const[k,body]of[["actual",I.actual_source],["source",I.runtime_source],["root_source",I.root_source],["root_input",I.root_input]])need(H.pin(body).git_blob===fixed[k],"exact-input:"+k);
need(A.candidate.commit==="94aa5e1617de6a36621e4de58f81691cb1c7afd8"&&A.candidate.tree==="25d65c8c872419f094e711802feb8bfcec47ed9f","exact-candidate");
need(A.candidate.parent.commit==="3acc683ce64985e5da4573df1b354e00a5b6ce82"&&A.candidate.parent.tree==="1b6e2cd78a45b7fefb20bdc095f242b1b73a2a2a","exact-parent");
for(const[k,r]of Object.entries(A.records))need(pinSame(H.pin(r.complete_utf8),r.identity),"complete-actual-role:"+k);
const F={};for(const r of S.records){const b=r.delivery==="inline"?r.complete_utf8:I.externals[r.role];need(typeof b==="string"&&pinSame(H.pin(b),r.identity),"complete-runtime-role:"+r.role);F[r.role]=b;}
need(pinSame(R.SOURCE,H.pin(I.runtime_source))&&pinSame(R.concrete_Root_INPUT_proposal,H.pin(I.root_input)),"genuine-root-source-input");
need(eq(R.concrete_candidate,A.candidate),"root-exact-candidate");
for(const[k,n]of Object.entries({driver:"recover_current95_custody.py",tests:"test_current95_custody.py",configuration:"configuration.json",bootstrap:"bootstrap.py",map:"file-map.json",renderer:"renderer.js"})){
 need(A.records[k].complete_utf8===F[n],"literal-runtime:"+k);
 need(pinSame(R.whole_runtime[k],H.pin(F[n])),"root-runtime:"+k);
}
need(A.records["Root-INPUT-proposal"].complete_utf8===I.root_input,"literal-root-input");
const workflow=A.records["workflow-proposal"].complete_utf8;
need(I.providers.workflow===workflow,"fresh-whole-workflow");
const rawMaps={base:JSON.parse(A.records["before-files"].complete_utf8),after:JSON.parse(A.records["after-files"].complete_utf8)},trees={},maps={};
for(const side of["base","after"]){
 const p=JSON.parse(I.providers[side+"-recursive"]);
 need(p.truncated===false&&Array.isArray(p.tree),"complete-recursive:"+side);
 const m={},seen=new Set();
 for(const e of p.tree){
  need(!seen.has(e.path),"unique-provider-entry:"+side+":"+e.path);seen.add(e.path);
  need(e.type==="tree"||e.type==="blob","ordinary-provider-entry:"+side+":"+e.path);
  if(e.type==="blob"){
   need(Number.isSafeInteger(e.size)&&e.size>=0,"typed-provider-size:"+side+":"+e.path);
   m[e.path]={mode:e.mode,type:e.type,sha:e.sha,size:e.size};
  }
 }
 const t=hierarchy(H,T,m);trees[side]=t;maps[side]=m;
 need(Object.keys(m).length===295&&Object.keys(rawMaps[side]).length===295,"complete-295-leaves:"+side);
 need(t.root===p.sha&&p.sha===(side==="base"?A.candidate.parent.tree:A.candidate.tree),"actual-root-reconstruction:"+side);
 need(Object.keys(t.directories).length===37,"complete-directory-count:"+side);
 for(const e of p.tree)if(e.type==="tree")need(t.directories[e.path]?.sha===e.sha,"complete-directory-hash:"+side+":"+e.path);
 for(const[path,e]of Object.entries(m))need(rawMaps[side][path]&&["mode","type","sha","size"].every(k=>rawMaps[side][path][k]===e[k]),"all-four-leaf-fields:"+side+":"+path);
 for(const d of["",".github",".github/workflows"]){
  const raw=I.providers[side+"-tree:"+d],q=JSON.parse(raw);
  need(raw===A.records[side+"-tree:"+d].complete_utf8,"fresh-literal-immediate-provider:"+side+":"+d);
  need(q.truncated===false&&q.sha===t.directories[d].sha&&T(H,q.tree).sha===q.sha,"fresh-raw-immediate-hash:"+side+":"+d);
 }
}
const diff={added:[],modified:[],deleted:[]},path=".github/workflows/synthetic-migration-fixtures.yml";
for(const[p,e]of Object.entries(maps.base)){if(!maps.after[p])diff.deleted.push(p);else if(!eq(e,maps.after[p]))diff.modified.push(p);}
for(const p of Object.keys(maps.after))if(!maps.base[p])diff.added.push(p);
need(eq(diff,{added:[],modified:[path],deleted:[]}),"exact-one-workflow-change");
need(maps.base[path].sha===H.pin(A.records["base-workflow"].complete_utf8).git_blob&&maps.after[path].sha===H.pin(workflow).git_blob,"whole-before-after-workflow");
need(hierarchy(H,T,{...maps.after,[path]:maps.base[path]}).root===trees.base.root,"complete-whole-tree-inverse");
for(const[side,key]of[["base","parent"],["after","candidate"]]){
 const raw=I.providers[key],c=JSON.parse(raw),expected=side==="base"?A.candidate.parent.commit:A.candidate.commit;
 need(raw===A.records[side==="base"?"base-commit":"candidate-commit"].complete_utf8,"fresh-literal-commit-provider:"+side);
 need(c.sha===expected&&c.tree.sha===trees[side].root,"fresh-commit-root:"+side);
 if(side==="after")need(c.parents.length===1&&c.parents[0].sha===A.candidate.parent.commit,"exact-sole-parent");
}
const ref=JSON.parse(I.providers.ref);
need(ref.ref===U.activation.ref&&ref.object.type==="commit"&&ref.object.sha===A.candidate.parent.commit,"fresh-expected-ref");
const at=Date.parse(I.observed_at),start=Date.parse(U.acquisition.not_before),end=Date.parse(U.acquisition.expires);
need(Number.isFinite(at)&&start<=at&&at<end&&end-start===14400000,"observed-finite-grant-window");
need(U.activation.actor==="sodium-qed"&&U.activation.actor_id==="128518157"&&U.activation.parent.commit===A.candidate.parent.commit&&U.activation.parent.tree===A.candidate.parent.tree,"exact-actor-parent");
need(U.current_owner===null&&U.production_INPUT===null&&U.native_acceptance===false&&U.publication.ref_writes===0,"explicit-nonproduction-input");
const render=new Function(F["renderer.js"])(),rendered=render(H,F["file-map.json"],F["bootstrap.py"],F["configuration.json"],I.root_input);
need(rendered.workflow===workflow&&rendered.selected===true,"exact-bound-render");
need(rendered.run_characters.length===4&&rendered.run_characters.every(n=>n<21000),"all-four-run-blocks-bounded");
need(rendered.original_requests_by_renderer===0&&rendered.runtime_ref_writes===0&&rendered.owned_cases_actual===null,"rendering-has-no-execution-credit");
const inert=render(H,F["file-map.json"],F["bootstrap.py"],F["configuration.json"],null);need(inert.selected===false&&inert.workflow.includes("    if: false"),"unbound-render-inert");
models.push({name:"exact-Root-input",outcome:"bound-source-only"},{name:"null-Root-input",outcome:"inert"});
const edits=[
 ["other-artifact",x=>x.original.artifact_id=1],
 ["boolean-artifact",x=>x.original.artifact_id=true],
 ["wrong-source",x=>x.files["recover_current95_custody.py"].git_blob="0".repeat(40)],
 ["wrong-ref",x=>x.activation.ref="refs/heads/main"],
 ["invalid-actor",x=>x.activation.actor="bad/actor"],
 ["boolean-ZIP-count",x=>x.acquisition.original_ZIP_gets=true],
 ["already-requested",x=>x.acquisition.original_prior_requests=1],
 ["retry",x=>x.acquisition.automatic_retry=true],
 ["native",x=>x.acquisition.native_execution=true],
 ["oversize-window",x=>x.acquisition.expires="2027-01-02T15:12:31Z"],
 ["ref-write",x=>x.publication.ref_writes=1],
 ["wrong-custody-parent",x=>x.publication.ordered_parents[0].commit="0".repeat(40)],
 ["private-owner",x=>x.current_owner={agent:879}],
 ["production-input",x=>x.production_INPUT={}],
 ["native-credit",x=>x.native_acceptance=true]
];
for(const[name,edit]of edits){const x=JSON.parse(I.root_input);edit(x);let rejected=false;try{render(H,F["file-map.json"],F["bootstrap.py"],F["configuration.json"],JSON.stringify(x));}catch(e){rejected=true;}need(rejected,"actual-renderer-refusal:"+name);models.push({name,outcome:"rejected"});}
const d=F["recover_current95_custody.py"],tests=F["test_current95_custody.py"],boot=F["bootstrap.py"],c=JSON.parse(F["configuration.json"]);
need([...d.matchAll(/^(?:    )?def ([A-Za-z0-9_]+)\(/gm)].length===38,"complete-38-current-definitions");
const names=[...tests.matchAll(/^    def (test\d\d_[a-z0-9_]+)\(/gm)].map(m=>m[1]);
need(names.length===32&&names.every((n,i)=>Number(n.slice(4,6))===i+1),"exact-32-current-case-methods");
const main=d.slice(d.indexOf("\ndef main():")),order=["cases_scope(cases_raw","network=Network(c,token,args.output)","preflight(network,control)","stage=\"one-original-metadata\"","network.archive()","census(archive,c,args.output)","publisher=Publisher(network)","publisher.archive_parts(archive,archive_pin)","publisher.commit_tree(control)"];
let pos=-1;for(const token of order){const n=main.indexOf(token);need(n>pos,"operative-main-order:"+token);pos=n;}
for(const[scope,text,tokens]of[
 ["runtime",d,["(kind,key) not in self.used","self.used.add((kind,key))","consumed_before_dispatch","if not storage:headers.update","COMPLETE_ORIGINAL_BEFORE_ANY_GIT_CREATION","COMPLETE_ARCHIVE_DISK_READBACK","COMPLETE_ORDERED_ARCHIVE_CHUNK_INVERSE","FULL_MEMBER_CRC_AND_SIZE","ALL_17_ORIGINAL_FILES","COMPLETE_GIT_BLOB_READBACK","WHOLE_CREATED_TREE_READBACK","WHOLE_DETACHED_COMMIT_READBACK","ALL_RUNTIME_INPUTS_LITERAL_AFTER_CENSUS","ORIGINAL_ARCHIVE_STILL_UNCHANGED","Always upload the complete retained original ZIP","signal.alarm(l[\"wall_seconds\"])"]],
 ["bootstrap",boot,["len(receipts)<3","NoRedirect","base64.b64decode(encoded.encode(\"ascii\"),validate=True)","WHOLE_SOURCE_IDENTITY","WHOLE_SOURCE_READBACK","token=os.environ.pop(\"GH_TOKEN\")"]],
 ["fixtures",tests,["REAL_NETWORK_FORBIDDEN","result.testsRun==32","not skipped and same","source_files_unchanged","GITHUB_RUN_ID","GITHUB_RUN_ATTEMPT","GITHUB_SHA","GITHUB_JOB"]],
 ["workflow",workflow,["if: always()","compression-level: 0","overwrite: false","retention-days: 30","timeout-minutes: 40","contents: write","actions: read"]]
])for(const token of tokens)need(text.includes(token),"inspected-operative-boundary:"+scope+":"+token);
need(!d.includes("/git/refs")&&!d.includes("subprocess")&&!d.includes("os.system")&&!d.includes("exec("),"no-ref-or-payload-execution-path");
need(c.original.artifact_id===18321537133&&c.original.bytes===39730247&&c.original.regular_members===17,"exact-original-domain");
need(c.required_regular_members.length===17&&new Set(c.required_regular_members).size===17&&c.selected_reports.length===6,"complete-census-and-six-report-domains");
need(c.limits.chunk_bytes===4194304&&c.limits.archive_parts===10&&Math.ceil(c.original.bytes/c.limits.chunk_bytes)===10,"exact-ten-chunk-domain");
const normal=c.exact_member_identities["current95-measurement-output/normalized.manifest.json"];
need(normal.git_blob==="0ac04f55bdc4fa7455ef99b5e05df43ad146e7f4"&&normal.bytes===80503794,"normalized-computed-member");
need(d.includes('"normalized_standalone_blob_hosted":False')&&c.normalized_representation_qualification.includes("not a claim"),"no-computed-blob-custody-claim");
need(c.final_manifest_cap_unchanged===100663296&&c.requirements.production_INPUT===null&&c.requirements.current_owner===null&&c.requirements.native_acceptance===false,"fixed-cap-and-authority-boundary");
const maxUniqueBlobs=10+6+5+1,maxRequests=3+2+2*maxUniqueBlobs+2+2;
need(maxUniqueBlobs===22&&maxUniqueBlobs<=c.limits.blob_posts&&maxUniqueBlobs<=c.limits.blob_gets&&maxRequests===53&&maxRequests<=c.limits.requests,"complete-request-budget");
need(c.limits.request_body_bytes>=4*Math.ceil(c.limits.chunk_bytes/3)+128&&c.limits.api_response_bytes>=4*Math.ceil(c.limits.chunk_bytes/3)+131072,"complete-four-MiB-transport-bound");
need(c.limits.received_bytes===134217728&&c.limits.sent_bytes===83886080&&c.limits.wall_seconds===1200&&c.limits.address_space_bytes===1073741824,"literal-finite-resource-bounds");
need(pinSame(H.pin(I.actual_checker),A.checker)&&pinSame(H.pin(I.expected_actual),A.expected_result),"exact-authored-replay-controls");
const authored=new Function(I.actual_checker)()(H,T,hierarchy,A),actualRaw=JSON.stringify(authored,null,2)+"\n";
need(actualRaw===I.expected_actual&&authored.conditions===640,"exact-640-author-actual-replay");
const source=new Function(F["reproducer.js"])()(H,I.runtime_source,I.externals,"check");
need(source.package_conditions===73&&source.source_conditions===315&&source.qualified_JavaScript_models===36&&source.current_Python===null,"exact-full-current-source-replay");
return {schema:"p196.current95-custody.independent-actual-review.v1",status:"PASS_INDEPENDENT_DETACHED_ACTUAL_AND_SOURCE_ONLY",
 reviewer:"/root/intake_actual_review",conditions:checks.length,checks,models,
 actual_SOURCE:H.pin(I.actual_source),runtime_SOURCE:H.pin(I.runtime_source),Root_SOURCE:H.pin(I.root_source),Root_INPUT:H.pin(I.root_input),
 candidate:A.candidate,complete_file_maps:295,literal_leaves:294,complete_directories_per_tree:37,raw_tree_inverse:true,
 source_replay:{package:73,source:315,qualified_JS_models:36},actual_replay:{conditions:640,identity:H.pin(actualRaw)},
 observed_ref:{ref:ref.ref,commit:ref.object.sha,observed_at:I.observed_at},
 bound_run_characters:rendered.run_characters,max_created_blobs:22,max_runtime_requests:53,
 owned_case_names:names,current_owned_cases:null,original_endpoint_requests:0,ref_updates:0,
 current_owner:null,production_INPUT:null,private_restore:false,native_acceptance:false,
 qualifications:["Independent actual source and tree review only; no Python or original archive was executed/read in this review.","All32 exact same-job cases must pass before one original artifact request.","The source-seal pending independent-review field is historical and is closed only by this separate decision.","Root must fresh-check the expected parent and unexpired exact input before activation.","No standalone hosting of the computed normalized member is inferred.","Runtime custody needs later complete observed DATA review; no native or production acceptance."]};
};