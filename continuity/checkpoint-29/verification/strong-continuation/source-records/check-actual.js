return function checkActualStrongController(H,planRaw,actualRaw,RootPlanRaw,resultRaw,inputRaw){
"use strict";
const P=JSON.parse(planRaw),A=JSON.parse(actualRaw),RP=JSON.parse(RootPlanRaw),D=JSON.parse(resultRaw),I=JSON.parse(inputRaw),checks=[];
const ck=(id,v)=>{checks.push({id,pass:!!v});if(!v)throw Error("ACTUAL_STRONG_CONTROL:"+id);};
const canon=v=>Array.isArray(v)?v.map(canon):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,canon(v[k])])):v;
const eq=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
const tuple=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})});
const rawtuple=e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha});
function treeId(entries){
 const sorted=entries.slice().sort((a,b)=>{const x=a.path+(a.type==="tree"?"/":""),y=b.path+(b.type==="tree"?"/":"");return x<y?-1:x>y?1:0;});
 const chunks=sorted.map(e=>{const head=H.utf8((e.mode==="040000"?"40000":e.mode)+" "+e.path+"\0"),out=new Uint8Array(head.length+20);out.set(head);for(let j=0;j<20;j++)out[head.length+j]=parseInt(e.sha.slice(2*j,2*j+2),16);return out;});
 const n=chunks.reduce((a,b)=>a+b.length,0),head=H.utf8("tree "+n+"\0"),out=new Uint8Array(head.length+n);out.set(head);let o=head.length;for(const c of chunks){out.set(c,o);o+=c.length;}return H.sha1(out);
}
ck("exact-actual-kind",A.schema==="p196.Root-strong-full-controller-actual.v1"&&A.status==="EXACT_CONTROL_TREE_CREATED_NOT_ACTIVATED");
ck("exact-author-and-Root-plans",eq(A.author_plan,H.pin(planRaw))&&eq(A.Root_independent_plan,H.pin(RootPlanRaw)));
ck("actual-root-and-parent",A.commit==="e021c90370f98dfa97eaf0e9fa6c4b568f0bb097"&&A.tree===P.prospective_tree&&A.tree==="25a492bb4435a9c1d48a828e94db298a24c8e334"&&A.sole_parent===P.base.commit&&eq(P.ordered_parents,[A.sole_parent]));
ck("exact-current-binding",eq(A.current_binding,D.current_binding)&&eq(P.current_binding,D.current_binding)&&eq(I.current_binding,D.current_binding));
ck("exact-parts-join",eq(A.current_binding_parts_index,P.current_binding_parts_index)&&eq(I.current_binding_parts_index,P.current_binding_parts_index));
ck("source-candidate-literal",eq(A.native_candidate,P.source_candidate)&&eq(A.native_candidate,I.source_candidate));
ck("genuine-DATA-literal",eq(A.genuine_Root_DATA,P.Root_DATA)&&eq(I.genuine_Root_DATA,P.Root_DATA));
ck("twenty-operations",eq(A.delta,{added:14,modified:6,deleted:0})&&P.operations.length===20&&P.typed_directory_recipes.length===7&&P.unchanged_boundaries.length===11);
const cr=A.actual_commit,commit=JSON.parse(cr.complete_provider_utf8);
ck("complete-commit-provider",eq(H.pin(cr.complete_provider_utf8),cr.identity)&&eq(cr.parsed,commit));
ck("exact-commit-object-joins",commit.sha===A.commit&&commit.tree.sha===A.tree&&eq(commit.parents.map(x=>x.sha),[A.sole_parent]));
const dirs=new Map(),recipes=new Map(P.typed_directory_recipes.map(r=>[r.path,r]));
ck("seven-unique-actual-directories",A.actual_directories.length===7&&new Set(A.actual_directories.map(x=>x.path)).size===7);
for(const row of A.actual_directories){
 const rec=recipes.get(row.path),v=row.readback,b=JSON.parse(v.complete_provider_utf8);
 ck("provider-whole/"+row.path,eq(H.pin(v.complete_provider_utf8),v.identity)&&eq(b,v.parsed));
 ck("complete-typed-tree/"+row.path,!!rec&&b.truncated===false&&b.sha===rec.after&&treeId(b.tree)===b.sha);
 ck("successful-create-ack/"+row.path,row.reply.isError===false&&row.reply.structuredContent.sha===b.sha);
 ck("exact-all-entries/"+row.path,eq(b.tree.map(tuple).sort((a,b)=>a.path.localeCompare(b.path)),rec.entries.slice().sort((a,b)=>a.path.localeCompare(b.path))));
 ck("unique-safe-entry-domain/"+row.path,new Set(b.tree.map(x=>x.path)).size===b.tree.length&&b.tree.every(x=>/^[^/\0]+$/.test(x.path)&&["100644","040000"].includes(x.mode)&&((x.mode==="040000"&&x.type==="tree")||(x.mode==="100644"&&x.type==="blob"&&Number.isSafeInteger(x.size)&&x.size>=0))));
 dirs.set(row.path,b);
}
ck("actual-root-provider",dirs.get("").sha===A.tree);
for(const [path,b]of dirs){if(!path)continue;const slash=path.lastIndexOf("/"),par=slash<0?"":path.slice(0,slash),name=path.slice(slash+1);ck("actual-directory-chain/"+path,dirs.get(par)?.tree.some(e=>e.path===name&&e.type==="tree"&&e.sha===b.sha));}
for(const op of P.operations){const i=op.path.lastIndexOf("/"),par=op.path.slice(0,i),name=op.path.slice(i+1),got=dirs.get(par)?.tree.find(x=>x.path===name);ck("actual-leaf/"+op.path,!!got&&eq({mode:got.mode,type:got.type,sha:got.sha,size:got.size},op.after));}
for(const row of P.unchanged_boundaries){const i=row.path.lastIndexOf("/"),par=i<0?"":row.path.slice(0,i),name=row.path.slice(i+1),got=dirs.get(par)?.tree.find(x=>x.path===name);ck("literal-boundary/"+row.path,!!got&&eq(tuple(got),row.entry));}
ck("Root-independent-tree",RP.tree===A.tree&&RP.records.length===7&&RP.operations.length===20&&RP.boundaries.length===11);
for(const row of RP.records){const r=recipes.get(row.path);ck("Root-recipe/"+row.path,!!r&&row.after_sha===r.after&&eq(row.after_entries.map(rawtuple),r.entries.map(rawtuple)));}
ck("inverse-base-literal",P.whole_root_inverse===P.base.tree&&P.base.tree==="a1b5bc3145305b8d4f1ad7f62aa4f4d2190a717d");
ck("current-input-actual-controller",eq(I.actual_controller,{commit:A.commit,tree:A.tree})&&eq(I.actual_controller_record,H.pin(actualRaw))&&I.sole_parent===A.sole_parent);
ck("current-input-required60",eq(I.required_current_cases,{test_compiler_policy_transition:40,test_current_full:20,total:60}));
ck("current-input-required7492",I.required_native.complete_fresh_kernel_replays===7492&&I.required_native.accepted_unchanged_count===0&&I.required_native.complete_audits===5);
ck("no-new-authority-or-runtime-credit",A.ref_writes===0&&A.current_Python===null&&A.current_cache_census===null&&A.current_native===null&&A.current_authority===null&&I.current_execution_authority===null&&I.current_native===null&&I.ref_updates.length===0);
return{schema:"p196.strong-full-actual-controller-source-check.v1",status:"PASS_COMPLETE_TYPED_ACTUAL_AND_INPUT_JOINS",conditions:checks.length,checks,actual_controller:{commit:A.commit,tree:A.tree},sole_parent:A.sole_parent,delta:A.delta,complete_directories:dirs.size,unchanged_boundaries:P.unchanged_boundaries.length,actual_record:H.pin(actualRaw),author_plan:H.pin(planRaw),Root_plan:H.pin(RootPlanRaw),current_input:H.pin(inputRaw),current_binding:D.current_binding,original_reference_updates:0,current_Python:null,current_cache_census:null,current_native:null,qualification:"Complete ordinary Git provider readbacks and every typed directory/leaf/boundary are checked. Author plan replay supplies the full beforeimage inverse. This is source/object verification, not a native execution or an independently issued Root authority."};
};