return function(H,I){
const S=JSON.parse(I.source),X=JSON.parse(I.index),O=JSON.parse(I.overlay),M=JSON.parse(I.Main29overlay),hist=JSON.parse(I.history),net=JSON.parse(I.net),records=new Map(S.records.map(r=>[r.path,r])),checks=[];
const ck=(name,pass,detail)=>{checks.push({name,passed:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Object.assign(Error(name),{checks});};
const samePin=(a,b)=>a&&b&&["bytes","sha256","git_blob"].every(k=>a[k]===b[k]),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const parsed=p=>JSON.parse(records.get(p).complete_utf8);
const bodies=parsed("original/complete-bodies.json"),inventory=parsed("original/inventory.json"),calls=parsed("scope/live-tools-and-callers.json"),pairs=parsed("correspondence/whole-pairs.json"),contract=parsed("CONTRACT.json");
const rawTree=(es)=>{const utf=H.utf8;const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};const chunks=[];let length=0;for(const e of es.slice().sort((a,b)=>cmp(utf(a.path+(a.type==="tree"?"/":"\0")),utf(b.path+(b.type==="tree"?"/":"\0"))))){const name=utf(e.mode.replace(/^0+/,"")+" "+e.path+"\0"),id=Uint8Array.from(e.sha.match(/../g),x=>parseInt(x,16));chunks.push(name,id);length+=name.length+20;}const head=utf("tree "+length+"\0"),a=new Uint8Array(head.length+length);a.set(head);let n=head.length;for(const c of chunks){a.set(c,n);n+=c.length;}return H.sha1(a);};
const tuple=e=>e?{mode:e.mode,type:e.type,sha:e.sha,size:e.type==="blob"?e.size:undefined}:null;
const equalEntry=(a,b)=>eq(tuple(a),tuple(b)),leaf=(id)=>id?{mode:id.mode,type:"blob",sha:id.git_blob,size:id.bytes}:null;
ck("SOURCE binding",samePin(H.pin(I.source),X.source));ck("27 unique records",records.size===27&&S.records.length===27&&X.records.length===27);
const externals={"original/net.json":I.net,"original/complete-history.json":I.history,"context/Main29-SOURCE.json":I.Main29source,"context/Main29-overlay.json":I.Main29overlay};
for(const r of S.records){const b=r.complete_utf8===undefined?externals[r.path]:r.complete_utf8;ck("complete record "+r.path,typeof b==="string"&&samePin(H.pin(b),r.identity));ck("index record "+r.path,samePin(X.records.find(x=>x.path===r.path)?.identity,r.identity));}
function delta(name,D,before,after,physical=false){
 const pm=new Map(D.raw_pairs.map(x=>[x.path,x])),leafs=[],bounds=[];
 ck(name+" unique raw directories",pm.size===D.raw_pairs.length);
 const root=pm.get("");ck(name+" root binding",root&&root.before===before&&root.after===after);
 for(const p of D.raw_pairs){
  ck(name+" before tree "+p.path,p.before?rawTree(p.before_entries)===p.before:p.before_entries.length===0);
  ck(name+" after tree "+p.path,p.after?rawTree(p.after_entries)===p.after:p.after_entries.length===0);
  const A=new Map(p.before_entries.map(x=>[x.path,x])),B=new Map(p.after_entries.map(x=>[x.path,x]));
  for(const n of new Set([...A.keys(),...B.keys()])){
   const a=A.get(n)||null,b=B.get(n)||null,path=p.path?p.path+"/"+n:n;
   if(equalEntry(a,b)){if(a)bounds.push(path+"\0"+a.sha);continue;}
   if(a?.type==="tree"||b?.type==="tree"){const q=pm.get(path);ck(name+" exact child "+path,q&&q.before===(a?.sha||null)&&q.after===(b?.sha||null));}
   else leafs.push({path,kind:!a?"ADD":!b?"DELETE":"MODIFY",before:a,after:b});
  }
 }
 ck(name+" exact operation domain",new Set(D.operations.map(x=>x.path)).size===D.operations.length&&leafs.length===D.operations.length);
 for(const op of D.operations){const found=leafs.find(x=>x.path===op.path);ck(name+" leaf "+op.path,found&&found.kind===op.kind&&equalEntry(found.before,physical?leaf(op.before):op.before)&&equalEntry(found.after,physical?leaf(op.after):op.after));}
 ck(name+" exact unchanged boundaries",eq(bounds.sort(),D.unchanged_boundaries.map(x=>x.path+"\0"+x.entry.sha).sort()));
 return leafs;
}
delta("physical",O,O.before_tree,O.after_tree,true);
ck("fixed tree identities",O.before_tree==="b30b30ff7e2a4b47224533b248b5f77dfe494e0c"&&O.after_tree==="6d7b95c8605554fd91045b7b054507a69bdb41b8");
ck("25 typed operations",O.operations.length===25&&O.operations.filter(x=>x.kind==="ADD").length===24&&O.operations.filter(x=>x.kind==="MODIFY").length===1);
ck("12 directories153 boundaries",O.raw_pairs.length===12&&O.unchanged_boundaries.length===153);
const current=new Map(M.raw_pairs.map(p=>[p.after,p.after_entries]));
for(const r of I.currentRaw){ck("actual raw provider "+r.sha,samePin(H.pin(r.complete_provider_utf8),r.identity)&&r.parsed.sha===r.sha&&r.parsed.truncated===false&&rawTree(r.parsed.tree)===r.sha);current.set(r.sha,r.parsed.tree);}
for(const p of O.raw_pairs)if(p.before)ck("exact current directory preimage "+p.path,eq(p.before_entries.map(tuple),current.get(p.before)?.map(tuple)));
for(const p of O.raw_pairs){const inv=O.inverse.raw_pairs.find(x=>x.path===p.path);ck("whole tree inverse "+p.path,inv&&inv.before===p.after&&inv.after===p.before&&eq(inv.before_entries,p.after_entries)&&eq(inv.after_entries,p.before_entries));}
for(let k=0;k<O.operations.length;k++){const a=O.operations[k],b=O.inverse.operations[O.operations.length-1-k];ck("operation inverse "+a.path,b.path===a.path&&eq(b.before,a.after)&&eq(b.after,a.before)&&b.kind===(a.kind==="ADD"?"DELETE":"MODIFY"));}

delta("original fixed net",net.raw_delta,net.fixed_before.tree,net.fixed_after.tree);
ck("fixed original cut",net.fixed_before.commit==="21b0a49914020c33ad48952b4e40bec32a4de0bb"&&net.fixed_after.commit==="0e98ea4185081746ee1f4b7587baa9aef97dbb99");
ck("original18paths10A8M",net.raw_delta.operations.length===18&&net.raw_delta.operations.filter(x=>x.kind==="ADD").length===10&&net.raw_delta.operations.filter(x=>x.kind==="MODIFY").length===8);
const commits=new Map();for(const r of hist.commit_records){const p=JSON.parse(r.complete_provider_utf8);ck("whole original commit "+r.sha,samePin(H.pin(r.complete_provider_utf8),r.identity)&&p.sha===r.sha&&eq(p,r.parsed));commits.set(r.sha,p);}
const newIds=new Set(hist.complete_graph.known_new_commits),boundary=new Set(hist.complete_graph.accepted_boundary_commits);
ck("eight exact transitions",newIds.size===8&&hist.transitions.length===8&&hist.chronological_order.length===8);
for(const id of newIds){const c=commits.get(id);ck("complete graph node "+id,!!c);for(const p of c.parents)ck("closed graph parent "+id+"/"+p.sha,newIds.has(p.sha)||boundary.has(p.sha));}
const occurrences=new Map();
for(const t of hist.transitions){const c=commits.get(t.commit);ck("transition commit "+t.commit,c.tree.sha===t.summary.after_tree&&c.parents[0].sha===t.summary.first_parent);delta("history "+t.commit,t,t.summary.before_tree,t.summary.after_tree);for(const op of t.operations)for(const role of ["before","after"])if(op[role]){const k=op.path+"\0"+op[role].sha;if(!occurrences.has(k))occurrences.set(k,[]);occurrences.get(k).push({commit:t.commit,role});}}

const byBlob=new Map();for(const r of bodies.records){ck("whole original body "+r.identity.git_blob,samePin(H.pin(r.text),r.identity));byBlob.set(r.identity.git_blob,r);}
ck("28 whole original/support bodies",bodies.records.length===28&&byBlob.size===28);
const operations=new Map(O.operations.map(x=>[x.path,x]));let preserved=0,ancestors=0;
for(const v of inventory.versions){
 ck("original version occurs "+v.path+"/"+v.identity.git_blob,eq(v.occurrences,occurrences.get(v.path+"\0"+v.identity.git_blob)));
 ck("version complete body "+v.identity.git_blob,samePin(byBlob.get(v.identity.git_blob)?.identity,v.identity));
 if(v.disposition.exact_literal_path){const op=operations.get(v.disposition.exact_literal_path);ck("literal preserved version "+v.disposition.exact_literal_path,op&&samePin(op.after,v.identity));preserved++;}
 else{ck("only explicit original-boundary context",v.disposition.kind==="preexisting-original-base-context"&&v.disposition.retained_by_ancestry===true);ancestors++;}
}
ck("21 new originals and2ancestor contexts",preserved===21&&ancestors===2&&inventory.versions.length===23);
for(const op of O.operations){
 if(op.origin){const body=byBlob.get(op.origin.git_blob);ck("origin full identity "+op.path,body&&samePin(body.identity,op.origin));const c=commits.get(op.origin.commit);ck("origin exact original tree "+op.path,c&&c.tree.sha===op.origin.tree);}
 if(!op.origin||op.origin.git_blob!==op.after.git_blob){const r=[...records.values()].find(x=>x.path==="current/"+op.path);ck("authored after body "+op.path,!!r&&samePin(r.identity,op.after));}
}
let forward=0,inverse=0;
function apply(body,spans,label){let bytes=H.utf8(body);for(const [i,s]of spans.entries()){const old=H.utf8(s.before_text),add=H.utf8(s.after_text),at=s.offset_utf8;ck(label+" exact span "+i,Number.isSafeInteger(at)&&at>=0&&at+old.length<=bytes.length&&old.every((x,j)=>bytes[at+j]===x));const next=new Uint8Array(bytes.length-old.length+add.length);next.set(bytes.slice(0,at));next.set(add,at);next.set(bytes.slice(at+old.length),at+add.length);bytes=next;}return H.identity(bytes);}
for(const p of pairs.pairs){ck("whole pair preimage "+p.label,samePin(H.pin(p.before_body),p.before_identity));ck("whole pair afterimage "+p.label,samePin(H.pin(p.after_body),p.after_identity));ck("forward correspondence "+p.label,samePin(apply(p.before_body,p.forward_spans,p.label+" forward"),p.after_identity));ck("inverse correspondence "+p.label,samePin(apply(p.after_body,p.inverse_spans,p.label+" inverse"),p.before_identity));forward+=p.forward_spans.length;inverse+=p.inverse_spans.length;}
ck("three pairs and5spans each way",pairs.pairs.length===3&&forward===5&&inverse===5);
const physical=pairs.pairs[0],readme=operations.get("tools/README.md");ck("additive README original prefix",samePin(physical.before_identity,readme.before)&&samePin(physical.after_identity,readme.after)&&physical.after_body.startsWith(physical.before_body)&&physical.forward_spans.length===1);

let methodCount=0;
ck("eight exact live tools",calls.tools.length===8);
for(const t of calls.tools){const op=operations.get(t.path),body=byBlob.get(t.identity.git_blob);ck("live tool literal "+t.path,op&&samePin(op.after,t.identity)&&body&&samePin(H.pin(body.text),t.identity));const methods=[...body.text.matchAll(/^\s+def (test_[A-Za-z0-9_]+)\(/gm)].map(m=>m[1]);ck("exact static methods "+t.path,eq(methods,t.test_methods));methodCount+=methods.length;}
ck("29 static test methods",methodCount===29&&calls.test_method_count===29);
for(const c of calls.required_callers_and_inputs){let at=O.before_tree,dir="";for(const hop of c.chain){ck("caller tree "+c.path+" "+hop.directory,hop.tree===at&&hop.directory===dir);const e=current.get(at)?.find(x=>x.path===hop.entry.path);ck("caller exact tuple "+c.path+" "+hop.directory,e&&equalEntry(e,hop.entry));at=e.sha;dir=dir?dir+"/"+e.path:e.path;}ck("complete caller path "+c.path,dir===c.path&&equalEntry(c.chain[c.chain.length-1].entry,c.tuple)&&c.present===true);}
for(const [name,a]of Object.entries(calls.import_interfaces)){const b=byBlob.get(a.identity.git_blob);ck("interface whole body "+name,b&&samePin(H.pin(b.text),a.identity));for(const method of a.required)ck("required top-level interface "+name+"/"+method,new RegExp("^def "+method+"\\(","m").test(b.text));}
const wf=operations.get(calls.workflow.path),wb=byBlob.get(calls.workflow.identity.git_blob);
ck("workflow exact original",wf&&samePin(wf.after,calls.workflow.identity)&&wb&&samePin(H.pin(wb.text),calls.workflow.identity));
ck("workflow finite read-only",wb.text.includes("contents: read")&&wb.text.includes("timeout-minutes: 10")&&wb.text.includes("persist-credentials: false"));
ck("original check workflow literal",calls.current_verify_workflow.identity.git_blob==="c5d3cde57d34b91fe8bb9e4da559a85d17de1344"&&!operations.has(".github/workflows/verify.yml"));
const immutableDomains=["lean","reports","results","calculation","reproduction","research"];
for(const d of immutableDomains)ck("mathematical domain unchanged "+d,!O.operations.some(x=>x.path===d||x.path.startsWith(d+"/")));
ck("SOURCE actual remains null",S.actual_candidate===null&&O.actual_commit===null&&calls.actual_canonical_base===null);
ck("runtime claims remain unexecuted",Object.values(calls.runtime_status).every(x=>x===null));
ck("PR549 excluded",S.later_PR549_included===false);
return {schema:"p196-root301-Main30-independent-source-review-evidence-v1",source:H.pin(I.source),index:H.pin(I.index),overlay:H.pin(I.overlay),checks,summary:{checks:checks.length,passed:checks.length,failed:0,operations:25,adds:24,modifications:1,deletions:0,raw_directories:12,unchanged_boundaries:153,original_versions:23,literal_new_versions:21,ancestry_context_versions:2,complete_original_bodies:28,whole_correspondence_pairs:3,forward_spans:forward,inverse_spans:inverse,live_python_files:8,test_methods_statically_counted:29,prospective_files:39570},actual_candidate:null,python_execution:null,native_acceptance:null,publication:null};
};