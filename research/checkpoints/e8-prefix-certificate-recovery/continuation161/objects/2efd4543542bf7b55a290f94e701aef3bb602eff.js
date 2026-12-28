(function verifyLeading716Native02Whole(I,B,H,G){
"use strict";const checks=[],add=(id,ok,detail=null)=>checks.push({id,status:ok?"PASS":"FAIL",detail}),eq=(a,b)=>JSON.stringify(H.canon(a))===JSON.stringify(H.canon(b)),txt=p=>{const k=typeof p==="string"?p:p.git_blob;if(!B[k])throw Error("missing ordinary body "+k);return B[k].text;},js=p=>JSON.parse(txt(p)),pin=s=>G.textPin(s),P=I.pins;
for(const[k,p]of Object.entries(P))add("input:"+k,eq(pin(txt(p)),p),p);
const M=js(P.fresh_metadata),oldP=js(P.historical_packet),newP=js(P.packet),rt=js(P.runtime),manifest=js(P.manifest),custody=js(P.custody),author=js(P.author),whole=js(P.author_whole),pub=js(P.original_publication),graft=js(P.original_audit),correction=js(P.origin_correction);
for(const[sha,t]of Object.entries(M.trees))add("canonical_complete_tree:"+sha,t.sha===sha&&t.truncated===false&&Array.isArray(t.tree)&&G.treeHash(t.tree)===sha);
function resolve(root,path){let sha=root,e=null;for(const bit of path.split("/")){const t=M.trees[sha];if(!t)return null;e=t.tree.find(x=>x.path===bit);if(!e)return null;sha=e.sha;}return e;}
const roots={ROOT159:["94723a897214b7340c2a12bdad8d52e01f45889a","ea5a4b827e1659cb3cd35a31ebcd13b6b65f6ec1"],historical:["325ff7c33597cdcc567b0e893cdd98b93d94999c","7e9e2bed90d22bea9b810d041339f6e00954d403"],current:["b523effa299570330ab13858a8b0543d50b0f47d","421644f2d8cc26fe6d0f179af80935a02df8667c"]};
const rootCommit=M.commits[roots.ROOT159[0]],hCommit=M.commits.historical,cCommit=M.commits.current;
add("commit:fixed_ROOT159",rootCommit.sha===roots.ROOT159[0]&&rootCommit.tree.sha===roots.ROOT159[1]);
add("commit:historical_sole_parent",hCommit.sha===roots.historical[0]&&hCommit.tree.sha===roots.historical[1]&&eq(hCommit.parents.map(x=>x.sha),[roots.ROOT159[0]]));
add("commit:current_sole_parent",cCommit.sha===roots.current[0]&&cCommit.tree.sha===roots.current[1]&&eq(cCommit.parents.map(x=>x.sha),[roots.historical[0]]));
const historicalExpected=oldP.author_files.members.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.pin.git_blob,size:x.pin.bytes,ordinary:true}));
historicalExpected.push({path:oldP.identity.checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:P.historical_packet.git_blob,size:P.historical_packet.bytes,ordinary:true});
for(const a of oldP.author_files.opaque_existing_aliases)historicalExpected.push({path:a.path,mode:"100644",type:"blob",sha:a.pin.git_blob,size:a.pin.bytes,ordinary:false});
for(const a of oldP.author_files.audited_existing_grafts)historicalExpected.push({path:a.path,mode:"040000",type:"tree",sha:a.tree,ordinary:false,graft:true});
const currentExpected=newP.metadata_revision.metadata_only_additions.map(x=>({path:x.path,mode:x.mode,type:x.type,sha:x.pin.git_blob,size:x.pin.bytes,ordinary:true}));
currentExpected.push({path:newP.metadata_revision.current_checkpoint+"/PACKET.json",mode:"100644",type:"blob",sha:P.packet.git_blob,size:P.packet.bytes,ordinary:true},{path:newP.metadata_revision.current_checkpoint+"/EXACT_PACKET_INVERSE.json",mode:"100644",type:"blob",sha:P.packet_inverse.git_blob,size:P.packet_inverse.bytes,ordinary:true});
function checkOverlay(label,o,expected,nodesExpected){
 const ex=new Map(expected.map(x=>[x.path,x])),rows=new Map(o.nodes.map(x=>[x.path,x]));
 add(label+":expected_unique",expected.length===ex.size);add(label+":node_count",o.nodes.length===nodesExpected);add(label+":no_collection_failures",o.failures.length===0);add(label+":change_count",o.changes.length===expected.length);
 for(const n of o.nodes){
  const a=M.trees[n.after],b=n.before?M.trees[n.before]:null;add(label+":node_roots:"+n.path,!!a&&(!n.before||!!b));
  const bm=new Map((b?.tree||[]).map(x=>[x.path,x])),am=new Map(a.tree.map(x=>[x.path,x]));
  if(n.path==="")add(label+":root_binding",n.before===o.base_tree&&n.after===o.after_tree);
  else {const bits=n.path.split("/"),name=bits.pop(),parent=rows.get(bits.join("/")),pe=parent?M.trees[parent.after].tree.find(x=>x.path===name):null;add(label+":parent_link:"+n.path,!!pe&&pe.type==="tree"&&pe.sha===n.after);}
  for(const[name,be]of bm){const ae=am.get(name),p=n.path?n.path+"/"+name:name;add(label+":no_delete:"+p,!!ae);if(ae&&be.sha===ae.sha)add(label+":unchanged_entry:"+p,be.mode===ae.mode&&be.type===ae.type&&be.size===ae.size);}
  for(const[name,ae]of am){const be=bm.get(name),p=n.path?n.path+"/"+name:name;if(be&&be.sha===ae.sha&&be.type===ae.type&&be.mode===ae.mode)continue;const e=ex.get(p);
   if(e){add(label+":exact_added_leaf:"+p,!be&&ae.mode===e.mode&&ae.type===e.type&&ae.sha===e.sha&&(e.size===undefined||ae.size===e.size));if(e.ordinary)add(label+":full_leaf_bytes:"+p,!!B[e.sha]&&G.textPin(B[e.sha].text).git_blob===e.sha&&H.utf8(B[e.sha].text).length===e.size);}
   else {const child=rows.get(p);add(label+":only_expected_directory_change:"+p,ae.type==="tree"&&ae.mode==="040000"&&!!child&&child.after===ae.sha&&child.before===(be?.sha||null));}
  }
 }
 for(const e of expected){const c=o.changes.find(x=>x.path===e.path);add(label+":inventory_complete:"+e.path,!!c&&c.before===null&&c.after.sha===e.sha&&c.after.type===e.type);}
}
checkOverlay("historical",M.overlays.historical,historicalExpected,14);checkOverlay("current",M.overlays.current,currentExpected,6);
add("scope:historical92_opaque1_graft1",historicalExpected.filter(x=>x.ordinary).length===92&&historicalExpected.filter(x=>x.type==="blob"&&!x.ordinary).length===1&&historicalExpected.filter(x=>x.graft).length===1);
add("scope:14_metadata_only",currentExpected.length===14&&currentExpected.every(x=>x.path.startsWith(newP.metadata_revision.current_checkpoint+"/")&&!/\.(py|lean|yml|bundle)$/.test(x.path)));
for(const x of oldP.author_files.members){const e=resolve(roots.current[1],x.path);add("retained_historical:"+x.path,!!e&&e.sha===x.pin.git_blob&&e.size===x.pin.bytes);}
for(const x of newP.author_files.members){const e=resolve(roots.current[1],x.path);add("selected_current:"+x.path,!!e&&e.sha===x.pin.git_blob&&e.size===x.pin.bytes);}
const oldRT=js(P.historical_runtime);
for(let i=0;i<rt.paths.length;i++){const x=rt.paths[i],old=oldRT.paths[i],e=resolve(roots.current[1],x.path);add("runtime:exact_current:"+x.path,!!e&&e.type==="blob"&&e.mode==="100644"&&e.sha===x.pin.git_blob&&e.size===x.pin.bytes);add("runtime:unchanged_identity:"+x.path,x.path===old.path&&eq(x.pin,old.pin));if(!x.opaque)add("runtime:ordinary_full:"+x.path,eq(pin(txt(x.pin)),x.pin));}
add("runtime:exact87",rt.paths.length===87);
for(const r of M.resolutions.baseline){const e=resolve(r.root,r.path);add("baseline_deployed:"+r.path,!!e&&eq(e,r.entry));}
const prefix=graft.prefix,original=Object.fromEntries(pub.files.map(f=>[f.path,f]));
const graftE=resolve(roots.current[1],prefix);add("graft:fresh_candidate_link",!!graftE&&graftE.type==="tree"&&graftE.sha===graft.recursive.sha);
const entries=graft.recursive.tree,dirs=[{path:"",sha:graft.recursive.sha},...entries.filter(e=>e.type==="tree")];
for(const d of dirs){const pref=d.path?d.path+"/":"",direct=entries.filter(e=>e.path.startsWith(pref)&&!e.path.slice(pref.length).includes("/")).map(e=>({...e,path:e.path.slice(pref.length)}));add("graft:complete_canonical:"+d.path,G.treeHash(direct)===d.sha);}
add("graft:35nodes393files",dirs.length===35&&entries.filter(e=>e.type==="blob").length===393);
for(const e of entries.filter(e=>e.type==="blob")){const f=original[prefix+"/"+e.path];add("graft:publication_leaf:"+e.path,!!f&&f.git_blob_sha===e.sha&&f.bytes===e.size);}
for(const a of rt.paths.filter(x=>x.origin_path)){const f=original[a.origin_path];add("corrected_origin:"+a.path,!!f&&f.git_blob_sha===a.pin.git_blob&&f.bytes===a.pin.bytes&&f.sha256===a.pin.sha256);}
function at(x,ks){for(const k of ks){if(x===null||typeof x!=="object"||!Object.prototype.hasOwnProperty.call(x,k))return{exists:false};x=x[k];}return{exists:true,value:x};}
function put(x,ks,v,present){if(!ks.length)return v;let a=x;for(const k of ks.slice(0,-1))a=a[k];if(present)a[ks.at(-1)]=v;else delete a[ks.at(-1)];return x;}
function jsonInv(label,d){let x=JSON.parse(txt(d.before));for(let i=0;i<d.groups.length;i++){const g=d.groups[i],p=Array.isArray(g.path)?g.path:g.path.split(".").filter(Boolean),a=at(x,p);add(label+":before:"+i,a.exists===(g.before_exists!==false)&&(!a.exists||eq(a.value,g.before)));x=put(x,p,g.after,g.after_exists!==false);}add(label+":whole_forward",JSON.stringify(x,null,2)+"\n"===txt(d.after));let y=JSON.parse(txt(d.after));for(let i=d.groups.length-1;i>=0;i--){const g=d.groups[i],p=Array.isArray(g.path)?g.path:g.path.split(".").filter(Boolean),a=at(y,p);add(label+":after:"+i,a.exists===(g.after_exists!==false)&&(!a.exists||eq(a.value,g.after)));y=put(y,p,g.before,g.before_exists!==false);}add(label+":whole_reverse",JSON.stringify(y,null,2)+"\n"===txt(d.before));}
jsonInv("one_origin_field",correction.exact_metadata_inverse);add("one_origin_field:single",correction.exact_metadata_inverse.groups.length===1&&eq(correction.exact_metadata_inverse.groups[0].path,["paths",79,"origin_path"]));
jsonInv("metadata_inverse_fix",js(P.metadata_inverse_correction).inverse);jsonInv("complete_packet",js(P.packet_inverse).inverse);
const v=js(P.verifier_inverse);let text=txt(v.before);for(const d of v.changes){add("strengthened_guard:unique",text.split(d.before).length-1===d.occurrences);text=text.split(d.before).join(d.after);}add("strengthened_guard:whole_forward",text===txt(v.after));for(const d of [...v.changes].reverse())text=text.split(d.after).join(d.before);add("strengthened_guard:whole_reverse",text===txt(v.before));
add("metadata:no_source_executable_edits",correction.source_bytes_changed===0&&correction.executable_bytes_changed===0&&correction.workflow_bytes_changed===0&&correction.resource_limit_changes===0);
for(const[k,p]of Object.entries(oldP.current))if(["wrapper","outer_plan","workflow","config","control_API","source_bindings","call_contract","control_inverse","generator"].includes(k))add("current_executable_or_source_unchanged:"+k,eq(p,newP.current[k]));
let bytes=0;const unique=new Set,paths=new Set;for(const x of manifest.primary_payloads){const got=pin(txt(x.pin));add("author_full_payload:"+x.path,eq(got,x.pin)&&x.complete_UTF8_body_verified&&x.protected_body_read===false);bytes+=got.bytes;unique.add(got.git_blob);paths.add(x.path);}
add("author_manifest:complete_count",manifest.primary_payload_count===109&&manifest.primary_payloads.length===109&&paths.size===109);add("author_manifest:complete_bytes",bytes===14727707&&bytes===manifest.primary_payload_bytes&&unique.size===manifest.unique_blob_count);
for(const k of ["candidate","tree"])add("author_custody:"+k,manifest[k]===(k==="candidate"?roots.current[0]:roots.current[1])&&custody[k]===manifest[k]);
add("author_custody:binding",eq(custody.manifest,P.manifest)&&eq(custody.author,P.author)&&eq(custody.whole,P.author_whole)&&eq(custody.readbacks,P.author_readbacks)&&eq(custody.current_packet,P.packet)&&eq(custody.current_runtime,P.runtime));
add("author_custody:source_pending",custody.source_compiled===false&&custody.actual_native_result===null&&author.source_compiled===false&&author.actual_native_result===null);
add("author_custody:zero_actions",["original_requests","ownlog_requests","opaque_body_reads","LOCAL_remote_gets","compiler_invocations","checker_invocations","ref_actions","runtime_actions"].every(k=>custody[k]===0)&&custody.root_exclusive_activation===true);
add("author_whole:selected",whole.candidate===roots.current[0]&&whole.tree===roots.current[1]&&whole.sole_parent===roots.historical[0]&&eq(whole.selected_packet,P.packet)&&eq(whole.selected_runtime,P.runtime));
const failures=checks.filter(x=>x.status==="FAIL");return{schema:"p196.e8-leading716-native02-independent-whole-custody-checks.v1",status:failures.length?"ISSUES_IDENTIFIED":"PASS",checks,pass:checks.length-failures.length,fail:failures.length,failures,counts:{historical_nodes:14,historical_ordinary_additions:92,historical_opaque_aliases:1,historical_original_grafts:1,current_metadata_nodes:6,current_metadata_additions:14,runtime_leaves:87,original_graft_files:393,original_graft_nodes:35,primary_payloads:109,primary_payload_bytes:bytes},actions:{original_downloads:0,ownlog_requests:0,opaque_body_reads:0,LOCAL_gets:0,compiler_calls:0,runtime_calls:0,ref_actions:0},source_compiled:false,native_result:null};
})