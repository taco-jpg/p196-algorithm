"use strict";
module.exports=function checkBinding(I,H){
const checks=[],ok=(name,pass)=>checks.push({name,pass:!!pass}),P=JSON.parse,R=Object.fromEntries(I.references.map(r=>[r.id,r])),get=id=>R[id].text;
const sorted=v=>Array.isArray(v)?v.map(sorted):v&&typeof v==="object"?Object.fromEntries(Object.keys(v).sort().map(k=>[k,sorted(v[k])])):v,eq=(a,b)=>JSON.stringify(sorted(a))===JSON.stringify(sorted(b));
const b=P(get("binding:binding/ACTUAL_SOURCE_BINDING.json")),c=P(get("binding:binding/REVIEW_CONTRACT.json")),l=P(get("binding:binding/ACTUAL_GIT_LEAVES.json")),core=P(get("core_git_commit")),bound=P(get("binding_git_commit"));
ok("actual core full SHA",/^[a-f0-9]{40}$/.test(b.source_commit)&&core.sha===b.source_commit);
ok("actual core tree",core.tree.sha===b.source_tree&&core.tree.sha===l.source_tree);
ok("actual sole parent",core.parents.length===1&&core.parents[0].sha===b.source_parent);
ok("actual binding sole core parent",bound.parents.length===1&&bound.parents[0].sha===core.sha);
ok("source core authority",l.source_commit===core.sha&&eq(l.source_git_commit,core));
ok("complete17 current files",Object.keys(I.files).length===17&&Object.keys(b.whole_current_files).length===17&&Object.keys(l.leaves).length===17);
ok("complete actual leaves pin",eq(H(get("binding:binding/ACTUAL_GIT_LEAVES.json")),b.actual_git_leaves_pin));
for(const [name,text]of Object.entries(I.files)){
const record=b.whole_current_files[name],row=l.leaves[name],pin=H(text),leaf=row.path_proof.at(-1).entry;
ok("current source identity "+name,record.commit===core.sha&&record.path===I.prefix+"/"+name&&eq(pin,{bytes:record.bytes,sha256:record.sha256,git_blob:record.git_blob}));
ok("actual current leaf "+name,row.path===record.path&&leaf.type==="blob"&&leaf.mode==="100644"&&leaf.sha===pin.git_blob&&leaf.size===pin.bytes);
let expected=core.tree.sha,path="";let valid=true;
for(const step of row.path_proof){const tree=l.tree_metadata[step.tree];valid&&=step.tree===expected&&tree.sha===step.tree&&tree.truncated===false&&tree.tree.some(e=>eq(e,step.entry));path=path?path+"/"+step.entry.path:step.entry.path;expected=step.entry.sha;}
ok("complete tree path "+name,valid&&path===record.path);
}
const original=P(I.files["REVIEW_CONTRACT.json"]);
ok("bound actual source contract",c.reviewed_source_commit===core.sha&&c.source_tree===core.tree.sha);
for(const k of ["receiver_pin","validator_pin","workflow_pin","prepared_plan_pin","report_schema","report_directory","required_report_fields","required_findings","author"])ok("contract field literal "+k,eq(c[k],original[k]));
for(const [role,file]of [["receiver","receive_originals.py"],["validator","validate_originals.py"],["workflow","workflow_candidate.yml.txt"],["prepared_plan","RECEIVE_PLAN.json"],["review_contract","REVIEW_CONTRACT.json"]])ok("binding current pin "+role,eq(b[role],H(I.files[file])));
ok("binding exact scope",eq(b.scope,{groups:1,providers:1,endpoints:5,members:10,receipts:3,historical_context:132}));
ok("binding author matches exclusion",b.source_author==="Serotine134 /root/verification_access"&&b.source_author===c.author);
ok("binding zero action boundary",Object.values(b.actions).every(v=>v===0));
return{schema:"p196-zero-arm-incoming-receiver-binding-checks-v1",status:checks.every(x=>x.pass)?"PASS":"FAIL",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks};
};
