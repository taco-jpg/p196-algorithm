return function review(H,T,inputRaw,rawByRole){
"use strict";
const input=JSON.parse(inputRaw),checks=[],eq=(a,b)=>JSON.stringify(norm(a))===JSON.stringify(norm(b));
function norm(x){return Array.isArray(x)?x.map(norm):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,norm(x[k])])):x;}
function need(ok,label){if(!ok)throw Error(label);checks.push(label);}
const raws={},values={};
for(const [role,pin] of Object.entries(input.records)){
 const raw=rawByRole[role];need(typeof raw==="string","whole body "+role);
 need(eq(H.pin(raw),pin),"whole identity "+role);raws[role]=raw;values[role]=JSON.parse(raw);
}
const s=values.selection,a=values.actual,f=values.fresh,src=values["author-source"],carried=values["author-result"];
need(s.base.commit==="87f0c5be3046e35a4a7f202727fdaf91cff16d18"&&s.base.tree==="0b488f4285a6781f3c91e6de8d654d9066527551"&&s.base.files===593,"exact base");
need(a.actual.commit==="61870a24081a940b9bb119c6ec5d038707570518"&&a.actual.tree==="db596516ab9496999a0efef39b208da19bfc406d"&&a.actual.files===596,"exact actual");
need(eq(a.base,s.base),"base join");
need(eq(a.source,H.pin(raws.selection))&&eq(a.author_source,H.pin(raws["author-source"])),"selection/source join");
need(eq(a.Root_replay,H.pin(raws["author-result"]))&&eq(s.root_replay,a.Root_replay),"carried replay join");
need(carried.conditions===287&&carried.status==="PASS_SOURCE_ONLY","carried source287");
need(eq(s.source,a.author_source)&&eq(s.operations,src.proposal.changes)&&eq(a.operations,s.operations),"exact three source-owned additions");
need(eq(a.changes,{A:3,M:0,R:0,D:0})&&s.operations.length===3,"finite 3A domain");
const bodies={};
for(const rec of src.records){need(eq(H.pin(rec.complete_utf8),rec.identity),"source inline whole "+rec.role);bodies[rec.role]=rec.complete_utf8;}
const paths={".github/public-p196-catalog-measurement/measure_catalog_output_sizes.py":"measurement-helper",
".github/public-p196-catalog-measurement/config.json":"measurement-config",
".github/workflows/measure-public-p196-catalog.yml":"measurement-workflow"};
need(eq(Object.keys(paths).sort(),s.operations.map(x=>x.path).sort()),"exact path domain");
const after=a.complete_after_files,before={...after};
need(after&&typeof after==="object"&&!Array.isArray(after)&&Object.keys(after).length===596,"complete596 matrix");
for(const [path,v]of Object.entries(after)){
 need(typeof path==="string"&&!path.startsWith("/")&&!path.split("/").some(x=>["",".",".."].includes(x))&&!path.includes("\\")&&!path.includes("\0"),"safe matrix path "+path);
 need(eq(Object.keys(v).sort(),["mode","sha","size","type"]),"exact matrix tuple "+path);
 need(v.mode==="100644"&&v.type==="blob"&&/^[0-9a-f]{40}$/.test(v.sha)&&Number.isSafeInteger(v.size)&&v.size>=0,"typed matrix tuple "+path);
}
for(const op of s.operations){
 need(op.kind==="A"&&op.mode==="100644"&&eq(op.identity,H.pin(bodies[paths[op.path]])),"exact operation "+op.path);
 need(eq(after[op.path],{mode:"100644",type:"blob",sha:op.identity.git_blob,size:op.identity.bytes}),"actual operation leaf "+op.path);
 delete before[op.path];
}
need(Object.keys(before).length===593&&a.unchanged_prior_files===593&&s.preserved_all_prior_files===593,"exact593 inverse leaves");
function forest(files,label){
 const dirs=new Map([["",[]]]);
 for(const [p,v]of Object.entries(files)){
  const parts=p.split("/");for(let i=1;i<parts.length;i++){const q=parts.slice(0,i).join("/");if(!dirs.has(q))dirs.set(q,[]);}
  const parent=parts.slice(0,-1).join("/");dirs.get(parent).push({path:parts.at(-1),...v});
 }
 const result={};
 for(const p of [...dirs.keys()].sort((a,b)=>b.split("/").length-a.split("/").length||b.length-a.length)){
  const entries=dirs.get(p);need(new Set(entries.map(x=>x.path)).size===entries.length,"unique directory "+label+":"+p);
  const sha=T(H,entries).sha;result[p]={sha,entries};
  if(p){const parts=p.split("/");dirs.get(parts.slice(0,-1).join("/")).push({path:parts.at(-1),mode:"040000",type:"tree",sha});}
 }
 return result;
}
const af=forest(after,"after"),bf=forest(before,"before");
need(af[""].sha===a.actual.tree&&bf[""].sha===a.base.tree,"complete native forward/inverse roots");
const delta=Object.keys(af).filter(p=>!bf[p]||af[p].sha!==bf[p].sha).sort();
need(eq(delta,["",".github",".github/public-p196-catalog-measurement",".github/workflows"]),"exact four changed directories");
need(Object.keys(bf).every(p=>af[p]),"no directory deletion");
const providers={};
for(const p of f.providers){need(eq(H.pin(p.complete_provider_utf8),p.identity),"fresh whole "+p.role);need(!providers[p.role],"fresh unique "+p.role);providers[p.role]=JSON.parse(p.complete_provider_utf8);}
need(Object.keys(providers).length===9,"nine fresh providers");
function proj(v){return v.map(e=>({path:e.path,mode:e.mode,type:e.type,sha:e.sha,...(e.type==="blob"?{size:e.size}:{})})).sort((a,b)=>a.path<b.path?-1:a.path>b.path?1:0);}
for(const side of ["before","after"]){
 const ff=side==="before"?bf:af,commit=providers["commit-"+side],selected=side==="before"?a.base:a.actual;
 need(commit.sha===selected.commit&&commit.tree.sha===selected.tree,"fresh commit/root "+side);
 if(side==="after")need(eq(commit.parents.map(x=>x.sha),[a.base.commit]),"sole actual parent");
 for(const d of s.complete_changed_native_directories){
  if(side==="before"&&!d.before)continue;
  const p=providers[side+":"+d.path],expected=side==="before"?d.before:d.sha;
  need(p.sha===expected&&p.truncated===false,"fresh complete tree "+side+":"+d.path);
  need(T(H,p.tree).sha===p.sha&&p.sha===ff[d.path].sha,"native hash "+side+":"+d.path);
  need(eq(proj(p.tree),proj(ff[d.path].entries)),"complete typed entries "+side+":"+d.path);
 }
}
for(const d of a.complete_changed_native_directories){need(eq(H.pin(d.provider.complete_provider_utf8),d.provider.identity),"author provider whole "+d.path);need(eq(JSON.parse(d.provider.complete_provider_utf8),d.provider.parsed),"author provider parse "+d.path);need(eq(d.provider.parsed,providers["after:"+d.path]),"fresh/author directory join "+d.path);}
need(eq(JSON.parse(a.commit.complete_provider_utf8),providers["commit-after"])&&eq(H.pin(a.commit.complete_provider_utf8),a.commit.identity),"fresh/author complete commit");
for(const [p,v]of Object.entries(before))need(eq(after[p],v),"literal prior leaf "+p);
const cfg=JSON.parse(bodies["measurement-config"]),wf=bodies["measurement-workflow"];
for(const [name,pin]of Object.entries(cfg.control_pins)){
 const p=name==="measure_catalog_output_sizes.py"?".github/public-p196-catalog-measurement/"+name:".github/public-p196-reconcile/"+name;
 need(eq(after[p],{mode:"100644",type:"blob",sha:pin.git_blob,size:pin.bytes}),"exact runtime control custody "+name);
}
const native=Object.keys(before).filter(p=>p.startsWith(".github/public-p196-canonical-delta/")||p===".github/workflows/verify-public-p196-canonical-delta.yml");
need(native.length===10,"ten corrected canonical52 controls");
for(const p of native)need(eq(before[p],after[p]),"literal corrected52 "+p);
need(wf.includes("permissions:\n  contents: read")&&wf.includes("persist-credentials: false"),"read-only checkout");
need(wf.includes("paths:\n      - '.github/public-p196-catalog-measurement/**'\n      - '.github/workflows/measure-public-p196-catalog.yml'"),"narrow independent trigger");
need(cfg.commands.length===6&&cfg.commands[0].argv.at(-1).includes("suite.countTestCases()==108"),"six commands / literal108 gate");
need(cfg.target.commit==="0d4fd0cc34071efcd228e320e540b9988a424251"&&cfg.target.tree==="2dd0c843e09bac501fdcbacff8d8b4275f1855fd","unchanged exact diagnostic physical snapshot");
need(cfg.remote_writes===false&&cfg.source_review.Root_authority===null,"no runtime write authority");
need(a.ref_writes===0&&a.actual_measurements===null&&a.native_acceptance===null&&s.actual_sizes===null&&s.original_endpoint_requests===0,"pending runtime / no endpoint claims");
need(!cfg.commands.some(c=>c.argv.some(x=>typeof x==="string"&&x.includes("publish_public_outputs.py"))),"no output publisher invocation");
return {schema:"p196.independent.catalog-measurement.actual-review.v1",status:"PASS_ACTUAL_SCOPE_ONLY",
input:H.pin(inputRaw),selection:H.pin(raws.selection),actual:H.pin(raws.actual),fresh:H.pin(raws.fresh),
conditions:checks.length,checks,base:a.base,target:a.actual,
changes:{A:3,M:0,D:0},literal_prior_files:593,
native_directory_counts:{before:Object.keys(bf).length,after:Object.keys(af).length},
whole_inverse:{root:bf[""].sha,before_matrix:before},
complete_forward_directory_hashes:Object.fromEntries(Object.entries(af).map(([p,v])=>[p,v.sha])),
complete_inverse_directory_hashes:Object.fromEntries(Object.entries(bf).map(([p,v])=>[p,v.sha])),
source287:"Carried exact sealed source result; source author scope is separate from this independent Root actual-tree review.",
canonical52_controls:native,Python_models:null,catalog_payload_sizes:null,complete_39_acceptance:null,
original_endpoint_requests:0,ref_writes:0,qualification:"All593 predecessor leaves and all10 corrected52 controls are literal. Only the three sealed diagnostic source additions are admitted. No runtime result, native acceptance, generated-output publication or new origin-profile selection is supplied."};
};