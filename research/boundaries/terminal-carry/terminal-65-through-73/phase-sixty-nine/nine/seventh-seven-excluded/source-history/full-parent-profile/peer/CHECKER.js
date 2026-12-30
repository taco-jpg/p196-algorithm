const sha256Text = function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");};
const sha1Text = function sha1Text(t){
 const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;
 a.push(128);while(a.length%64!==56)a.push(0);
 const bits=n*8;for(let i=7;i>=0;i--)a.push(Math.floor(bits/2**(8*i))&255);
 let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
 const rol=(x,n)=>(x<<n)|(x>>>(32-n));
 for(let off=0;off<a.length;off+=64){
  const w=new Array(80);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);
  let A=h0,B=h1,C=h2,D=h3,E=h4;
  for(let i=0;i<80;i++){let f,k;if(i<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(i<40){f=B^C^D;k=0x6ed9eba1;}else if(i<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}const v=(rol(A,5)+f+E+k+w[i])|0;E=D;D=C;C=rol(B,30);B=A;A=v;}
  h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
 }
 return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
};
const gitBlobText = raw=>sha1Text("blob "+unescape(encodeURIComponent(raw)).length+"\0"+raw);
const parseLeanText = function parseLeanText(raw,module,pin){
 const sha=sha256Text,git=gitBlobText;
 const starts=[...raw.matchAll(/^(?:(?:private|protected|noncomputable)\s+)*(?:def|abbrev|theorem|lemma|structure|instance)\s+[^\s(:]+/gm)];
 return starts.map((m,i)=>{
  const start=m.index,upper=i+1<starts.length?starts[i+1].index:raw.length;
  let block=raw.slice(start,upper);
  const stop=block.search(/^(?:#print\b|end\b|namespace\b|elab\b)/m);if(stop>=0)block=block.slice(0,stop);
  const full=block.trimEnd()+"\n";
  const head=full.match(/^(?:(private|protected|noncomputable)\s+)*(def|abbrev|theorem|lemma|structure|instance)\s+([^\s(:]+)/);
  const kind=head[2],name=head[3];
  const before=raw.slice(0,start),ns=[...before.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]).at(-1)||"";
  const type=kind==="structure"?full.trimEnd():full.slice(0,full.indexOf(":=")>=0?full.indexOf(":="):full.length).trimEnd();
  const identity={git_blob:git(full),bytes:unescape(encodeURIComponent(full)).length,sha256:sha(full),kind:"VIRTUAL_CONTENT_ID_FULL_BODY_EMBEDDED"};
  return {module,name,qualified_name:ns?ns+"."+name:name,kind,visibility:/^private\s/.test(full)?"private":"public",full_type:type,full_declaration:full,source:pin,declaration_identity:identity,source_start_utf16:start};
 });
};


const checks=[];function ck(id,ok,detail=null){checks.push({id,ok:!!ok,detail});}
function samePin(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function identity(id,raw,p){ck(id+".git",gitBlobText(raw)===p.git_blob);ck(id+".bytes",unescape(encodeURIComponent(raw)).length===p.bytes);ck(id+".sha256",sha256Text(raw)===p.sha256);}
const A=INPUT.api,whole=new Map([...A.subjects,...A.retained_whole_sources].map(s=>[s.module,s]));
const own=new Map(A.subjects.map(s=>[s.module,s]));
const parent=new Map(INPUT.independent_parent_sources.map(s=>[s.module,s]));
const accepted=new Map(INPUT.accepted_projection.map(s=>[s.module,s]));
const selected=new Map(INPUT.frozen_selection.subjects.map(s=>[s.module,s]));
const consumed=new Set(INPUT.consumed_source_ids),nodes=new Map(A.import_closure.topological_modules.map(s=>[s.module,s]));
const pos=new Map(A.import_closure.topological_modules.map((s,i)=>[s.module,i]));
for(const s of whole.values()){
 identity("source."+s.module,s.full_source,s.source);
 ck("source."+s.module+".imports",JSON.stringify([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)))===JSON.stringify(s.imports));
 ck("source."+s.module+".closure",samePin(s.source,nodes.get(s.module)?.source));
 if(parent.has(s.module))ck("parent."+s.module+".exact_whole",s.full_source===parent.get(s.module).full_source);
}
function declaration(d,s,id){
 ck(id+".slice",s.full_source.slice(d.start_utf16,d.end_utf16)===d.full_declaration);
 ck(id+".header_nonempty",typeof d.header==="string"&&d.header.length>0&&d.full_declaration.startsWith(d.header));
 ck(id+".full_body_nonempty",typeof d.full_declaration==="string"&&d.full_declaration.length>0);
 ck(id+".name",d.kind==="elab"?d.full_declaration.includes('"'+d.name+'"'):new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*"+d.kind+"\\s+"+d.name+"(?:\\s|\\(|:)").test(d.full_declaration));
 ck(id+".visibility",d.private===/^private\s/.test(d.full_declaration));
 ck(id+".module",d.module===s.module);
}
for(const s of A.subjects){
 for(const d of s.declarations)declaration(d,s,"own."+d.namespace+"."+d.name);
 const parsed=parseLeanText(s.full_source,s.module,s.source);
 ck("own."+s.module+".complete_declarations",parsed.length===s.declarations.length);
 const ns=s.full_source.match(/^namespace (\S+)/m)[1];
 const audits=s.full_source.split("\n").filter(l=>l.startsWith("#print axioms ")).map(l=>ns+"."+l.slice(14));
 ck("own."+s.module+".ordered_audits",JSON.stringify(audits)===JSON.stringify(s.audits));
 ck("own."+s.module+".index",samePin(s.source,INPUT.index.subjects.find(x=>x.module===s.module)?.source));
 ck("own."+s.module+".unconsumed",!consumed.has(s.source.git_blob));
 ck("own."+s.module+".outside59",!selected.has(s.module));
 ck("own."+s.module+".no_forbidden",! /\b(sorry|admit|axiom|unsafe|native_decide|run_tac)\b/.test(s.full_source));
}
for(const c of A.exact_called_contracts){
 const s=whole.get(c.module);ck("called."+c.module+"."+c.declaration.name+".source",samePin(c.source,s?.source));
 if(s)declaration(c.declaration,s,"called."+c.module+"."+c.declaration.name);
}
for(const a of A.private_bindings){
 const local=whole.get(a.local_declaration.module),elab=whole.get(a.elaborator.module),target=whole.get(a.target_declaration.module);
 ck("private."+a.local_name+".local_source",samePin(local?.source,a.local_source));
 ck("private."+a.local_name+".elab_source",samePin(elab?.source,a.elaborator_source));
 ck("private."+a.local_name+".target_source",samePin(target?.source,a.target_source));
 declaration(a.local_declaration,local,"private."+a.local_name+".local");
 declaration(a.elaborator,elab,"private."+a.local_name+".elab");
 declaration(a.target_declaration,target,"private."+a.local_name+".target");
 ck("private."+a.local_name+".target_name",a.elaborator.full_declaration.includes(a.target_declaration.namespace+"."+a.target_declaration.name));
}
for(const n of nodes.values()){
 const ref=own.get(n.module)||selected.get(n.module)||accepted.get(n.module)||parent.get(n.module);
 ck("node."+n.module+".identity",samePin(n.source,ref?.source));
 ck("node."+n.module+".imports",JSON.stringify(n.imports)===JSON.stringify(ref?.imports));
 const status=own.has(n.module)?"NEW_SOURCE_ONLY_UNCOMPILED_OUTSIDE_NATIVE59":selected.has(n.module)?"FROZEN_NATIVE59_SOURCE_OUTCOME_UNOBSERVED":accepted.has(n.module)?"ACCEPTED_CANONICAL1022_RESTORE_ONLY":"CLOSED_SOURCE_PEER_OUTSIDE_NATIVE59";
 ck("node."+n.module+".status",n.status===status);
 if(!accepted.has(n.module))ck("node."+n.module+".unconsumed",!consumed.has(n.source.git_blob));
}
for(const e of A.import_closure.edges){
 ck("edge."+e.source+"."+e.target+".declared",nodes.get(e.source)?.imports.includes(e.target));
 ck("edge."+e.source+"."+e.target+".resolved",["Std","Lean"].includes(e.target)||nodes.has(e.target));
 ck("edge."+e.source+"."+e.target+".ordered",["Std","Lean"].includes(e.target)||pos.get(e.target)<pos.get(e.source));
}
ck("closure.modules",nodes.size===563);ck("closure.edges",A.import_closure.edges.length===1208);
ck("closure.registry_pin",samePin(A.import_closure.baseline_registry1022,INPUT.independent_parent_boundary.registry));
ck("closure.consumption_pin",samePin(A.import_closure.frozen_native59_consumption,INPUT.independent_parent_boundary.consumption));
ck("closure.selection_pin",samePin(A.import_closure.frozen_native59_selection,INPUT.frozen_selection_pin));
ck("parent.peer",samePin(A.closed_parent_peer.pin,INPUT.closed_parent_peer_pin));
const actual=A.subjects[1],full=A.full_witness_binding;
const ownProfile=actual.declarations.find(d=>d.name==="OriginalProfile");
const parentActual=whole.get("P196.W20ScalarT240.Terminal65EightSeventhIncomingActual");
const parentProfile=parseLeanText(parentActual.full_source,parentActual.module,parentActual.source).find(d=>d.name==="OriginalProfile");
const binders=d=>d.slice(d.indexOf("("),d.indexOf(": Prop")).trim();
ck("witnesses.binders",binders(ownProfile.header)===binders(parentProfile.full_declaration));
const names=[...ownProfile.header.matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/)).filter(n=>!["width","base"].includes(n));
ck("witnesses105.count",names.length===105&&full.count===105);
ck("witnesses105.order",JSON.stringify(names)===JSON.stringify(full.ordered_names));
ck("witnesses105.prior",ownProfile.full_declaration.includes("prior : "+full.full_parent_profile_application));
const publicDecl=actual.declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_not_seven_profile");
const parentDecl=parseLeanText(parentActual.full_source,parentActual.module,parentActual.source).find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh65_profile");
const caller=h=>h.slice(h.indexOf("\n")+1,h.indexOf("\n    ∃"));
ck("caller.original",caller(publicDecl.header)===caller(parentDecl.full_type));
ck("caller.profile_header",publicDecl.header===full.public_full_profile_header);
ck("caller.cut_header",actual.declarations.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_not_seven").header===full.public_cut_header);

const raw=actual.full_source;
for(const [name,literal] of [
 ["width_internal","old.columns.width_seven"],
 ["source69same","simpa only [s9] using col.q69"],
 ["source70same","simpa only [u9] using col.q70"],
 ["source71same","simpa only [v12] using col.q71"],
 ["p72actual","p72 old.prior.prior.columns.pvalue"],
 ["p72cover","old.prior.prior.columns.predecessor_values"],
 ["actual69cut7","change K69.val=H rows base 69 7 at K69cut"],
 ["actual70cut7","change K70.val=H rows base 70 7 at K70cut"],
 ["actual71cut7","change K71.val=H rows base 71 7 at K71cut"],
 ["image70_separate","image70 K69.val K70.val"],
 ["image71_separate","image71 K69.val K71.val"],
 ["full105_return","exact ⟨old,excluded⟩"],
 ["projection_only","exact profile.seventh69_ne_seven"]
]) ck("attachment."+name,raw.includes(literal));
for(const phase of [69,70,71])ck("edge."+phase+".crop7",raw.includes("base hb "+phase+" (by decide) (by decide) 7 (by decide) hw7 7 (by decide)"));
ck("independent.refinement_not_imported",!raw.includes("Terminal65EightSeventhRefined"));
ck("pure.no_classifier",!/(decide \+kernel|native_decide|run_tac)/.test(A.subjects[0].full_source));
ck("inverse.exact_two",INPUT.inverse.operations.length===2);
for(const o of INPUT.inverse.operations){
 const s=own.get(o.module);ck("inverse."+o.module+".new_file",o.before_text===""&&o.existing_parent_modified===false);
 ck("inverse."+o.module+".exact_body",o.after_text===s?.full_source);
 ck("inverse."+o.module+".exact_pin",samePin(o.after_pin,s?.source));
 ck("inverse."+o.module+".remove_exact",o.inverse_kind==="remove_exact_proposed_source");
}
ck("inverse.parent_unchanged",samePin(INPUT.inverse.preserved_parent,parentActual.source));
ck("api.inverse_pin",samePin(A.addition_inverse,INPUT.inverse_pin));
ck("index.api_pin",samePin(INPUT.index.files.API,INPUT.api_pin));
ck("index.inverse_pin",samePin(INPUT.index.files.ADDITION_INVERSE,INPUT.inverse_pin));
ck("audits.eight",INPUT.index.ordered_audits.length===8&&A.subjects.reduce((n,s)=>n+s.audits.length,0)===8);

ck("parent.peer_embedded",JSON.stringify(A.closed_parent_peer.complete_index)===JSON.stringify(INPUT.closed_parent_peer));
const extra=INPUT.additional_projected_contract;
ck("extra.width_contract_source",samePin(extra.source,parentActual.source));
ck("extra.width_contract_body",parentActual.full_source.includes(extra.full_declaration));
ck("extra.width_contract_type",extra.full_type.includes("width_seven : 7≤width"));
function importPath(start,end){
 const queue=[[start]],seen=new Set([start]);
 while(queue.length){const path=queue.shift(),at=path[path.length-1];if(at===end)return path;
  for(const imp of nodes.get(at)?.imports||[])if(!seen.has(imp)){seen.add(imp);queue.push([...path,imp]);}
 }return null;
}
for(const a of A.private_bindings){
 ck("alias."+a.local_name+".binding_reachable",!!importPath(a.local_declaration.module,a.elaborator.module));
 ck("alias."+a.local_name+".target_reachable",!!importPath(a.elaborator.module,a.target_declaration.module));
}
return {schema:"P196_NOSEVEN_INDEPENDENT_STATIC_RESULT_V1",scope:"Independent text/hash/contracts/import/caller checks only; no Lean/native/model/classifier execution.",check_count:checks.length,checks,failures:checks.filter(c=>!c.ok)};
