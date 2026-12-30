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


const data=INPUT,checks=[];
const check=(label,ok,details=null)=>checks.push({label,ok:!!ok,details:ok?null:details});
const pin=(s)=>({git_blob:gitBlobText(s),bytes:unescape(encodeURIComponent(s)).length,sha256:sha256Text(s)});
const same=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const sources=new Map(data.whole_sources.map(x=>[x.module,x]));
const nodes=new Map(data.current_boundary.nodes.map(x=>[x.module,x]));
const parsed=new Map();
for(const s of data.whole_sources){
 check("full source hash "+s.module,same(pin(s.full_source),s.source));
 const imports=s.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7));
 check("source imports "+s.module,JSON.stringify(imports)===JSON.stringify(s.imports));
 check("node source "+s.module,same(nodes.get(s.module)?.source,s.source));
 check("node imports "+s.module,JSON.stringify(nodes.get(s.module)?.imports)===JSON.stringify(s.imports));
 parsed.set(s.module,parseLeanText(s.full_source,s.module,s.source));
}
for(const key of ["own_declarations","retained_defining_contracts","selected_defining_contracts"]){
 for(const d of data[key]){
  const src=sources.get(d.module),p=parsed.get(d.module)?.find(x=>x.name===d.name);
  check(key+" source "+d.qualified_name,same(d.source,src?.source));
  check(key+" body "+d.qualified_name,p?.full_declaration===d.full_declaration);
  check(key+" type "+d.qualified_name,p?.full_type===d.full_type);
  check(key+" visibility "+d.qualified_name,p?.visibility===d.visibility);
  check(key+" identity "+d.qualified_name,same(p?.declaration_identity,d.declaration_identity));
  check(key+" source position "+d.qualified_name,src?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
 }
}
const consumed=new Set(data.canonical_consumed_source_ids);
for(const s of data.subjects){
 check("own retained bytes "+s.module,sources.get(s.module)?.full_source===s.full_source);
 check("own unconsumed "+s.module,!consumed.has(s.source.git_blob));
 check("own outside74 "+s.module,!data.native59_subjects.some(x=>x.source.git_blob===s.source.git_blob));
 check("own ordered audits "+s.module,JSON.stringify(s.full_source.split("\n").filter(x=>x.startsWith("#print axioms ")))===JSON.stringify(s.audits));
 check("own proof hygiene "+s.module,!/\bsorry\b|\badmit\b|\bunsafe\b|native_decide|#eval|#reduce/.test(s.full_source));
 for(const a of s.audits)check("audit declaration "+a,(parsed.get(s.module)||[]).some(x=>x.name===a.slice(14)));
 const add=data.whole_addition_body.files.find(x=>x.path===s.relative_source);
 check("addition absent before "+s.module,add?.before===null);
 check("addition exact after "+s.module,same(add?.after,s.source)&&add?.after_text===s.full_source);
 check("addition inverse exact "+s.module,add?.reverse_operation==="REMOVE_ONLY_EXACT_NEW_BYTES"&&add?.preexisting_files_changed.length===0);
}
for(const n of nodes.values()){
 check("node complete source identity "+n.module,!!n.source?.git_blob&&n.source.bytes>0&&!!n.source.sha256);
 for(const im of n.imports||[])if(im.startsWith("P196."))check("project import "+n.module+" -> "+im,nodes.has(im));
 if(n.status==="ACCEPTED1022_RESTORE_ONLY"){
  const r=data.canonical_registry_projection.find(x=>x.module===n.module);
  check("accepted registry source "+n.module,same(r?.source,n.source));
 }else if(n.status==="NATIVE59_RUNNING_OUTCOME_UNKNOWN"){
  const r=data.native59_subjects.find(x=>x.module===n.module);
  check("frozen59 source "+n.module,same(r?.source,n.source));
  check("pending59 unconsumed "+n.module,!consumed.has(n.source.git_blob));
 }else check("outside unconsumed "+n.module,!consumed.has(n.source.git_blob));
}
for(const b of data.direct_private_helper_bindings){
 const src=sources.get(b.binding_module),target=sources.get(b.target_module),use=sources.get(b.use_module);
 check("alias binding body "+b.alias,src?.full_source.includes(b.full_binding));
 check("alias binding pin "+b.alias,same(src?.source,b.binding_source));
 check("alias defining pin "+b.alias,same(target?.source,b.target_source));
 check("alias defining body "+b.alias,(parsed.get(b.target_module)||[]).some(x=>x.name===b.target_name&&x.full_declaration===b.target_declaration.full_declaration));
 check("alias local consumer "+b.alias,same(use?.source,b.use_source)&&use?.full_source.includes(b.local_declaration.full_declaration));
 for(const [kind,path] of [["binding",b.import_route],["target",b.target_import_route]])for(let i=0;i+1<path.length;i++)check("alias route "+b.alias+" "+kind+i,(nodes.get(path[i])?.imports||[]).includes(path[i+1]));
}
for(const r of data.logical_refactor_body.regions){
 check("historical source exact "+r.before_module,same(pin(r.before_text),r.before_source));
 check("refactored source exact "+r.after_module,same(pin(r.after_text),r.after_source));
 check("refactor current body "+r.after_module,sources.get(r.after_module)?.full_source===r.after_text);
 check("inverse retains before "+r.before_module,r.reverse==="RESTORE_EXACT_EMBEDDED_BEFORE_TEXT"&&r.position===0);
}
check("prior105 unchanged",data.witnesses.prior.length===105&&JSON.stringify(data.witnesses.prior)===JSON.stringify(data.witnesses.current));
check("conditional4 coordinates",data.witnesses.conditional_new_coordinates.length===4);
check("conditional5 independent cuts",data.witnesses.conditional_new_bits.length===5&&new Set(data.witnesses.conditional_new_bits.map(x=>x.actual_phase+":"+x.cut)).size===5);
const act=data.subjects[1].full_source,pure=data.subjects[0].full_source;
for(const s of [
 "prior : Terminal65EightSeventhRefined.OriginalProfile",
 "no_seven : Terminal69NineSeventhSevenExcluded.OriginalProfile",
 "have hw8 : 8≤width := oldNext.prior.prior.prior.width_eight",
 "A73.val=C72.val","J71.val=H rows base 71 8","J72.val=H rows base 72 8","J73.val=H rows base 73 7",
 "positive : 1≤r72","incoming_cut_nine n73 u74s v75s n76 v77",
 "simpa only [p72nine] using old.image","root.prior.prior.columns",
 "MovingColumnTrap.moving_no_trap width (base+72)",
 "8 (by decide) col.width_eight low72 high72",
 "simpa only [H,next72] using high73","highDigitAt_eq _ _ 7",
 "low72_eight _ (leftLow_le_one _ _)","incoming_cuts.symm.trans link73",
 "theorem seventy_nine_excluded","theorem source_four_nine_excluded",
 "have p70ten : p70=10","have p71zero : p71=0","have p72image : p72=1+K71.val",
 "exact predecessor_small_excluded p72 K71.val","exact not70 first.2.1",
 "seventh70_ne_nine : (Q rows base 70).getD 6 0≠9",
 "seventh69_ne_four : (Q rows base 69).getD 6 0≠4",
 "seventh69_ne_nine : (Q rows base 69).getD 6 0≠9"
])check("actual binding "+s,act.includes(s));
for(const s of [
 "def seventh70 (a : Nat) : Nat := (9+a)%10",
 "def eighth72 (r a : Nat) : Nat := (r+1)%10+(r+a)%10",
 "def seventh73 (s c : Nat) : Nat := s%10+(9+c)%10",
 "(step 71 [13,6,4,8,7,12,9,r] a).getD 7 0=eighth72 r a",
 "(step 72 [7,13,8,16,15,4,9,s] b).getD 6 0",
 "(norm [7,13,8,16,15,4,9,9] l).2=0",
 "(step 69 [12,10,1,2,11,9,4] a).getD 6 0=9+a",
 "(step 70 [5,1,3,5,2,9,10] b).getD 6 0=0",
 "(step 71 [13,6,4,8,7,12,0] c).getD 6 0=1+c"
])check("pure seam "+s,pure.includes(s));
const caps=data.own_declarations.filter(x=>x.name.startsWith("caps_phase57"));
for(const d of caps){
 const t=d.full_type,start=t.indexOf("(width : Nat)"),last=t.indexOf("(htwo :"),end=t.indexOf(") :",last)+3;
 check("unchanged original caller "+d.name,t.slice(start,end)===data.caller.unchanged_assumptions);
}
const str=data.own_declarations.find(x=>x.name==="OriginalProfile");
const typ=str.full_type.slice(str.full_type.indexOf("(m "),str.full_type.indexOf(" : Prop where"));
const ws=[];for(const m of typ.matchAll(/\(([^():]+)\s*:\s*(Fin\s+\d+|Nat)\)/g))for(const name of m[1].trim().split(/\s+/))ws.push({name,type:m[2].replace(/\s+/g," ")});
check("current profile105 typed binders",JSON.stringify(ws)===JSON.stringify(data.witnesses.current),{actual:ws.length});
const active=new Set(),done=new Set(),cycles=[];
function visit(m){if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const im of nodes.get(m)?.imports||[])if(nodes.has(im))visit(im);active.delete(m);done.add(m);}
for(const s of data.subjects)visit(s.module);
check("independent import DFS acyclic",cycles.length===0);
check("every node reachable from subjects",done.size===nodes.size);
check("no reported missing imports",data.current_boundary.missing.length===0);
check("all execution flags false",Object.values(data.execution).every(x=>x===false));
return {schema:"four_nine_author_static_result_v1",scope:"Text/hash/whole-body/type/import/caller binding checks only. No Lean or mathematical model evaluation.",checks,total:checks.length,passed:checks.filter(x=>x.ok).length,failed:checks.filter(x=>!x.ok)};
