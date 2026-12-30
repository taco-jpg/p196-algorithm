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


const checks=[];
function ck(id,ok,detail=null){checks.push({id,ok:!!ok,detail});}
function samePin(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function identity(id,raw,pin){
 ck(id+".git",gitBlobText(raw)===pin.git_blob);
 ck(id+".bytes",unescape(encodeURIComponent(raw)).length===pin.bytes);
 ck(id+".sha256",sha256Text(raw)===pin.sha256);
}
const own=new Map(INPUT.subjects.map(s=>[s.module,s]));
const whole=new Map(INPUT.whole_sources.map(s=>[s.module,s]));
const nodes=new Map(INPUT.current_boundary.nodes.map(s=>[s.module,s]));
const parsedMap=new Map(INPUT.whole_sources.map(s=>[s.module,parseLeanText(s.full_source,s.module,s.source)]));
const accepted=new Map(INPUT.canonical_registry_projection.map(s=>[s.module,s]));
const selected=new Map(INPUT.native59_subjects.map(s=>[s.module,s]));
const consumed=new Set(INPUT.canonical_consumed_source_ids);
const parents=new Set(["P196.W20ScalarT240.Terminal65EightSeventhIncomingAlgebra","P196.W20ScalarT240.Terminal65EightSeventhIncomingActual"]);
for(const s of INPUT.whole_sources){
 identity("whole."+s.module,s.full_source,s.source);
 ck("whole."+s.module+".resolved",samePin(s.source,nodes.get(s.module)?.source));
 ck("whole."+s.module+".imports",JSON.stringify([...s.full_source.matchAll(/^import ([^\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/)))===JSON.stringify(s.imports));
}
for(const d of [...INPUT.own_declarations,...INPUT.retained_defining_contracts]){
 const s=whole.get(d.module);
 ck("decl."+d.qualified_name+".source",samePin(d.source,s?.source));
 const parsed=parsedMap.get(d.module)||[];
 const actual=parsed.find(x=>x.source_start_utf16===d.source_start_utf16);
 ck("decl."+d.qualified_name+".name",actual?.name===d.name);
 ck("decl."+d.qualified_name+".kind",actual?.kind===d.kind);
 ck("decl."+d.qualified_name+".visibility",actual?.visibility===d.visibility);
 ck("decl."+d.qualified_name+".type",!!d.full_type&&actual?.full_type===d.full_type);
 ck("decl."+d.qualified_name+".body",!!d.full_declaration&&actual?.full_declaration===d.full_declaration);
 identity("decl."+d.qualified_name+".identity",d.full_declaration,d.declaration_identity);
}
for(const d of INPUT.selected_defining_contracts){
 const s=whole.get(d.module),parsed=parsedMap.get(d.module)||[];
 const actual=parsed.find(x=>x.name===d.name&&x.source_start_utf16===d.source_start_utf16);
 ck("contract."+d.qualified_name+".source",samePin(s?.source,d.source));
 ck("contract."+d.qualified_name+".full_type",!!d.full_type&&actual?.full_type===d.full_type);
 ck("contract."+d.qualified_name+".full_body",!!d.full_declaration&&actual?.full_declaration===d.full_declaration);
}
for(const s of INPUT.subjects){
 ck("subject."+s.module+".fresh",!consumed.has(s.source.git_blob)&&!selected.has(s.module)&&!accepted.has(s.module));
 ck("subject."+s.module+".audit_literals",JSON.stringify(s.literal_ordered_audits)===JSON.stringify(s.full_source.split("\n").filter(l=>l.startsWith("#print axioms "))));
 for(const audit of s.literal_ordered_audits)ck("audit."+s.module+"."+audit,INPUT.own_declarations.some(d=>d.module===s.module&&d.name===audit.slice(14)));
 ck("subject."+s.module+".no_forbidden",! /\b(sorry|admit|native_decide|axiom|unsafe|run_tac)\b/.test(s.full_source));
}
for(const a of INPUT.direct_private_helper_bindings){
 const bound=whole.get(a.binding_module),target=whole.get(a.target_module),use=whole.get(a.use_module);
 ck("alias."+a.alias+".binding_source",samePin(a.binding_source,bound?.source));
 ck("alias."+a.alias+".binding_body",bound?.full_source.includes(a.full_binding));
 ck("alias."+a.alias+".target_source",samePin(a.target_source,target?.source));
 ck("alias."+a.alias+".target_full_body",target?.full_source.includes(a.target_declaration.full_declaration));
 ck("alias."+a.alias+".use_source",samePin(a.use_source,use?.source));
 ck("alias."+a.alias+".local_full_body",use?.full_source.includes(a.local_declaration.full_declaration));
 for(const route of [a.import_route,a.target_import_route])for(let i=0;i+1<route.length;i++)ck("alias."+a.alias+".route."+route[i],nodes.get(route[i])?.imports.includes(route[i+1]));
}
const positions=new Map(INPUT.current_boundary.nodes.map((n,i)=>[n.module,i]));
for(const n of INPUT.current_boundary.nodes){
 const expected=own.get(n.module)||selected.get(n.module)||accepted.get(n.module)||whole.get(n.module);
 ck("node."+n.module+".identity",samePin(n.source,expected?.source));
 ck("node."+n.module+".imports",JSON.stringify(n.imports)===JSON.stringify(expected?.imports));
 const status=own.has(n.module)?"NEW_SOURCE_ONLY_OUTSIDE_NATIVE59":parents.has(n.module)?"PARENT_SOURCE_ONLY_OUTSIDE_NATIVE59":selected.has(n.module)?"NATIVE59_PREPARED_SOURCE_NO_OUTCOME_CLAIM":"ACCEPTED1022_RESTORE_ONLY";
 ck("node."+n.module+".status",n.status===status);
 if(!accepted.has(n.module))ck("node."+n.module+".unconsumed",!consumed.has(n.source.git_blob));
}
for(const e of INPUT.current_boundary.edges){
 ck("edge."+e.from+"."+e.to+".declared",nodes.get(e.from)?.imports.includes(e.to));
 ck("edge."+e.from+"."+e.to+".resolved",["Std","Lean"].includes(e.to)||nodes.has(e.to));
 ck("edge."+e.from+"."+e.to+".ordered",["Std","Lean"].includes(e.to)||positions.get(e.to)<positions.get(e.from));
}
ck("boundary.nodes",nodes.size===563);
ck("boundary.edges",INPUT.current_boundary.edges.length===1208);
ck("boundary.no_missing",INPUT.current_boundary.missing.length===0);
ck("boundary.no_cycles",INPUT.current_boundary.cycles.length===0);
ck("caller.unchanged",INPUT.caller.unchanged&&INPUT.caller.original_assumptions===INPUT.caller.current_assumptions);
ck("witnesses.old105",INPUT.witnesses.current.length===105&&JSON.stringify(INPUT.witnesses.current)===JSON.stringify(INPUT.witnesses.prior));
ck("witnesses.new10",INPUT.witnesses.conditional_new.length===10);
const actual=INPUT.subjects[1].full_source,pure=INPUT.subjects[0].full_source;
const names=INPUT.witnesses.current.map(w=>w.name).join(" ");
ck("caller.all105_profile_arguments",actual.includes("OriginalProfile width rows base "+names));
ck("caller.all105_old_arguments",actual.includes("Terminal65EightSeventhIncoming.OriginalProfile width rows base "+names));
ck("caller.parent_direct",actual.includes("Terminal65EightSeventhIncoming.caps_phase57_five_seventeen_four69two_seventh65_profile"));
ck("internal.width8",actual.includes("oldNext.prior.prior.prior.width_eight"));
ck("separate.nine_fourteen",pure.includes("theorem incoming_nine_delay")&&pure.includes("theorem incoming_fourteen_delay"));
ck("pure.symbolic_only",!/(decide \+kernel|native_decide|run_tac)/.test(pure));

for(const [name,literal] of [
 ["low68.field","low68seven : lowCarryAt (Q rows base 68) (leftLow (base+68) (cut (base+68))) 7=1"],
 ["low68.supplier","exact low68_seven _ (leftLow_le_one _ _)"],
 ["low68.prefix","[3,18,1,0,11,18,9]"],
 ["low69.supplier","exact low69_six _ (leftLow_le_one _ _)"],
 ["old70.bit","have B70one : B70.val=1 := next_port.2.2.2.1"],
 ["old70.actual","have high70 : H rows base 70 6=1 := earlier.bcut.symm.trans B70one"],
 ["new67.actual","change J67.val=H rows base 67 8 at J67cut"],
 ["new68.actual","change J68.val=H rows base 68 8 at J68cut"],
 ["new70.actual","change J70.val=H rows base 70 7 at J70cut"],
 ["gate70.actual","change H rows base 70 6=(r70+H rows base 70 7)/10 at link70"],
 ["crop68","8 (by decide) hw8 7 (by decide)"],
 ["tail69.image","change r69=(r68+1)%10+0 at image"],
 ["tail.final","columns.image70 columns.link70"]
]) ck("attachment."+name,actual.includes(literal));
for(const [phase,depth] of [[66,8],[67,8],[68,8],[69,7],[70,7]])ck("newcut."+phase,actual.includes("J"+phase+"cut : J"+phase+".val=H rows base "+phase+" "+depth));
ck("audits.total",INPUT.subjects.reduce((n,s)=>n+s.literal_ordered_audits.length,0)===21);
const addition=JSON.parse(INPUT.whole_addition_inverse.raw);
ck("addition.exact_two_files",addition.changes.length===2&&addition.existing_source_mutations.length===0);
for(const c of addition.changes){const s=own.get(c.module);ck("addition."+c.module+".absent_before",c.before===null);ck("addition."+c.module+".body",c.after_full_source===s?.full_source);ck("addition."+c.module+".identity",samePin(c.after,s?.source));}
return {schema:"P196_ROOT105_REFINED_STATIC_RESULT_V1",scope:"Author JavaScript text/hash/interface/import checks only; no Lean/source/model/controller/certificate execution.",check_count:checks.length,checks,failures:checks.filter(c=>!c.ok)};
