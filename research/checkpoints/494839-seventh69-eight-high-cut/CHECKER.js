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


function checkPacket(input) {
  const checks=[];
  const add=(topic,ok,detail)=>checks.push({topic,ok:!!ok,detail:detail??null});
  const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const pinEq=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
  const inspect=(label,raw,pin)=>{
    add(label+":git_blob",gitBlobText(raw)===pin.git_blob,pin.git_blob);
    add(label+":bytes",bytes(raw)===pin.bytes,pin.bytes);
    add(label+":sha256",sha256Text(raw)===pin.sha256,pin.sha256);
  };
  const sources=new Map(input.whole_sources.map(s=>[s.module,s]));
  const parsed=new Map();
  add("whole sources unique",sources.size===input.whole_sources.length);
  for(const s of input.whole_sources){
    inspect(s.module,s.full_source,s.source);
    add(s.module+":imports",same([...s.full_source.matchAll(/^import\s+([^\s]+)$/gm)].map(m=>m[1]),s.imports));
    parsed.set(s.module,parseLeanText(s.full_source,s.module,s.source));
  }
  for(const s of input.subjects){
    add(s.module+":whole body binding",sources.get(s.module)?.full_source===s.full_source);
    add(s.module+":source binding",pinEq(sources.get(s.module)?.source,s.source));
    add(s.module+":filename",s.relative_source===s.module.replaceAll(".","/")+".lean");
    add(s.module+":ordered audits",same([...s.full_source.matchAll(/^#print axioms [^\n]+/gm)].map(m=>m[0]),s.audits));
    add(s.module+":no proof placeholder",!(/\b(?:sorry|admit|native_decide)\b/.test(s.full_source)));
    add(s.module+":no axiom declaration",!(/^\s*axiom\s/m.test(s.full_source)));
    add(s.module+":no evaluation commands",!(/^\s*#(?:eval|reduce)\b/m.test(s.full_source)));
    for(const audit of s.audits)add(s.module+":"+audit,parsed.get(s.module).some(d=>d.name===audit.slice("#print axioms ".length)&&d.kind==="theorem"));
  }
  for(const group of ["own_declarations","retained_defining_contracts","selected_defining_contracts"]){
    for(const d of input[group]){
      const p=parsed.get(d.module)?.find(x=>x.name===d.name&&x.kind===d.kind);
      add(group+":"+d.qualified_name+":full body",p?.full_declaration===d.full_declaration);
      add(group+":"+d.qualified_name+":complete type",p?.full_type===d.full_type&&!!d.full_type);
      add(group+":"+d.qualified_name+":source",pinEq(p?.source,d.source));
      add(group+":"+d.qualified_name+":body identity",pinEq(p?.declaration_identity,d.declaration_identity));
      add(group+":"+d.qualified_name+":visibility",p?.visibility===d.visibility);
    }
  }
  const graph=new Map(input.current_boundary.nodes.map(n=>[n.module,n]));
  const accepted=new Map(input.canonical_registry_projection.map(n=>[n.module,n]));
  const selected=new Map(input.native59_subjects.map(n=>[n.module,n]));
  const consumed=new Set(input.canonical_consumed_source_ids);
  add("canonical accepted projection count",accepted.size===521);
  add("canonical consumed count",consumed.size===683);
  add("frozen Native59 subject count",selected.size===74);
  add("current graph unique",graph.size===571);
  for(const n of graph.values()){
    if(n.status==="ACCEPTED1022_RESTORE_ONLY"){
      const a=accepted.get(n.module);
      add(n.module+":accepted source",pinEq(n.source,a?.source));
      add(n.module+":accepted imports",same(n.imports,a?.imports));
    }else if(n.native59_index!==null&&n.native59_index!==undefined){
      const a=selected.get(n.module);
      add(n.module+":selected source",pinEq(n.source,a?.source));
      add(n.module+":selected imports",same(n.imports,a?.imports));
      add(n.module+":selected index",n.native59_index===a?.index);
      add(n.module+":baseline consumed exclusion",!consumed.has(n.source.git_blob));
    }else{
      add(n.module+":outside source not selected",!selected.has(n.module));
      add(n.module+":outside baseline consumed exclusion",!consumed.has(n.source.git_blob));
    }
  }
  for(const s of input.whole_sources)add(s.module+":graph source",pinEq(graph.get(s.module)?.source,s.source));
  const edges=[...graph.values()].flatMap(n=>n.imports.filter(i=>i.startsWith("P196.")).map(i=>[n.module,i]));
  add("complete project edge set",same(edges,input.current_boundary.edges));
  for(const [a,b]of edges)add(a+" -> "+b,graph.has(a)&&graph.has(b));
  const active=new Set(),done=new Set(),cycles=[];
  const visit=m=>{if(active.has(m)){cycles.push(m);return;}if(done.has(m))return;active.add(m);for(const d of graph.get(m)?.imports||[])if(d.startsWith("P196."))visit(d);active.delete(m);done.add(m);};
  for(const s of input.subjects)visit(s.module);
  add("no import cycle",cycles.length===0,cycles);
  add("all graph nodes reachable",done.size===graph.size);
  for(const b of input.direct_private_helper_bindings){
    const use=sources.get(b.use_module),def=sources.get(b.binding_module),target=sources.get(b.target_module);
    add(b.alias+":local binding",use?.full_source.includes(b.local_declaration.full_declaration));
    add(b.alias+":global binding",def?.full_source.includes(b.full_binding));
    add(b.alias+":private target",target?.full_source.includes(b.target_declaration.full_declaration));
    add(b.alias+":target full source",pinEq(target?.source,b.target_source));
    add(b.alias+":use full source",pinEq(use?.source,b.use_source));
    for(const route of [b.import_route,b.target_import_route])for(let i=0;i+1<route.length;i++)add(b.alias+":route "+route[i],graph.get(route[i])?.imports.includes(route[i+1]));
  }
  const before=new Map(),after=new Map();
  for(const f of input.whole_addition_body.files){
    add(f.path+":new file inverse",f.before===null);
    inspect(f.path+":addition body",f.after_text,f.after);
    after.set(f.path,f.after_text);
  }
  for(const f of input.whole_addition_body.files)after.delete(f.path);
  add("whole new-file inverse restores empty local patch",after.size===before.size);
  const actual=input.subjects.find(s=>s.module.endsWith("Actual"));
  const ds=parsed.get(actual.module);
  const original=ds.find(d=>d.name==="OriginalProfile");
  const header=original.full_declaration.split(" : Prop where")[0];
  const witnessText=header.slice(header.indexOf("(m y v z"));
  const args=[...witnessText.matchAll(/\(([^():\n]+) : (Fin [0-9]+|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
  add("all105 witness names and types",same(args,input.witnesses.prior)&&same(args,input.witnesses.current));
  for(const w of args)add("retained witness "+w.name,input.witnesses.current.some(x=>x.name===w.name&&x.type===w.type));
  const pub=ds.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh69_eight_high_profile");
  const i=pub.full_type.indexOf("(width"),j=pub.full_type.indexOf(" :\n    ∃");
  add("unchanged original public caller",pub.full_type.slice(i,j+2)===input.caller.unchanged_assumptions);
  add("whole no18 profile retained",original.full_declaration.includes("prior : Terminal72EighteenSeventhExcluded.OriginalProfile"));
  for(const text of [
  "J67.val=H rows base 67 8",
  "J68.val=H rows base 68 8",
  "I68.val=H rows base 68 9",
  "J69.val=H rows base 69 8",
  "J70.val=H rows base 70 8",
  "J71.val=H rows base 71 8",
  "(s67+J67.val)/10=0",
  "K68.val=(e68+J68.val)/10",
  "J68.val=(n68+I68.val)/10",
  "K69.val=(r69+J69.val)/10",
  "K70.val=(e70+J70.val)/10",
  "(e71+J71.val)/10=0",
  "[11,8,10,9,15,8,10,s67]",
  "[3,18,1,0,11,18,0,e68,n68]",
  "[12,10,1,2,11,9,8,r69]",
  "[5,1,3,5,2,9,p70,e70]",
  "[13,6,4,8,7,12,p71,e71]",
  "caps_scalar_tail width rows hc (base+67)",
  "scalar67_disjoint base s67 hb svalues",
  "low67seven",
  "low68seven",
  "low69seven",
  "low70seventeen",
  "prior.prior.prior.width_eight",
  "source.width_nine",
  "K69.val=0 → e71=eighth71 e70 J70.val",
  "high69one : K69.val=1",
  "selected : p70=18 ∧ p71=8 ∧ p72=17",
  "eight_source72",
  "eight_high71_zero"
])add("actual source binding "+text,actual.full_source.includes(text));
  add("no new finite certificate",!input.subjects.some(s=>/decide\s*\+kernel|native_decide/.test(s.full_source)));
  add("all independent execution flags false",Object.values(input.execution).every(v=>v===false));
  return {checks,check_count:checks.length,findings:checks.filter(x=>!x.ok),scope:"Text/hash/source-contract/import/caller bindings only. No Lean or mathematical model evaluation."};
}
return checkPacket(input);
