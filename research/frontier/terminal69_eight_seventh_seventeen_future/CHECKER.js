const api=load("p8_future_api_object");
const H=(()=>{const sha256Text = function sha256Text(t){const s=unescape(encodeURIComponent(t)),a=Array.from(s,c=>c.charCodeAt(0)),n=a.length;a.push(128);while(a.length%64!==56)a.push(0);const L=n*8;for(let i=7;i>=0;i--)a.push(i>=4?Math.floor(L/2**(8*i))&255:(L>>>(8*i))&255);const k=[],h=[];for(let p=2;k.length<64;p++){let q=true;for(let d=2;d*d<=p;d++)if(p%d===0){q=false;break;}if(q){if(h.length<8)h.push((Math.sqrt(p)%1*4294967296)|0);k.push((Math.cbrt(p)%1*4294967296)|0);}}const R=(x,n)=>(x>>>n)|(x<<(32-n)),w=[];for(let o=0;o<a.length;o+=64){for(let j=0;j<16;j++)w[j]=(a[o+4*j]<<24)|(a[o+4*j+1]<<16)|(a[o+4*j+2]<<8)|a[o+4*j+3];for(let j=16;j<64;j++){const x=w[j-15],y=w[j-2];w[j]=(w[j-16]+(R(x,7)^R(x,18)^(x>>>3))+w[j-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}let[A,B,C,D,E,F,G,H]=h;for(let j=0;j<64;j++){const u=(H+(R(E,6)^R(E,11)^R(E,25))+((E&F)^(~E&G))+k[j]+w[j])|0,v=((R(A,2)^R(A,13)^R(A,22))+((A&B)^(A&C)^(B&C)))|0;H=G;G=F;F=E;E=(D+u)|0;D=C;C=B;B=A;A=(u+v)|0;}for(const[j,v]of[A,B,C,D,E,F,G,H].entries())h[j]=(h[j]+v)|0;}return h.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");};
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
;return {sha256Text,gitBlobText,parseLeanText};})();
const checks=[];
const check=(label,ok)=>checks.push({label,ok:!!ok});
const samePin=(a,b)=>a&&b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
const bytes=s=>unescape(encodeURIComponent(s)).length;
const identity=(label,raw,pin)=>{
 check(label+":git",H.gitBlobText(raw)===pin.git_blob);
 check(label+":bytes",bytes(raw)===pin.bytes);
 check(label+":sha256",H.sha256Text(raw)===pin.sha256);
};
const imports=raw=>[...raw.matchAll(/^import\s+(.+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));
const wmap=new Map(api.whole_sources.map(w=>[w.module,w]));
const nmap=new Map(api.current_boundary.nodes.map(n=>[n.module,n]));
const ownmods=new Set(api.subjects.map(s=>s.module));
const reg=new Map(load("p8_future_current_registry_object").map(r=>[r.module,r]));
const consumed=new Set(api.canonical_consumed_source_ids);
check("subjects:two",api.subjects.length===2);
check("whole:unique",wmap.size===api.whole_sources.length);
check("nodes:unique",nmap.size===api.current_boundary.nodes.length);
for(const s of api.subjects){
 identity("own:"+s.module,s.full_source,s.source);
 check("own:imports:"+s.module,JSON.stringify(imports(s.full_source))===JSON.stringify(s.imports));
 check("own:audits:"+s.module,JSON.stringify(s.full_source.match(/^#print axioms .*$/gm)||[])===JSON.stringify(s.audits));
 check("own:path:"+s.module,s.relative_source===s.module.replaceAll(".","/")+".lean");
 check("own:unconsumed:"+s.module,!consumed.has(s.source.git_blob));
 check("own:no-proof-placeholder:"+s.module,!/\b(?:sorry|admit|native_decide)\b|^axiom\s/m.test(s.full_source));
 check("own:outside60:"+s.module,s.status==="NEW_SOURCE_ONLY_UNINVOKED_OUTSIDE_NATIVE60");
 const parsed=H.parseLeanText(s.full_source,s.module,s.source);
 const listed=api.own_declarations.filter(d=>d.module===s.module);
 check("own:declaration-count:"+s.module,parsed.length===listed.length);
 for(const d of listed){
  const p=parsed.find(x=>x.name===d.name);
  check("own:type:"+d.qualified_name,p?.full_type===d.full_type);
  check("own:body:"+d.qualified_name,p?.full_declaration===d.full_declaration);
  check("own:visibility:"+d.qualified_name,p?.visibility===d.visibility);
  check("own:source:"+d.qualified_name,samePin(d.source,s.source));
  identity("own:declaration:"+d.qualified_name,d.full_declaration,d.declaration_identity);
 }
 for(const d of listed.filter(d=>d.kind==="theorem"&&d.visibility==="public"))
  check("own:public-audit:"+d.qualified_name,s.audits.includes("#print axioms "+d.name));
}
const parsedParents=new Map();
for(const w of api.whole_sources){
 identity("whole:"+w.module,w.full_source,w.source);
 check("whole:imports:"+w.module,JSON.stringify(imports(w.full_source))===JSON.stringify(w.imports));
 check("whole:node-source:"+w.module,samePin(nmap.get(w.module)?.source,w.source));
 check("whole:node-imports:"+w.module,JSON.stringify(nmap.get(w.module)?.imports)===JSON.stringify(w.imports));
 if(!ownmods.has(w.module)) for(const d of H.parseLeanText(w.full_source,w.module,w.source))
  parsedParents.set(w.module+"::"+d.name,d);
}
check("retained:count",parsedParents.size===api.retained_defining_contracts.length);
for(const d of api.retained_defining_contracts){
 const p=parsedParents.get(d.module+"::"+d.name),w=wmap.get(d.module);
 check("retained:type:"+d.qualified_name,p?.full_type===d.full_type);
 check("retained:body:"+d.qualified_name,p?.full_declaration===d.full_declaration);
 check("retained:source:"+d.qualified_name,samePin(d.source,w?.source));
 check("retained:nonempty:"+d.qualified_name,d.full_type.length>0&&d.full_declaration.length>0);
 identity("retained:identity:"+d.qualified_name,d.full_declaration,d.declaration_identity);
}
for(const d of api.selected_defining_contracts){
 const p=parsedParents.get(d.module+"::"+d.name);
 check("selected:body:"+d.qualified_name,p?.full_declaration===d.full_declaration);
 check("selected:type:"+d.qualified_name,p?.full_type===d.full_type);
 check("selected:source:"+d.qualified_name,samePin(p?.source,d.source));
}
for(const b of api.direct_private_helper_bindings){
 const w=wmap.get(b.binding_module),t=wmap.get(b.target_module),u=wmap.get(b.use_module);
 check("alias:binding:"+b.alias,w?.full_source.includes(b.full_binding));
 check("alias:binding-source:"+b.alias,samePin(w?.source,b.binding_source));
 check("alias:ultimate-source:"+b.alias,samePin(t?.source,b.target_source));
 check("alias:ultimate-body:"+b.alias,t?.full_source.includes(b.target_declaration.full_declaration.trimEnd()));
 check("alias:local:"+b.alias,u?.full_source.includes(b.local_declaration.full_declaration));
 check("alias:local-target:"+b.alias,b.local_declaration.full_declaration.includes(":= "+b.alias));
 check("alias:use-source:"+b.alias,samePin(u?.source,b.use_source));
 for(const route of [b.import_route,b.target_import_route])
  for(let i=0;i+1<route.length;i++)check("alias:import:"+b.alias+":"+route[i],nmap.get(route[i])?.imports.includes(route[i+1]));
}
const edges=api.current_boundary.nodes.flatMap(n=>n.imports.filter(i=>i.startsWith("P196.")).map(i=>[n.module,i]));
check("edges:exact",JSON.stringify(edges)===JSON.stringify(api.current_boundary.edges));
for(const [m,i] of edges)check("edge:"+m+"->"+i,nmap.has(m)&&nmap.has(i));
for(const n of api.current_boundary.nodes){
 if(n.status==="ACCEPTED1038_RESTORE_ONLY"){
  const r=reg.get(n.module);
  check("accepted:source:"+n.module,samePin(r?.source,n.source));
  check("accepted:imports:"+n.module,JSON.stringify(r?.imports)===JSON.stringify(n.imports));
 } else {
  check("pending:not-consumed:"+n.module,!consumed.has(n.source.git_blob));
  check("pending:not-accepted:"+n.module,reg.get(n.module)?.source.git_blob!==n.source.git_blob);
 }
 if(n.status==="ORIGINAL59_EXPLICIT_UNINVOKED_PENDING"){
  check("original59:uninvoked:"+n.module,n.original59_disposition.classification==="EXPLICIT_UNINVOKED");
  check("original59:source:"+n.module,samePin(n.original59_disposition.source,n.source));
  check("original59:invocations:"+n.module,n.original59_disposition.invocations===0);
 }
}
for(const r of api.canonical_registry_projection){
 const current=reg.get(r.module);
 check("registry:whole-record:"+r.module,JSON.stringify(r)===JSON.stringify(current));
}
for(const r of api.fresh_repair_bindings){
 const n=nmap.get(r.module),w=wmap.get(r.module);
 check("repair:current-node:"+r.module,samePin(n?.source,r.current_source));
 check("repair:whole-body:"+r.module,samePin(w?.source,r.current_source));
 check("repair:historical-consumed:"+r.module,consumed.has(r.historical_source.git_blob));
 check("repair:fresh-unconsumed:"+r.module,!consumed.has(r.current_source.git_blob));
 check("repair:closed-peer:"+r.module,typeof r.closed_source_peer?.git_blob==="string"&&r.closed_source_peer.git_blob.length===40);
 check("repair:unchanged-contract:"+r.module,r.imports_unchanged===true&&r.public_contracts_unchanged===true);
}
const actual=api.subjects[1].full_source,pure=api.subjects[0].full_source;
const oldapi=load("p8_high_api_object");
check("caller:unchanged",api.caller.unchanged_assumptions===oldapi.caller.unchanged_assumptions);
check("witnesses:105",api.witnesses.current.length===105);
check("witnesses:unchanged",JSON.stringify(api.witnesses.current)===JSON.stringify(oldapi.witnesses.current));
check("witnesses:new8+8",api.witnesses.conditional_new_raw.length===8&&api.witnesses.conditional_new_bits.length===8);
check("main:prior-record",actual.includes("prior : Terminal69EightSeventhHighCut.OriginalProfile width rows base "+load("no_nine_args")));
check("main:tuple-retention",actual.includes("exact ⟨"+load("no_nine_tuple")+",profile⟩"));
check("trap:low-same70",actual.includes("lowCarryAt (Q rows base 70)")&&actual.includes("low70_eight _ (leftLow_le_one _ _)"));
check("trap:actual-edges",actual.includes("ShiftedColumnDualTrap.shifted_no_dual_trap width (base+70)")&&actual.includes("edge69 edge70"));
check("trap:width-and-cut8",actual.includes("8 (by decide) hw8 low70 high70"));
check("gate71:old-zero",actual.includes("link71.symm.trans old71"));
check("late:full-flow",actual.includes("old.prior.prior.selected"));
check("source69:own-image",actual.includes("hi.link69.symm.trans hi.high69one")&&actual.includes("_=r69%10+(r69+J69.val)%10 := hi.image69"));
check("free-bits:retained",actual.includes("J74cut := J74cut")&&actual.includes("J76cut := J76cut")&&actual.includes("J72cut := J72cut"));
check("current:no-extra-query",Object.values(api.execution).every(x=>x===false));
const ad=api.whole_addition_body;
for(const f of ad.files){
 const s=api.subjects.find(s=>s.module===f.module);
 check("addition:source:"+f.module,samePin(f.after.source,s?.source));
 check("addition:whole:"+f.module,f.after.text===s?.full_source);
 check("addition:absent:"+f.module,f.before.kind==="ABSENT_FILE"&&f.before.text==="");
}
const wp=ad.wip_pure_progression,op=wp.operation;
identity("wip:old",wp.historical_full_source,wp.historical_source);
identity("wip:current",wp.current_full_source,wp.current_source);
check("wip:forward",wp.historical_full_source.slice(0,op.offset_utf16)+op.after+wp.historical_full_source.slice(op.offset_utf16+op.before.length)===wp.current_full_source);
check("wip:inverse",wp.current_full_source.slice(0,op.offset_utf16)+op.before+wp.current_full_source.slice(op.offset_utf16+op.after.length)===wp.historical_full_source);
const oldD=H.parseLeanText(wp.historical_full_source,api.subjects[0].module,wp.historical_source);
const newD=H.parseLeanText(wp.current_full_source,api.subjects[0].module,wp.current_source);
for(const d of oldD)check("wip:preserve:"+d.name,newD.find(n=>n.name===d.name)?.full_declaration===d.full_declaration);
check("baseline:1038",reg.size===1038);
check("baseline:710",consumed.size===710);
check("baseline:original59-counts",api.baseline.original59_counts.pass===16&&api.baseline.original59_counts.rejected===9&&api.baseline.original59_counts.uninvoked===49&&api.baseline.original59_counts.unknown===0);
const result={scope:"TEXT_IDENTITY_IMPORT_CONTRACT_AND_CALLER_BINDINGS_ONLY",count:checks.length,findings:checks.filter(c=>!c.ok),checks};
store("p8_future_static_result",result);
text({count:result.count,findings:result.findings});

