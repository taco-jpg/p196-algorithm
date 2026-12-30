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
function pinEqual(a,b){return !!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;}
function pinCheck(label,raw,pin){ck(label+".git",gitBlobText(raw)===pin.git_blob);ck(label+".bytes",unescape(encodeURIComponent(raw)).length===pin.bytes);ck(label+".sha256",sha256Text(raw)===pin.sha256);}
const accepted=new Map(INPUT.canonical_registry.map(r=>[r.module,r]));
const selected=new Map(INPUT.native59_subjects.map(r=>[r.module,r]));
const own=new Map(INPUT.subjects.map(r=>[r.module,r]));
const whole=new Map([...INPUT.selected_whole_sources,...INPUT.subjects].map(r=>[r.module,r]));
for(const s of INPUT.subjects){
 pinCheck("own."+s.module,s.full_source,s.source);
 ck("own."+s.module+".imports",JSON.stringify([...s.full_source.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].split(/\s+/)))===JSON.stringify(s.imports));
 ck("own."+s.module+".options",JSON.stringify(s.full_source.match(/^set_option .*$/gm)||[])===JSON.stringify(s.options));
 ck("own."+s.module+".audits",JSON.stringify(s.full_source.match(/^#print axioms .*$/gm)||[])===JSON.stringify(s.literal_ordered_audits));
 ck("own."+s.module+".outside59",!selected.has(s.module));
 ck("own."+s.module+".not_accepted",!accepted.has(s.module));
 ck("own."+s.module+".unconsumed",!INPUT.canonical_consumed_source_ids.includes(s.source.git_blob));
 ck("own."+s.module+".no_admission_shortcut",!/(^|\s)(sorry|admit|axiom|unsafe)\b|native_decide|run_tac|Lean\.ofReduceBool/m.test(s.full_source));
}
ck("total_audits_8",INPUT.subjects.reduce((n,s)=>n+s.literal_ordered_audits.length,0)===8);
for(const s of INPUT.selected_whole_sources){
 pinCheck("whole."+s.module,s.full_source,s.source);
 const record=selected.get(s.module)||accepted.get(s.module);
 ck("whole."+s.module+".current_source",pinEqual(s.source,record?.source));
 ck("whole."+s.module+".imports",JSON.stringify([...s.full_source.matchAll(/^import (.+)$/gm)].flatMap(m=>m[1].split(/\s+/)))===JSON.stringify(s.imports));
}
for(const d of [...INPUT.own_declarations,...INPUT.selected_contracts]){
 const s=whole.get(d.module);const parsed=s&&parseLeanText(s.full_source,d.module,s.source).find(x=>x.name===d.name);
 ck("decl."+d.qualified_name+".whole_body",!!parsed&&parsed.full_declaration===d.full_declaration);
 ck("decl."+d.qualified_name+".type",!!parsed&&parsed.full_type===d.full_type);
 ck("decl."+d.qualified_name+".visibility",!!parsed&&parsed.visibility===d.visibility);
 ck("decl."+d.qualified_name+".source",pinEqual(d.source,s?.source));
 ck("decl."+d.qualified_name+".offset",s?.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.trimEnd().length)===d.full_declaration.trimEnd());
}
for(const s of INPUT.subjects){
 const names=new Set(INPUT.own_declarations.filter(d=>d.module===s.module).map(d=>d.name));
 for(const a of s.literal_ordered_audits)ck("audit."+s.module+"."+a,names.has(a.replace("#print axioms ","")));
}
const publicName="caps_phase57_five_seventeen_four69two_seventh65_profile";
const current=INPUT.own_declarations.find(d=>d.name===publicName);
const parent=INPUT.selected_contracts.find(d=>d.name==="caps_phase57_five_seventeen_four69two_seventh67_profile");
const parseW=t=>[...t.matchAll(/∃\s+([^:]+?)\s*:\s*(Fin 19|Fin 2|Nat)\s*,/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
const oldW=parseW(parent.full_type),newW=parseW(current.full_type);
ck("witnesses.101",oldW.length===101);ck("witnesses.105",newW.length===105);
ck("witnesses.old_sequence",JSON.stringify(newW.slice(0,101))===JSON.stringify(oldW));
ck("witnesses.new_four",JSON.stringify(newW.slice(101))===JSON.stringify([{name:"p65",type:"Nat"},{name:"p66",type:"Nat"},{name:"K65",type:"Fin 2"},{name:"K66",type:"Fin 2"}]));
ck("witnesses.caller_old",JSON.stringify(oldW.map(x=>x.name))===JSON.stringify(INPUT.caller.parent_witnesses));
ck("witnesses.caller_new",JSON.stringify(newW.map(x=>x.name))===JSON.stringify(INPUT.caller.current_witnesses));
const assumptions=t=>t.slice(t.indexOf("\n"),t.indexOf("∃")).trim();
ck("caller.assumptions_unchanged",assumptions(current.full_type)===assumptions(parent.full_type));
const actual=INPUT.subjects[1];
ck("caller.embedded_current",INPUT.caller.current_full_source===actual.full_source);
ck("caller.embedded_parent",INPUT.caller.parent_full_source===whole.get(parent.module).full_source);
ck("caller.current_full_type",INPUT.caller.current_full_caps_type.trim()===current.full_type.trim());
ck("caller.parent_full_type",INPUT.caller.parent_full_caps_type.trim()===parent.full_type.trim());
const unpack=current.full_declaration.match(/obtain ⟨([^⟩]+),old⟩ :=/);
ck("caller.unpacks_exact101",!!unpack&&JSON.stringify(unpack[1].split(","))===JSON.stringify(oldW.map(x=>x.name)));
const returned=current.full_declaration.match(/exact ⟨([^⟩]+),profile⟩/);
ck("caller.returns_exact105",!!returned&&JSON.stringify(returned[1].split(","))===JSON.stringify(newW.map(x=>x.name)));
const original=INPUT.own_declarations.find(d=>d.name==="OriginalProfile");
ck("history.old101_retained",original.full_declaration.includes("prior : Terminal67EightSeventhIncoming.OriginalProfile"));
ck("history.new_column_record",original.full_declaration.includes("columns : ColumnProfile width rows base p65 p66 p67 K65 K66"));
for(const b of INPUT.private_bindings){
 const bs=whole.get(b.binding_module),ts=whole.get(b.target_module),local=INPUT.own_declarations.find(d=>d.name===b.local_alias);
 ck("alias."+b.alias+".binding_source",pinEqual(bs?.source,b.binding_source));
 ck("alias."+b.alias+".target_source",pinEqual(ts?.source,b.target_source));
 ck("alias."+b.alias+".binding_whole",!!bs&&bs.full_source.includes(b.full_binding));
 ck("alias."+b.alias+".local_whole",!!local&&local.full_declaration.includes(":= "+b.alias));
 const target=ts&&parseLeanText(ts.full_source,ts.module,ts.source).find(d=>d.name===b.target_name);
 ck("alias."+b.alias+".target_body",!!target&&target.full_declaration===b.target_declaration.full_declaration);
 ck("alias."+b.alias+".historical_body_text",target?.full_declaration.trimEnd()===b.historical_target_declaration.full_declaration.trimEnd());
 ck("alias."+b.alias+".target_type",!!target&&target.full_type===b.target_declaration.full_type);
 ck("alias."+b.alias+".private_target",target?.visibility==="private");
}
const nodes=new Map(INPUT.current_boundary.nodes.map(n=>[n.module,n]));let i=0;const positions=new Map(INPUT.current_boundary.nodes.map(n=>[n.module,i++]));
for(const n of INPUT.current_boundary.nodes){
 const authority=own.get(n.module)||selected.get(n.module)||accepted.get(n.module);
 ck("boundary."+n.module+".authority",pinEqual(n.source,authority?.source));
 ck("boundary."+n.module+".imports",JSON.stringify(n.imports)===JSON.stringify(authority?.imports));
 ck("boundary."+n.module+".classification",n.status===(own.has(n.module)?"OWN_SOURCE_ONLY_OUTSIDE_NATIVE59":selected.has(n.module)?"NATIVE59_PREPARED_SOURCE_NO_OUTCOME_CLAIM":"ACCEPTED1022_RESTORE_ONLY"));
}
for(const e of INPUT.current_boundary.edges){
 ck("edge."+e.from+"."+e.to+".declared",nodes.get(e.from)?.imports.includes(e.to));
 ck("edge."+e.from+"."+e.to+".resolved",["Std","Lean"].includes(e.to)||nodes.has(e.to));
 ck("edge."+e.from+"."+e.to+".ordered",["Std","Lean"].includes(e.to)||positions.get(e.to)<positions.get(e.from));
}
ck("boundary.no_missing",INPUT.current_boundary.missing.length===0);
ck("boundary.no_cycles",INPUT.current_boundary.cycles.length===0);
ck("pure.closed_kernel_binder",INPUT.subjects[0].full_source.includes("theorem incoming_certificate : ∀ (p : Fin 19) (a b : Fin 2),")&&INPUT.subjects[0].full_source.includes("unfold IncomingPort\n  decide +kernel"));
ck("actual.no_model_eval",!/(decide \+kernel|native_decide|run_tac)/.test(actual.full_source));
return {schema:"P196_ROOT105_BOUNDED_STATIC_RESULT_V1",scope:"JavaScript text/hash/interface/import checks only; no Lean/model/classifier/controller execution.",checks,check_count:checks.length,failures:checks.filter(x=>!x.ok)};
