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

function verifyLow13Sixth(input){
 const checks=[];const check=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
 const pin=(raw,p)=>{if(!p)return false;return p.bytes===unescape(encodeURIComponent(raw)).length&&p.sha256===sha256Text(raw)&&p.git_blob===gitBlobText(raw);};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const c=input.components, byModule=new Map(c.whole_sources.map(x=>[x.module,x])), cone=new Map(c.import_closure.map(x=>[x.module,x]));
 const reg=new Map(input.registry.map(x=>[x.module,x])), consumed=new Set(input.ledger.consumed_source_ids);
 const position=new Map(c.import_order.map((m,i)=>[m,i]));
 check("two subjects",c.subjects.length===2);
 check("unique whole modules",byModule.size===c.whole_sources.length);
 check("unique recursive modules",cone.size===c.import_closure.length);
 check("complete order",position.size===cone.size&&c.import_order.every(m=>cone.has(m)));
 for(const row of c.whole_sources){
  check(row.module+" whole source identity",pin(row.full_source,row.source));
  const imports=[...row.full_source.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  check(row.module+" whole imports",same(imports,row.imports));
  check(row.module+" whole/cone source",cone.get(row.module)?.source.git_blob===row.source.git_blob);
 }
 for(const row of c.import_closure){
  for(const dep of row.imports){
   if(dep==="Std"||dep==="Lean")continue;
   check(row.module+" dependency "+dep,cone.has(dep));
   check(row.module+" topological "+dep,position.get(dep)<position.get(row.module));
  }
  if(row.status==="ACCEPTED1006_EXACT"){
   const a=reg.get(row.module);
   check(row.module+" accepted source",same(row.source,a?.source));
   check(row.module+" accepted object",same(row.object,a?.object));
   check(row.module+" accepted imports",same(row.imports,a?.imports));
  }else{
   check(row.module+" not accepted",reg.get(row.module)?.source.git_blob!==row.source.git_blob);
   check(row.module+" current identity unconsumed",!consumed.has(row.source.git_blob));
  }
 }
 for(const group of ["own_declarations","called_declarations","inherited_supplier_contracts"]){
  for(const d of c[group]){
   const src=byModule.get(d.module);
   check(group+" "+d.module+"."+d.name+" source",src?.source.git_blob===d.source.git_blob);
   check(group+" "+d.module+"."+d.name+" body",!!src&&src.full_source.includes(d.full_declaration.trimEnd()));
   check(group+" "+d.module+"."+d.name+" identity",pin(d.full_declaration,d.declaration_identity));
   check(group+" "+d.module+"."+d.name+" full type",typeof d.full_type==="string"&&d.full_type.length>0&&d.full_declaration.startsWith(d.full_type));
  }
 }
 for(const b of c.private_helper_bindings){
  const src=byModule.get(b.binding_module),dst=byModule.get(b.target_module);
  check("alias "+b.alias+" binding source",src?.source.git_blob===b.binding_source.git_blob);
  check("alias "+b.alias+" complete binding",!!src&&src.full_source.includes(b.full_binding));
  check("alias "+b.alias+" target source",dst?.source.git_blob===b.target.source.git_blob);
  check("alias "+b.alias+" full target body",!!dst&&dst.full_source.includes(b.target.full_declaration.trimEnd()));
  check("alias "+b.alias+" target type",b.target.full_declaration.startsWith(b.target.full_type));
 }
 check("exact four direct aliases",same(c.private_helper_bindings.filter(x=>x.direct_current_consumer).map(x=>x.alias).sort(),["p196FiveFourteenEdge","p196FiveFourteenTakeGetD","p196TwoElevenFourThirteenTakeSucc","p196TwoElevenFourThirteenTakeValue"].sort()));
 for(const s of c.subjects){
  check(s.module+" source identity",pin(s.full_source,s.source));
  check(s.module+" filename",s.preferred_filename===s.module.split(".").at(-1)+".lean");
  check(s.module+" path",s.relative_source==="lean/"+s.module.replace(/\./g,"/")+".lean");
  check(s.module+" ordered audits",same(s.literal_ordered_audits,s.full_source.split("\n").filter(x=>x.startsWith("#print axioms "))));
  check(s.module+" source-only methods",!/\b(?:sorry|admit|axiom|unsafe|native_decide|by_contra)\b/.test(s.full_source));
  check(s.module+" outside frozen73",!input.selection.subjects.some(x=>(x.source?.git_blob||x.source_blob||x.source)===s.source.git_blob));
  for(const line of s.literal_ordered_audits){
   const name=line.slice("#print axioms ".length);
   check(s.module+" audited theorem "+name,c.own_declarations.some(d=>d.module===s.module&&d.name===name&&d.kind==="theorem"));
  }
  const file=input.addition.files.find(x=>x.path===s.relative_source);
  check(s.module+" whole addition forward",file?.before===null&&file.after.full_text===s.full_source&&same(file.after.source,s.source));
  check(s.module+" addition inverse empty predecessor",file?.before===null);
 }

 const raw=c.subjects[1].full_source,pure=c.subjects[0].full_source;
 const bits=input.fin_names.join(" ");
 check("60 old distinct Fin2 witnesses",input.fin_names.length===60&&new Set(input.fin_names).size===60);
 check("full prior argument order",raw.includes("prior : Terminal2ElevenNineLowEightFifteenHighClosed.ActualProfile "+input.prior_args));
 check("old60 structure binder",raw.includes("("+bits+" : Fin 2)"));
 check("conditional eight distinct combined cuts",raw.includes("∃ N6 N7 N8 N9 N10 N11 N12 N13 : Fin 2,"));
 check("internal width inherited",raw.includes("have hw9 := full.prior.prior.width_nine"));
 for(const [phase,crop] of [[9,7],[10,7],[11,7],[12,6]])
  check("actual phase"+phase+" depth7 crop"+crop,raw.includes(phase+" (by decide) 7 (by decide) hw7 "+crop+" (by decide)"));
 for(const txt of [
  "N10.val=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 7",
  "N11.val=highCarryAt (Q rows base 11) (scalarCarry (base+11)) 7",
  "N12.val=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 7",
  "N13.val=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 6",
  "j=highCarryAt (Q rows base 10) (scalarCarry (base+10)) 6",
  "m=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6",
  "a=highCarryAt (Q rows base 13) (scalarCarry (base+13)) 5"
 ])check("exact same-row binding "+txt,raw.includes(txt));
 check("same9 fresh-to-prior carry equality",raw.includes("fresh9cut.trans middle.D9cut.symm"));
 check("accepted six-low-cut supplier reuse",raw.includes("Terminal13LowSixZero.caps_phase13_six_low_cut_excluded"));
 check("current exact q10 prefix",raw.includes("[11,5,0,2,18,6,R10]")&&pure.includes("[11,5,0,2,18,6,r]"));
 check("held q10 prefix absent",!raw.includes("[11,6,4,1,18")&&!pure.includes("[11,6,4,1,18"));
 const newDecl=c.own_declarations.find(d=>d.name==="caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile");
 const oldDecl=input.parent.own_declarations.find(d=>d.name==="caps_phase2_eleven_nine_low_eight_fifteen_refined_profile");
 const beforeReturn=x=>x.slice(0,x.indexOf(" :\n    ∃")).replace(/^theorem \S+/,"theorem CALLER");
 check("original caller hypotheses unchanged",beforeReturn(newDecl.full_type)===beforeReturn(oldDecl.full_type));
 check("unchanged public existential witness order",newDecl.full_type.slice(newDecl.full_type.indexOf(" :\n    ∃"))===oldDecl.full_type.slice(oldDecl.full_type.indexOf(" :\n    ∃")));
 for(const r of input.overlay.whole_repaired_parent_sources){
  const curr=byModule.get(r.module);
  check(r.module+" current overlay whole body",curr?.full_source===r.full_current_source);
  check(r.module+" current overlay pin",same(curr?.source,r.current_source));
 }
 for(const s of input.parent.subjects){
  const curr=byModule.get(s.module);
  check(s.module+" parent whole bytes unchanged",curr?.full_source===s.full_source);
  check(s.module+" parent identity unchanged",same(curr?.source,s.source));
 }
 const delta=input.literal_inverse;
 check("preentry source old identity",pin(delta.old_full_text,delta.old));
 check("preentry source current identity",pin(delta.current_full_text,delta.current));
 check("preentry forward exact",delta.old_full_text.replace(delta.region.before,delta.region.after)===delta.current_full_text);
 check("preentry reverse exact",delta.current_full_text.replace(delta.region.after,delta.region.before)===delta.old_full_text);
 check("preentry current source bound",delta.current_full_text===pure);
 check("fifteen ordered audits",c.subjects.reduce((n,s)=>n+s.literal_ordered_audits.length,0)===15);
 check("current172 accepted providers",c.import_closure.filter(r=>r.status==="ACCEPTED1006_EXACT").length===172);
 check("current29 pending including own",c.import_closure.filter(r=>r.status!=="ACCEPTED1006_EXACT").length===29);
 return {kind:"TEXT_IDENTITY_INTERFACE_CHECKS_ONLY",execution:{lean:false,certificate:false,source:false,controller:false,provider:false,native:false,refs:false},checks,count:checks.length,findings:checks.filter(c=>!c.ok)};
}
