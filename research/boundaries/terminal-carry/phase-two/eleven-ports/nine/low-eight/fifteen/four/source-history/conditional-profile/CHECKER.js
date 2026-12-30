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

function verifyFifthFour(input){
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
  const file=input.addition.operations.find(x=>x.path===s.relative_source);
  check(s.module+" whole addition forward",file?.before===null&&file.after.full_text===s.full_source&&same(file.after.source,s.source));
  check(s.module+" addition inverse empty predecessor",file?.before===null);
 }

 const raw=c.subjects[1].full_source,pure=c.subjects[0].full_source;
 const bits=input.fin_names.join(" ");
 check("60 old distinct Fin2 witnesses",input.fin_names.length===60&&new Set(input.fin_names).size===60);
 check("whole Low13Sixth prior retained",raw.includes("prior : Terminal2ElevenNineLowEightFifteenLow13Sixth.ActualProfile "+input.prior_args));
 check("old60 exact structure binder",raw.includes("("+bits+" : Fin 2)"));
 check("conditional seven fresh bits",raw.includes("∃ J11 J12 N13 N14 N15 N16 N17 : Fin 2,"));
 check("conditional seven actual coordinates",raw.includes("∃ S11 T12 Y13 R14 S15 T16 U17 : Nat,"));
 check("width9 inherited internally",raw.includes("have hw9 := full.prior.prior.prior.width_nine"));
 for(const e of input.edges){
  check("actual depth/crop "+e.row,raw.includes(e.row+" (by decide) "+e.src+" (by decide) hw"+e.src+" "+e.dst+" (by decide)"));
  check("actual cut binding "+e.cut,raw.includes(e.cut+".val=highCarryAt (Q rows base "+e.row+") (scalarCarry (base+"+e.row+")) "+e.src));
  check("scalar image "+e.target,raw.includes("have "+e.target+"image : "+e.target+"="+e.rhs));
  check("retained actual forward "+e.row,raw.includes("image"+e.row+" := out"+e.row));
 }
 for(const v of input.coordinates){
  check("actual coordinate "+v.v,raw.includes(v.v+"=(Q rows base "+v.row+").getD "+v.index+" 0"));
  check("actual literal row "+v.row,raw.includes("have q"+v.row+" : (Q rows base "+v.row+").take "+(v.index+1)+"="+v.list));
  check("actual length "+v.row,raw.includes("have len"+v.row+" : (Q rows base "+v.row+").length=width"));
  check("actual coordinate retained "+v.v,raw.includes(v.v+"value := rfl"));
 }
 for(const l of input.links){
  check("same-row recurrence "+l.row,raw.includes("have rec"+l.row+" := highCarryAt_eq (Q rows base "+l.row+") (scalarCarry (base+"+l.row+")) "+l.index));
  check("separate fresh recurrence "+l.row,raw.includes("←"+l.cut+"cut] at rec"+l.row));
  check("recurrence retained "+l.row,raw.includes("link"+l.row+" := link"+l.row));
 }
 check("separate actual17 cut5",raw.includes("N17.val=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 5"));
 check("old17 is cut4",raw.includes("e=highCarryAt (Q rows base 17) (scalarCarry (base+17)) 4"));
 check("old12 is cut6",raw.includes("m=highCarryAt (Q rows base 12) (scalarCarry (base+12)) 6"));
 check("old14 is cut5",raw.includes("b=highCarryAt (Q rows base 14) (scalarCarry (base+14)) 5"));
 check("old16 is cut5",raw.includes("d=highCarryAt (Q rows base 16) (scalarCarry (base+16)) 5"));
 check("original full future retained and consumed",raw.includes("using full.prior.prior.future"));
 check("C15zero branch constructive",raw.includes("by_cases czero : C15.val=0")&&raw.includes("exact False.elim (outgoing_zero_excluded"));
 check("target pair retained",raw.includes("C15one := C15one")&&raw.includes("E17zero := E17zero"));
 check("Q17 exact crop5to4",raw.includes("congrArg (fun xs : List Nat => xs.take 4) col.q17"));
 check("same C15 cut used in moving16",raw.includes("U17=fifth17 T16 C15.val N16.val"));
 check("pure dependent source16 literal",pure.includes("(step 16 [17,2,14,1,11+c,t] d).getD 4 0=fifth17 t c d"));
 check("pure source16 low carry retained",pure.includes("(t+(11+c)/10)%10+(11+c+(t+d)/10)%10"));
 check("pure incoming old11 gate",pure.includes("(old11 : (s+j)/10=0)"));
 check("pure lower2",pure.includes("2≤y := by"));
 check("pure outgoing old13 and old15 zero",pure.includes("(old13 : (y+a)/10=0)")&&pure.includes("(old15 : (s+c)/10=0)"));
 check("pure outgoing distinct target17 one",pure.includes("(old17 : (u+e)/10=1)"));
 check("no new finite classifier",!pure.includes("decide +kernel")&&!raw.includes("decide +kernel"));
 const newDecl=c.own_declarations.find(d=>d.name==="caps_phase2_eleven_nine_low_eight_fifteen_four_profile");
 const oldDecl=input.parent.own_declarations.find(d=>d.name==="caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile");
 const beforeReturn=x=>x.slice(0,x.indexOf(" :\n    ∃")).replace(/^theorem \S+/,"theorem CALLER");
 check("original caller hypotheses exact",beforeReturn(newDecl.full_type)===beforeReturn(oldDecl.full_type));
 const existential=x=>x.slice(x.indexOf(" :\n    ∃"),x.indexOf("      ActualProfile"));
 check("public existential witness order exact",existential(newDecl.full_type)===existential(oldDecl.full_type));
 check("public full prior applied",raw.includes("Terminal2ElevenNineLowEightFifteenLow13Sixth.caps_phase2_eleven_nine_low_eight_fifteen_low13_sixth_profile"));
 check("thirteen literal audits",c.subjects.reduce((n,s)=>n+s.literal_ordered_audits.length,0)===13);
 check("203 recursive modules",c.import_closure.length===203);
 check("172 accepted providers",c.import_closure.filter(r=>r.status==="ACCEPTED1006_EXACT").length===172);
 check("31 pending including own",c.import_closure.filter(r=>r.status!=="ACCEPTED1006_EXACT").length===31);
 return {kind:"TEXT_IDENTITY_INTERFACE_CHECKS_ONLY",execution:{lean:false,certificate:false,source:false,controller:false,provider:false,native:false,refs:false},checks,count:checks.length,findings:checks.filter(c=>!c.ok)};
}
