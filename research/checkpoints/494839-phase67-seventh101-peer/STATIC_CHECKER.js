// Text-only Root101 independent review checker. No Lean/model/certificate/provider execution.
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


function reviewRoot101(data) {
  const checks=[];
  const check=(name,ok,detail)=>checks.push({name,ok:!!ok,...(detail===undefined?{}:{detail})});
  const tidy=s=>s.replace(/\s+/g," ").trim();
  const ident=s=>({git_blob:sha1Text("blob "+unescape(encodeURIComponent(s)).length+"\0"+s),bytes:unescape(encodeURIComponent(s)).length,sha256:sha256Text(s)});
  const pin=(name,raw,p)=>{const q=ident(raw);for(const k of ["git_blob","bytes","sha256"])check(name+"."+k,q[k]===p[k]);};
  const byModule=new Map(data.parent_whole.map(x=>[x.module,x]));
  const declarations=new Map();
  for(const x of data.subjects) {
    pin(x.module,x.full_source,x.source);
    check(x.module+".source_only",x.status==="SOURCE_ONLY_NEW_OUTSIDE_FROZEN_NATIVE58");
    check(x.module+".readback",x.readback===true);
    check(x.module+".imports",JSON.stringify(x.imports)===JSON.stringify([...x.full_source.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
    check(x.module+".options",JSON.stringify(x.options)===JSON.stringify(x.full_source.split("\n").filter(l=>l.startsWith("set_option "))));
    check(x.module+".audits",JSON.stringify(x.literal_ordered_audits)===JSON.stringify(x.full_source.split("\n").filter(l=>l.startsWith("#print axioms "))));
    check(x.module+".no_proof_placeholder",!/\b(sorry|admit|axiom)\b/.test(x.full_source));
    check(x.module+".no_native_eval",!/#eval|native_decide/.test(x.full_source));
    byModule.set(x.module,x);
    const ds=parseLeanText(x.full_source,x.module,x.source);
    for(const d of ds)declarations.set(d.module+"."+d.name,d);
  }
  check("exact_own20",data.own_declarations.length===20);
  for(const d of data.own_declarations) {
    const q=declarations.get(d.module+"."+d.name);
    check(d.qualified_name+".exists",!!q);
    check(d.qualified_name+".full_type",q?.full_type===d.full_type);
    check(d.qualified_name+".full_body",q?.full_declaration===d.full_declaration);
    check(d.qualified_name+".visibility",q?.visibility===d.visibility);
    check(d.qualified_name+".source",q?.source.git_blob===d.source.git_blob);
  }
  for(const x of data.selected_whole) {
    pin(x.module,x.full_source,x.source);
    const authority=byModule.get(x.module);
    check(x.module+".parent_bytes",authority?.full_source===x.full_source);
    check(x.module+".parent_pin",JSON.stringify(authority?.source)===JSON.stringify(x.source));
    check(x.module+".parent_status",authority?.status===x.status);
    const cone=data.parent_cone.find(r=>r.module===x.module);
    check(x.module+".cone_pin",cone?.source.git_blob===x.source.git_blob);
    const ds=parseLeanText(x.full_source,x.module,x.source);
    for(const d of ds)declarations.set(d.module+"."+d.name,d);
  }
  check("selected24_contracts",data.contracts.length===24);
  for(const d of data.contracts) {
    const q=declarations.get(d.module+"."+d.name);
    check(d.qualified_name+".selected_exists",!!q);
    check(d.qualified_name+".selected_whole_body",q?.full_declaration===d.full_declaration);
    const type=d.name==="norm"?q?.full_declaration.split("\n  |")[0]:q?.full_type;
    check(d.qualified_name+".selected_type",type===d.full_type);
    check(d.qualified_name+".selected_visibility",q?.visibility===d.visibility);
    check(d.qualified_name+".selected_source",q?.source.git_blob===d.source.git_blob);
  }
  const base="P196.W20ScalarT240.";
  const ownA=base+"Terminal67EightSeventhIncomingAlgebra",ownX=base+"Terminal67EightSeventhIncomingActual";
  const parX=base+"Terminal72FourSeventhPreimageActual";
  const d=(m,n)=>declarations.get(m+"."+n);
  const raw=data.subjects[1].full_source;
  for(const b of data.private_bindings) {
    const w=byModule.get(b.binding_module),target=byModule.get(b.target_module);
    check(b.alias+".whole_binding",w?.full_source.includes(b.full_binding));
    check(b.alias+".whole_target",target?.full_source.includes(b.target_declaration.full_declaration));
    check(b.alias+".binding_pin",w?.source.git_blob===b.binding_source.git_blob);
    check(b.alias+".target_pin",target?.source.git_blob===b.target_source.git_blob);
    check(b.alias+".private_target",b.target_declaration.visibility==="private");
    check(b.alias+".mkprivate_module",b.full_binding.includes("`"+b.target_module));
    check(b.alias+".mkprivate_name",b.full_binding.includes("`"+b.target_qualified_name));
    check(b.alias+".own_local",raw.includes("private abbrev "+b.target_name+" := "+b.alias));
    for(const route of [[ownX,...b.import_route],b.target_import_route]) {
      for(let i=0;i+1<route.length;i++) {
        const src=byModule.get(route[i]);
        check(b.alias+".import_route."+route[i]+"->"+route[i+1],src?.full_source.split("\n").includes("import "+route[i+1]));
      }
    }
  }
  check("private_image_value_parent_exact",d(ownX,"image_value").full_declaration===d(parX,"image_value")?.full_declaration);
  const binderList=header=>[...header.split(": Prop where")[0].matchAll(/\(([\w\s]+)\s*:\s*(Nat|Fin 2|Fin 19)\)/g)]
    .flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]}))).filter(x=>!["width","base"].includes(x.name));
  const parentB=binderList(d(parX,"OriginalProfile").full_type),ownB=binderList(d(ownX,"OriginalProfile").full_type);
  check("parent97",parentB.length===97);check("total101",ownB.length===101);
  check("four_new_exact",JSON.stringify(ownB.slice(97))===JSON.stringify([{name:"p67",type:"Nat"},{name:"p68",type:"Nat"},{name:"K67",type:"Fin 2"},{name:"K68",type:"Fin 2"}]));
  for(let i=0;i<parentB.length;i++)check("retained_witness_"+i,JSON.stringify(parentB[i])===JSON.stringify(ownB[i]));
  const parentNames=parentB.map(x=>x.name),allNames=ownB.map(x=>x.name);
  check("full_parent_field",tidy(d(ownX,"OriginalProfile").full_type).includes("prior : Terminal72FourSeventhPreimage.OriginalProfile width rows base "+parentNames.join(" ")));
  const ownP=d(ownX,"caps_phase57_five_seventeen_four69two_seventh67_profile");
  const parP=d(parX,"caps_phase57_five_seventeen_four69two_seventh72_profile");
  const caller=x=>x.full_type.slice(x.full_type.indexOf("(width"),x.full_type.indexOf(" :\n    ∃"));
  check("caller_unchanged",caller(ownP)===caller(parP));
  const ebs=x=>[...x.full_type.matchAll(/∃\s+([\w\s]+)\s*:\s*(Nat|Fin 2|Fin 19),/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
  check("existentials_match101",JSON.stringify(ebs(ownP))===JSON.stringify(ownB));
  check("existentials_parent97",JSON.stringify(ebs(parP))===JSON.stringify(parentB));
  check("parent_obtain_order",ownP.full_declaration.includes("obtain ⟨"+parentNames.join(",")+",old⟩"));
  check("profile_constructor_order",ownP.full_declaration.includes("exact ⟨"+allNames.join(",")+",profile⟩"));
  check("profile_adapter_order",tidy(ownP.full_declaration).includes("profile_original width rows hc base hb "+parentNames.join(" ")+" old"));
  const values=d(ownX,"caps_phase57_five_seventeen_four69two_seventh67_values");
  check("values_obtain_order",values.full_declaration.includes("obtain ⟨"+allNames.join(",")+",profile⟩"));
  check("values_original_caller",values.full_type.slice(values.full_type.indexOf("(width"),values.full_type.indexOf(" :\n    (Q"))===caller(parP));
  const fragments=[
    "have full := old.prior.prior.prior.prior",
    "Nat.le_trans (by decide : 7≤8) old.prior.prior.prior.width_eight",
    "full.prior.prior.prior.two_column full.prior.four69_two",
    "two.lval.trans full.columns.sixth67_eight",
    "two.zval.trans full.columns.sixth68_eighteen",
    "simpa only [l8] using two.q67","simpa only [z18] using two.q68",
    "actual_extend width rows hc base hb 67 6 (by decide) hw7",
    "actual_extend width rows hc base hb 68 6 (by decide) hw7",
    "width rows hc base hb 67 (by decide) (by decide) 7 (by decide) hw7 7 (by decide)",
    "width rows hc base hb 68 (by decide) (by decide) 7 (by decide) hw7 6 (by decide)",
    "actual_link width rows hc base hb 67 6 (by decide) hw7",
    "actual_link width rows hc base hb 68 6 (by decide) hw7",
    "link67.symm.trans old.cut67six_one",
    "source68_ports := by simpa only [←link68] using ports",
    "profile.columns.prior.sval.symm.trans profile.columns.s69_nine",
    "rw [←profile.columns.pvalue]","rw [←profile.columns.qvalue]"
  ];
  for(const [i,f]of fragments.entries())check("actual_attachment_"+i,tidy(raw).includes(tidy(f)));
  const chain=[
    ["Terminal72FourSeventhPreimageActual","Terminal73TenSixthIncoming"],
    ["Terminal73TenSixthIncomingActual","Terminal76OneSixthNextFifth"],
    ["Terminal76OneSixthNextFifthActual","Terminal0SixOneFifth"],
    ["Terminal0SixOneFifthActual","Terminal65SeventeenElevenTwelveNineNextOne"],
    ["Terminal65SeventeenElevenTwelveNineNextOneActual","Terminal65SeventeenElevenTwelveNineNextFifteen"],
    ["Terminal65SeventeenElevenTwelveNineNextFifteenActual","Terminal65SeventeenElevenTwelveNineFifteen"],
    ["Terminal65SeventeenElevenTwelveNineFifteenActual","Terminal65SeventeenElevenTwelveNineSixth"]
  ];
  for(const [m,p]of chain)check("prior_chain_"+m,tidy(d(base+m,"OriginalProfile").full_type).includes("prior : "+p+".OriginalProfile"));
  const ports=d(base+"Terminal65SeventeenElevenTwelveNineNextOneActual","ColumnProfile").full_type;
  for(const f of ["sval : s=(Q rows base 69).getD 5 0","sixth67_eight : (Q rows base 67).getD 5 0=8","cut67six_one : H rows base 67 6=1","sixth68_eighteen : (Q rows base 68).getD 5 0=18","selected : (s=4 ∨ s=9)"])
    check("retained_port_"+f,ports.includes(f));
  check("internal_width_parent",d(base+"Terminal0SixOneFifthActual","OriginalProfile").full_type.includes("width_eight : 8≤width"));
  const two=d(base+"Terminal65SeventeenElevenTwelveNineSixthActual","TwoColumnProfile").full_type;
  for(const f of ["lval : l=(Q rows base 67).getD 5 0","zval : z=(Q rows base 68).getD 5 0","q67 : (Q rows base 67).take 6=[11,8,10,9,15,l]","q68 : (Q rows base 68).take 6=[3,18,1,0,11,z]"])
    check("two_column_"+f,two.includes(f));
  check("own_audits5plus4",data.subjects[0].literal_ordered_audits.length===5&&data.subjects[1].literal_ordered_audits.length===4);
  const expectedAudits=[["image67","image68","incoming_certificate","source_values","retained_cut68"],["profile_columns","profile_original","caps_phase57_five_seventeen_four69two_seventh67_profile","caps_phase57_five_seventeen_four69two_seventh67_values"]];
  for(let i=0;i<2;i++)for(let j=0;j<expectedAudits[i].length;j++)check("audit_"+i+"_"+j,data.subjects[i].literal_ordered_audits[j]==="#print axioms "+expectedAudits[i][j]);
  check("certificate_closed_forall",d(ownA,"incoming_certificate").full_type.startsWith("theorem incoming_certificate : ∀ (p : Fin 19) (a b : Fin 2),"));
  check("certificate_kernel_only",d(ownA,"incoming_certificate").full_declaration.endsWith("  unfold IncomingPort\n  decide +kernel\n"));
  check("no_assumed_finite_result",data.subjects[0].full_source.includes("def IncomingPort")&&!data.subjects[0].full_source.includes("axiom incoming"));
  return {scope:"Text/hash/import/contract checks only; no Lean, model, certificate, guard or provider execution.",checks,check_count:checks.length,findings:checks.filter(x=>!x.ok)};
}
