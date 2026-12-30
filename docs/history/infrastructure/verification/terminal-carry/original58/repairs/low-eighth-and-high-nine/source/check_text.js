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



function checkFrontier58(d) {
 const checks=[],check=(name,ok)=>checks.push({name,ok:!!ok}),bytes=s=>unescape(encodeURIComponent(s)).length;
 const pin=(label,s,p)=>{check(label+".bytes",bytes(s)===p.bytes);check(label+".sha256",sha256Text(s)===p.sha256);check(label+".git",sha1Text("blob "+bytes(s)+"\0"+s)===p.git_blob);};
 const byModule=new Map(d.whole_sources.map(x=>[x.module,x])),byDecl=new Map();
 for(const w of d.whole_sources){
  pin(w.module,w.full_source,w.source);
  check(w.module+".imports",JSON.stringify([...w.full_source.matchAll(/^import (.+)$/gm)].map(m=>m[1]))===JSON.stringify(w.imports));
  for(const x of parseLeanText(w.full_source,w.module,w.source))byDecl.set(x.module+"."+x.name,x);
 }
 for(const x of d.declarations){
  const actual=byDecl.get(x.module+"."+x.name);
  check(x.qualified_name+".body",actual?.full_declaration===x.full_declaration);
  check(x.qualified_name+".type",(x.name==="norm"?actual?.full_declaration.split("\n  |")[0]:actual?.full_type)===x.full_type);
  check(x.qualified_name+".visibility",actual?.visibility===x.visibility);
  check(x.qualified_name+".source",actual?.source.git_blob===x.source.git_blob);
 }
 for(const x of d.direct_contracts)check(x.qualified_name+".direct_nonempty",x.full_type.length>0&&byDecl.get(x.module+"."+x.name)?.full_declaration===x.full_declaration);
 for(const b of d.bindings){
  check(b.alias+".binding",byModule.get(b.binding_module)?.full_source.includes(b.full_binding));
  check(b.alias+".binding_pin",byModule.get(b.binding_module)?.source.git_blob===b.binding_source.git_blob);
  check(b.alias+".target",byModule.get(b.target_module)?.full_source.includes(b.target_declaration.full_declaration));
  check(b.alias+".target_pin",byModule.get(b.target_module)?.source.git_blob===b.target_source.git_blob);
  check(b.alias+".private",b.target_declaration.visibility==="private");
 }
 for(const r of d.inverse.replacements){
  pin("old"+r.index,r.original_full_source,r.original_source);pin("new"+r.index,r.current_full_source,r.current_source);
  let f=r.original_full_source;
  for(const [i,e]of r.edits.entries()){check(r.index+".forward"+i,f.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);f=f.slice(0,e.offset_utf16)+e.after+f.slice(e.offset_utf16+e.before.length);}
  check(r.index+".whole_forward",f===r.current_full_source);
  let b=r.current_full_source;
  for(const [i,e]of [...r.edits].reverse().entries()){check(r.index+".reverse"+i,b.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);b=b.slice(0,e.offset_utf16)+e.before+b.slice(e.offset_utf16+e.after.length);}
  check(r.index+".whole_reverse",b===r.original_full_source);
  const oldDs=parseLeanText(r.original_full_source,r.module,r.original_source),newDs=parseLeanText(r.current_full_source,r.module,r.current_source);
  check(r.index+".decl_order",JSON.stringify(oldDs.map(x=>x.name))===JSON.stringify(newDs.map(x=>x.name)));
  for(const prefix of ["set_option ","#print axioms "])check(r.index+"."+prefix,JSON.stringify(r.original_full_source.split("\n").filter(l=>l.startsWith(prefix)))===JSON.stringify(r.current_full_source.split("\n").filter(l=>l.startsWith(prefix))));
  const changedTypes=r.index===67?["finite_eighth","eighth_values","finite_width_eight","source_width_eight_impossible"]:r.index===68?["ActualProfile"]:[];
  const changedBodies=r.index===28?["caps_phase7_four_high9_forces_low7"]:r.index===67?changedTypes:["ActualProfile","profile_low_eighth"];
  for(const o of oldDs){const n=newDs.find(x=>x.name===o.name);check(r.index+"."+o.name+".header_scope",(o.full_type!==n.full_type)===changedTypes.includes(o.name));check(r.index+"."+o.name+".body_scope",(o.full_declaration!==n.full_declaration)===changedBodies.includes(o.name));}
  if(r.evidence.receipt){
   const receipt=JSON.parse(r.evidence.receipt.full_raw),marker=JSON.parse(r.evidence.consumed_marker.full_raw);
   for(const key of ["receipt","consumed_marker","stdout","stderr"])pin(r.index+"."+key,r.evidence[key].full_raw,r.evidence[key].pin);
   check(r.index+".rejected",receipt.status==="REJECTED"&&receipt.original_invocations===1&&!receipt.adoptable_object);
   check(r.index+".receipt_source",["git_blob","bytes","sha256"].every(k=>receipt.source[k]===r.original_source[k]));
   check(r.index+".consumed",marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false);
   check(r.index+".limits",receipt.limits.timeout_seconds===1200&&receipt.limits.address_space_bytes===6442450944&&receipt.limits.jobs===1);
  }
 }

 const pure=d.subjects.find(x=>x.module.endsWith("LowEighthAlgebra"));
 const actual=d.subjects.find(x=>x.module.endsWith("LowEighthActual"));
 const negative=d.subjects.find(x=>x.module.endsWith("Rejected0409"));
 const oldPure=d.inverse.replacements.find(x=>x.index===67);
 const oldActual=d.inverse.replacements.find(x=>x.index===68);
 const definitionRegion=s=>s.slice(s.indexOf("def pValue"),s.indexOf("\ntheorem finite_eighth"));
 const originalDefs=definitionRegion(oldPure.original_full_source).trimEnd();
 check("old67.model_definitions_preserved",definitionRegion(pure.full_source).trimEnd()===originalDefs);
 check("negative.exact_renamed_original_definitions",negative.full_source.includes(originalDefs));
 check("negative.distinct_namespace",negative.full_source.includes("namespace W20ScalarT240.Terminal2ElevenFourThirteenLowEighthRejected0409"));
 check("negative.old_eighth_instantiation",negative.full_source.includes("old 0 0 2 0 0 0 gates_witness"));
 check("negative.old_width_instantiation",negative.full_source.includes("old 1 0 0 0 0 0 gates_witness (by decide +kernel)"));
 check("negative.no_caps_construction",negative.full_source.includes("These local counterexamples do not assert a caps construction."));
 pin("negative.current",negative.full_source,negative.source);
 check("negative.inverse_addition",d.inverse.new_file.full_source===negative.full_source&&d.inverse.new_file.source.git_blob===negative.source.git_blob);
 for(const name of ["finite_eighth","eighth_values","finite_width_eight","source_width_eight_impossible"]){
  const decl=byDecl.get(pure.module+"."+name);
  check("corrected."+name+".explicit_upper",decl.full_type.includes("getD 6 0≤8"));
 }
 check("pure.four_finite_eighth_upper_calls",(pure.full_source.match(/exact finite_eighth [^\n]+ a b c gates upper/g)||[]).length===4);
 check("pure.twelve_finite_width_upper_calls",(pure.full_source.match(/a b c gates upper tail3/g)||[]).length===12);
 const oldA=parseLeanText(oldActual.original_full_source,actual.module,oldActual.original_source);
 const newA=parseLeanText(actual.full_source,actual.module,actual.source);
 const op=oldA.find(x=>x.name==="ActualProfile"),np=newA.find(x=>x.name==="ActualProfile");
 check("actual.same_profile_parameters",op.full_type.split(": Prop where")[0]===np.full_type.split(": Prop where")[0]);
 const bits=s=>[...s.matchAll(/\(([^()]*?) : Fin 2\)/g)].flatMap(m=>m[1].trim().split(/\s+/));
 check("actual.forty_six_parameters",bits(op.full_type.split(": Prop where")[0]).length===46&&bits(np.full_type.split(": Prop where")[0]).length===46);
 check("actual.full_prior_retained",np.full_declaration.includes("prior : Terminal2ElevenFourThirteenLowSeventh.ActualProfile"));
 check("actual.additional_full_upper_history",np.full_declaration.includes("upper_history : ∃ v5 : Nat, ∃ J5 J6 J7 J8 J9 J10 : Fin 2,"));
 check("actual.upper_history_kept",actual.full_source.includes("upper_history := ⟨v5,J5,J6,J7,J8,J9,J10,upper_history⟩"));
 check("actual.later_source_five",actual.full_source.includes("have x5 : x=5 := old.forced_later.1")&&actual.full_source.includes("simpa only [x5] using old.later"));
 check("actual.generic_supplier_bound",actual.full_source.includes("Terminal5TenSixFourFiveSeventh.profile_four_five_seventh width rows hc base hb"));
 check("actual.same_actual_fifth_join",actual.full_source.includes("rw [←upper_history.value]")&&actual.full_source.includes("exact upper_history.bound"));
 check("actual.same_row5_upper_join",actual.full_source.includes("rw [←last5]\n    exact actual_upper"));
 check("actual.corrected_values_call",actual.full_source.includes("eighth_values p u n hp hu nb G2 G3 G4 gates upper"));
 check("actual.corrected_width_call",actual.full_source.includes("hb hp hu G2 G3 G4 gates upper tail2 tail3"));
 for(const name of ["profile_low_eighth","caps_phase2_eleven_four_thirteen_low_eighth_profile","caps_phase2_eleven_four_thirteen_low_eighth_values"]){
  check("actual."+name+".unchanged_public_header",oldA.find(x=>x.name===name).full_type===newA.find(x=>x.name===name).full_type);
 }
 const repaired28=d.subjects.find(x=>x.module.endsWith("High9DeadEndActual"));
 check("28.typed_exact_Q_bound",repaired28.full_source.includes("have bound : highCarryAt (Q rows base 7) (scalarCarry (base+7)) 7≤1 :="));
 const accepted=new Map(d.registry.map(x=>[x.module,x])),consumed=new Set(d.ledger.consumed_source_ids);
 const dispositions=new Map(d.record.dispositions.map(x=>[x.source.git_blob,x]));
 const order=new Map(d.order.map((m,i)=>[m,i])),coneMap=new Map(d.cone.map(x=>[x.module,x]));
 check("registry.count",d.registry.length===1022);
 check("ledger.unique683",consumed.size===683&&d.ledger.consumed_source_ids.length===683);
 check("record.partition",d.record.counts.pass===16&&d.record.counts.rejected===10&&d.record.counts.uninvoked===47&&d.record.counts.clean_audits===90);
 for(const node of d.cone){
  const a=accepted.get(node.module),outcome=dispositions.get(node.source.git_blob);
  if(node.status==="ACCEPTED1022_RESTORE_ONLY"){
   check(node.module+".registry_source",a&&["git_blob","bytes","sha256"].every(k=>a.source[k]===node.source[k]));
   check(node.module+".registry_object",a&&JSON.stringify(a.object)===JSON.stringify(node.object));
  }else{
   check(node.module+".pending_not_accepted",!a);
   check(node.module+".pending_not_consumed",!consumed.has(node.source.git_blob));
   check(node.module+".pending_whole_source",byModule.has(node.module));
   if(node.status==="ORIGINAL58_EXPLICIT_UNINVOKED_SOURCE_ONLY")check(node.module+".explicit_uninvoked",outcome?.classification==="EXPLICIT_UNINVOKED");
  }
  for(const imp of node.imports.filter(x=>x.startsWith("P196."))){
   check(node.module+"->"+imp+".complete",coneMap.has(imp));
   check(node.module+"->"+imp+".topological",order.get(imp)<order.get(node.module));
  }
 }
 for(const s of d.subjects){
  check(s.module+".fresh_not_consumed",!consumed.has(s.source.git_blob));
  check(s.module+".whole_source",byModule.get(s.module)?.full_source===s.full_source);
  check(s.module+".ordered_audits",JSON.stringify(s.literal_ordered_audits)===JSON.stringify(s.full_source.split("\n").filter(l=>l.startsWith("#print axioms "))));
  check(s.module+".no_placeholder",!/\b(?:sorry|admit|native_decide)\b|#eval|^\s*axiom\s/m.test(s.full_source));
 }
 for(const i of [28,67]){
  const r=d.inverse.replacements.find(x=>x.index===i),outcome=dispositions.get(r.original_source.git_blob);
  check("original"+i+".consumed_rejected",consumed.has(r.original_source.git_blob)&&outcome?.raw_status==="REJECTED"&&outcome.classification==="CONSUMED_COMPLETE");
 }
 const o68=dispositions.get(oldActual.original_source.git_blob);
 check("original68.uninvoked",o68?.classification==="EXPLICIT_UNINVOKED"&&!consumed.has(oldActual.original_source.git_blob));
 check("frozen_dependents.only68",d.known_dependents.length===1&&d.known_dependents[0].index===68);
 check("own_audits.eighteen",d.subjects.reduce((n,x)=>n+x.literal_ordered_audits.length,0)===18);
 check("cone.232",d.cone.length===232);
 check("whole.108",d.whole_sources.length===108);
 check("declarations.1197",d.declarations.length===1197);
 check("direct.25",d.direct_contracts.length===25);
 check("bindings.17",d.bindings.length===17);
 return {scope:"TEXT_HASH_CONTRACT_AND_METADATA_ONLY_NO_LEAN_MODEL_CLASSIFIER_OR_SOURCE_EXECUTION",check_count:checks.length,checks,findings:checks.filter(x=>!x.ok)};
}

