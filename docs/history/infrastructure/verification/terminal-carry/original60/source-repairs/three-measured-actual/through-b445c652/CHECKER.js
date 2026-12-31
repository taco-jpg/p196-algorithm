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






const checkOriginal60ActualRepairs = function checkOriginal60ActualRepairs(api,H,baselineRegistry,baselineLedger,selection){
 const rows=[],failures=[];
 const check=(name,ok,detail=null)=>{rows.push({name,ok:!!ok,...(detail===null?{}:{detail})});if(!ok)failures.push(name);};
 const bytes=s=>unescape(encodeURIComponent(s)).length;
 const pinEq=(a,b)=>!!a&&!!b&&a.git_blob===b.git_blob&&a.bytes===b.bytes&&a.sha256===b.sha256;
 const canon=x=>Array.isArray(x)?x.map(canon):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canon(x[k])])):x;
 const equal=(a,b)=>JSON.stringify(canon(a))===JSON.stringify(canon(b));
 const identity=(label,raw,p)=>{check(label+".bytes",bytes(raw)===p.bytes);check(label+".sha256",H.sha256Text(raw)===p.sha256);check(label+".git",H.gitBlobText(raw)===p.git_blob);};
 const selectMap=new Map(selection.subjects.map(x=>[x.module,x]));
 const registryMap=new Map(baselineRegistry.map(x=>[x.module,x]));
 const sourceMap=new Map(api.whole_defining_sources.map(x=>[x.module,x]));
 const declMap=new Map(api.complete_retained_declarations.map(x=>[x.module+"::"+x.qualified_name,x]));
 const ownMap=new Map(api.subjects.map(x=>[x.module,x]));
 let totalHeaders=0,otherBodies=0,audits=0;
 check("ownedIndices",equal(api.subjects.map(x=>x.original60_index),[2,11,21]));
 check("executionBoundary",Object.values(api.execution).every(x=>x===false||x===0));
 for(const r of api.whole_inverse.content.repairs){
  const label="source"+r.index,subject=api.subjects.find(x=>x.original60_index===r.index),selected=selection.subjects[r.index];
  identity(label+".old",r.full_old_source,r.old_source);
  identity(label+".current",r.full_current_source,r.current_source);
  check(label+".selectedOriginal",pinEq(selected.source,r.old_source)&&selected.module===r.module);
  check(label+".subjectCurrent",pinEq(subject.source,r.current_source)&&subject.full_source===r.full_current_source);
  check(label+".fresh",r.current_source.git_blob!==r.old_source.git_blob&&!baselineLedger.consumed_source_ids.includes(r.current_source.git_blob)&&!selection.subjects.some(x=>x.source.git_blob===r.current_source.git_blob));
  let forward=r.full_old_source;
  for(let j=0;j<r.operations.length;j++){
   const op=r.operations[j];check(label+".forward"+j+".slice",forward.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
   check(label+".forward"+j+".utf8",bytes(forward.slice(0,op.offset_utf16))===op.offset_bytes);
   forward=forward.slice(0,op.offset_utf16)+op.replacement+forward.slice(op.offset_utf16+op.old.length);
  }
  check(label+".wholeForward",forward===r.full_current_source);
  let reverse=r.full_current_source;
  for(let j=0;j<r.inverse_operations.length;j++){
   const op=r.inverse_operations[j];check(label+".reverse"+j+".slice",reverse.slice(op.offset_utf16,op.offset_utf16+op.old.length)===op.old);
   check(label+".reverse"+j+".utf8",bytes(reverse.slice(0,op.offset_utf16))===op.offset_bytes);
   reverse=reverse.slice(0,op.offset_utf16)+op.replacement+reverse.slice(op.offset_utf16+op.old.length);
  }
  check(label+".wholeReverse",reverse===r.full_old_source);
  const before=H.parseLeanText(r.full_old_source,r.module,r.old_source),after=H.parseLeanText(r.full_current_source,r.module,r.current_source);
  check(label+".declarationCount",before.length===after.length&&after.length===r.header_count);
  totalHeaders+=after.length;
  for(let j=0;j<after.length;j++){
   const a=after[j],b=before[j],bodyChanged=r.changed_declarations.includes(a.name);
   check(label+".header."+a.name,a.name===b.name&&a.kind===b.kind&&a.visibility===b.visibility&&a.full_type===b.full_type);
   check(label+".body."+a.name,bodyChanged?a.full_declaration!==b.full_declaration:a.full_declaration===b.full_declaration);
   if(!bodyChanged)otherBodies++;
   if(a.kind==="structure")check(label+".structure."+a.name,a.full_declaration===b.full_declaration);
   const copied=api.own_declarations.find(x=>x.module===a.module&&x.qualified_name===a.qualified_name);
   check(label+".apiDeclaration."+a.name,!!copied&&copied.full_type===a.full_type&&copied.full_declaration===a.full_declaration&&pinEq(copied.source,r.current_source));
  }
  const getLines=(raw,re)=>raw.split("\n").filter(x=>re.test(x));
  const imports=getLines(r.full_current_source,/^import /).map(x=>x.slice(7));
  const options=getLines(r.full_current_source,/^set_option /);
  const literal=getLines(r.full_current_source,/^#print axioms /);
  check(label+".imports",equal(imports,selected.imports)&&equal(imports,getLines(r.full_old_source,/^import /).map(x=>x.slice(7))));
  check(label+".options",equal(options,selected.options)&&equal(options,getLines(r.full_old_source,/^set_option /)));
  check(label+".orderedAudits",equal(literal,selected.literal_ordered_audits)&&equal(literal,r.literal_ordered_audits)&&equal(literal,subject.literal_ordered_audits));
  check(label+".auditQualified",equal(selected.audits,subject.audits));audits+=literal.length;
  const evidence=r.evidence,files=evidence.records;
  for(const [name,file] of Object.entries(files)){identity(label+".original."+name,file.raw,file.identity);if(file.parsed)check(label+".original."+name+".parsed",equal(JSON.parse(file.raw),file.parsed));}
  const receipt=files["RECEIPT.json"].parsed,marker=files["SOURCE_CONSUMED.json"].parsed;
  check(label+".receiptReject",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&receipt.adoptable_object===false);
  check(label+".receiptSource",receipt.module===r.module&&pinEq(receipt.source,r.old_source));
  check(label+".marker",marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&marker.target.index===r.index&&marker.target.module===r.module&&pinEq(marker.target.source,r.old_source));
  check(label+".sourceEvidence",files["SOURCE.lean.txt"].raw===r.full_old_source);
  check(label+".limits",receipt.limits.timeout_seconds===1200&&receipt.limits.address_space_bytes===6442450944&&receipt.limits.jobs===1&&equal(receipt.limits,marker.limits));
  for(const [key,name] of [["stdout","STDOUT.txt"],["stderr","STDERR.txt"]])check(label+"."+key+"Receipt",receipt[key].bytes===files[name].identity.bytes&&receipt[key].sha256===files[name].identity.sha256);
  check(label+".measuredError",files["STDOUT.txt"].raw.includes("error:")&&files["STDOUT.txt"].raw.includes("sorryAx"));
  check(label+".noIntroducedUnsafeProof",!/\bsorry\b|\badmit\b|\bunsafe\b|\bnative_decide\b/.test(r.full_current_source));
 }
 check("preservedHeaderCount",totalHeaders===27);
 check("preservedOtherBodyCount",otherBodies===24);
 check("orderedAuditCount",audits===9);
 for(const s of api.whole_defining_sources){
  identity("supplier."+s.module,s.full_source,s.source);
  const authority=registryMap.get(s.module)||selectMap.get(s.module);
  check("supplier."+s.module+".authority",!!authority&&pinEq(s.source,authority.source)&&equal(s.imports,authority.imports));
  check("supplier."+s.module+".literalImports",equal(s.imports,s.full_source.split("\n").filter(x=>x.startsWith("import ")).map(x=>x.slice(7))));
 }
 for(const d of api.complete_retained_declarations){
  const s=sourceMap.get(d.module),label="retained."+d.qualified_name+"."+d.module;
  check(label+".source",!!s&&pinEq(d.source,s.source));
  check(label+".nonempty",d.full_type.trim().length>0&&d.full_declaration.trim().length>0);
  check(label+".literal",!!s&&s.full_source.slice(d.source_start_utf16,d.source_start_utf16+d.full_declaration.length)===d.full_declaration);
  identity(label+".declaration",d.full_declaration,d.declaration_identity);
  check(label+".header",d.full_declaration.startsWith(d.full_type));
 }
 for(const d of api.direct_contracts){
  const bound=declMap.get(d.module+"::"+d.qualified_name);
  check("direct."+d.qualified_name+".exact",!!bound&&d.full_type===bound.full_type&&d.full_declaration===bound.full_declaration&&pinEq(d.source,bound.source));
  check("direct."+d.qualified_name+".callers",d.callers.length>0&&d.callers.every(x=>ownMap.has(x.module)&&pinEq(x.source,ownMap.get(x.module).source)));
 }
 for(const a of api.private_aliases){
  const b=sourceMap.get(a.binding_module),t=sourceMap.get(a.target_module),d=declMap.get(a.target_module+"::"+a.target_declaration.qualified_name);
  check("alias."+a.alias+".binding",!!b&&pinEq(b.source,a.binding_source)&&b.full_source.includes(a.full_binding));
  check("alias."+a.alias+".target",!!t&&pinEq(t.source,a.target_source)&&!!d&&d.full_declaration===a.target_declaration.full_declaration&&d.visibility==="private");
  for(const c of a.callers)check("alias."+a.alias+".caller"+c.index,ownMap.get(c.module)?.full_source.includes(c.local_alias)&&c.local_alias.endsWith(a.alias));
 }
 const order=api.dependency_boundary.topological_order,position=new Map(order.map((m,i)=>[m,i]));
 check("boundary.unique",new Set(order).size===order.length&&order.length===429);
 for(const n of api.dependency_boundary.modules){
  const authority=ownMap.get(n.module)||registryMap.get(n.module)||selectMap.get(n.module);
  check("boundary."+n.module+".source",!!authority&&pinEq(authority.source,n.source));
  check("boundary."+n.module+".imports",!!authority&&equal(authority.imports,n.imports));
  if(n.status==="ACCEPTED_BASELINE1038_RESTORE_ONLY")check("boundary."+n.module+".accepted",registryMap.has(n.module));
 }
 for(const e of api.dependency_boundary.import_edges){
  const isSDK=api.dependency_boundary.sdk_modules.includes(e.imported);
  check("edge."+e.importer+"->"+e.imported,isSDK||position.has(e.imported)&&position.get(e.imported)<position.get(e.importer));
 }
 check("boundary.counts",api.dependency_boundary.counts.accepted_baseline1038===422&&api.dependency_boundary.counts.selected60_unreconciled===4&&api.dependency_boundary.counts.fresh_own_repairs===3);
 const two=api.subjects.find(x=>x.original60_index===2).full_source,eleven=api.subjects.find(x=>x.original60_index===11).full_source,twentyone=api.subjects.find(x=>x.original60_index===21).full_source;
 check("specific.2.negativeConditional",two.includes("rw [h, if_neg (by decide : (5 : Nat) ≠ 0)] at eqn"));
 check("specific.2.retainedBitBound",two.includes("have bb : b.val≤1 := Nat.le_of_lt_succ b.isLt"));
 check("specific.2.retainedRecurrence",two.includes("change l6.val=((if x=0 then 1 else 10)+b.val)/10 at rec6"));
 check("specific.11.appendedTakeValue",eleven.includes("(Terminal11LowSixth.prefix11 1 n.val++[r.val]).getD 4 0 :=\n          take_value _ _ 6 4 (by decide) qhigh"));
 check("specific.11.definitionalFinish",eleven.includes("_ = (Terminal11LowSixth.prefix11 1 n.val).getD 4 0 := by rfl"));
 const prefix=declMap.get("P196.W20ScalarT240.Terminal11LowSixthAlgebra::W20ScalarT240.Terminal11LowSixth.prefix11");
 check("specific.11.fiveConsDefinition",prefix.full_declaration.includes("[1,7,5*k,10*(1-k)+(if j<2 then 2 else 7),[11,15+k,1,5+k].getD j 0]"));
 check("specific.21.joinedIdentifier",twentyone.includes("exact Terminal65ThirteenEightFourteenSixSevenClosed.caps_phase65_thirteen_eight_fourteen_six_seven_excluded\n    width rows hc base hb p.q65"));
 const callee=declMap.get("P196.W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosedActual::W20ScalarT240.Terminal65ThirteenEightFourteenSixSevenClosed.caps_phase65_thirteen_eight_fourteen_six_seven_excluded");
 check("specific.21.exactEntry",callee.full_type.includes("(entry : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7]) : False")&&twentyone.includes("q65 : (rows.getD (base+65) []).take 6=[5,13,8,14,16,7]"));
 return{schema:"p196.original60.actual_repair_text_checks.v1",scope:"Text identity, preservation, import authority and source-interface comparison only; no Lean/source/certificate evaluation.",count:rows.length,failed:failures.length,failures,rows};
};
