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



function reviewSix(inputs) {
 const {api:a,inverse:iv,index:idx,registry,ledger,record,authorities,sharedPeer}=inputs;
 const checks=[]; const add=(id,ok,evidence=null)=>checks.push({id,ok:!!ok,evidence});
 const canon=s=>s.trimEnd();
 const pinEq=(x,y)=>!!x&&!!y&&x.git_blob===y.git_blob&&x.bytes===y.bytes&&x.sha256===y.sha256;
 const pin=(raw)=>({git_blob:gitBlobText(raw),bytes:unescape(encodeURIComponent(raw)).length,sha256:sha256Text(raw)});
 const imports=raw=>[...raw.matchAll(/^import\s+(\S+)\s*$/gm)].map(m=>m[1]);
 const auditNames=raw=>{const ns=[...raw.matchAll(/^namespace\s+(\S+)/gm)][0]?.[1];return [...raw.matchAll(/^#print axioms\s+(\S+)\s*$/gm)].map(m=>m[1].includes(".")?m[1]:ns+"."+m[1]);};
 const ownMods=new Set(a.subjects.map(s=>s.module));
 const supplemental=new Set([
   "P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureActual",
   "P196.W20ScalarT240.Terminal69EightSeventhHighCutActual",
   "P196.W20ScalarT240.Terminal72EighteenSeventhExcludedActual"]);
 function onlyComments(raw){let i=0;while(i<raw.length){if(/\s/.test(raw[i])){i++;continue;}if(raw.slice(i,i+2)==="--"){let j=raw.indexOf("\n",i+2);i=j<0?raw.length:j+1;continue;}if(raw.slice(i,i+2)==="/-"){let depth=1;i+=2;while(i<raw.length&&depth){if(raw.slice(i,i+2)==="/-"){depth++;i+=2;}else if(raw.slice(i,i+2)==="-/"){depth--;i+=2;}else i++;}if(depth)return false;continue;}return false;}return true;}
 const sameBody=(q,d)=>!!q&&q.full_declaration.startsWith(d.full_declaration.trimEnd())&&onlyComments(q.full_declaration.slice(d.full_declaration.trimEnd().length));
 const sameType=(q,d)=>!!q&&(q.kind==="structure"?q.full_type.split(/\s+where\b/)[0].trimEnd():q.kind==="def"&&q.full_declaration.search(/^\s*\|/m)>=0&&q.full_declaration.search(/^\s*\|/m)<q.full_declaration.indexOf(":=")?q.full_declaration.slice(0,q.full_declaration.search(/^\s*\|/m)).trimEnd():q.full_type.trimEnd())===d.full_type.trimEnd();
 const whole=new Map(a.whole_sources.map(s=>[s.module,s]));
 const nodes=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
 const registryMap=new Map(registry.map(n=>[n.module,n]));
 const consumed=new Set(ledger.consumed_source_ids);
 const records=new Map(record.dispositions.map(r=>[r.module,r]));
 const parsed=new Map();
 add("subjects.count",a.subjects.length===2);
 add("whole_sources.unique",whole.size===42&&whole.size===a.whole_sources.length);
 add("registry.count",registry.length===1038);
 add("ledger.count",ledger.count===710&&consumed.size===710);
 for(const [label,expected] of Object.entries(authorities))add("authority."+label,pinEq(a.current_boundary[label],expected),expected);
 for(const w of a.whole_sources){
   add("whole.pin."+w.module,pinEq(pin(w.full_source),w.source),w.source);
   add("whole.imports."+w.module,JSON.stringify(imports(w.full_source))===JSON.stringify(w.imports));
   add("whole.boundary."+w.module,nodes.has(w.module)?pinEq(nodes.get(w.module).source,w.source):supplemental.has(w.module),nodes.has(w.module)?"IMPORTED":"SUPPLEMENTAL_FULL_SOURCE_OUTSIDE_IMPORT_CONE");
   const ds=parseLeanText(w.full_source,w.module,w.source);
   for(const d of ds)parsed.set(w.module+"#"+d.name,d);
 }
 const contracts=[...a.retained_defining_contracts,...a.own_declarations];
 add("declarations.count",contracts.length===633&&parsed.size===633);
 add("declarations.unique",new Set(contracts.map(d=>d.module+"#"+d.name)).size===633);
 for(const d of contracts){
   const q=parsed.get(d.module+"#"+d.name);
   add("decl.body."+d.qualified_name,sameBody(q,d));
   add("decl.header."+d.qualified_name,sameType(q,d));
   add("decl.name_visibility."+d.qualified_name,!!q&&q.qualified_name===d.qualified_name&&q.kind===d.kind&&q.visibility===d.visibility);
   add("decl.source."+d.qualified_name,pinEq(q?.source,d.source));
   add("decl.virtual_identity."+d.qualified_name,pinEq(pin(canon(d.full_declaration)),d.declaration_identity));
   add("decl.position."+d.qualified_name,!!q&&q.source_start_utf16===d.source_start_utf16);
 }
 for(const d of a.selected_defining_contracts){
   const q=parsed.get(d.module+"#"+d.name);
   add("selected.complete."+d.qualified_name,sameBody(q,d)&&sameType(q,d)&&pinEq(q.source,d.source));
 }
 for(const s of a.subjects){
   const w=whole.get(s.module);
   add("subject.whole."+s.module,!!w&&s.full_source===w.full_source&&pinEq(s.source,w.source));
   add("subject.audits."+s.module,JSON.stringify(auditNames(s.full_source))===JSON.stringify(s.audits));
   add("subject.options."+s.module,JSON.stringify(s.options)===JSON.stringify(s.full_source.match(/^set_option .+$/gm)||[]));
   add("subject.fresh."+s.module,!consumed.has(s.source.git_blob)&&!registryMap.has(s.module));
   add("subject.no_proof_hole."+s.module,!/^\s*(?:axiom|sorry|admit)\b/m.test(s.full_source));
   const e=iv.entries.find(e=>e.module===s.module);
   add("inverse.addition."+s.module,!!e&&e.before===null&&e.full_after===s.full_source&&pinEq(e.after,s.source));
   add("inverse.path."+s.module,e?.path===s.relative_source);
 }
 add("inverse.embedded",JSON.stringify(a.whole_addition_body)===JSON.stringify(iv));
 add("inverse.old_draft_identity",pinEq(pin(iv.superseded_uninvoked_draft.full_source),iv.superseded_uninvoked_draft.source));
 add("inverse.old_draft_not_current",!a.subjects.some(s=>s.source.git_blob===iv.superseded_uninvoked_draft.source.git_blob));
 const ownActual=a.subjects.find(s=>s.module.endsWith("Actual"));
 const oldDraft=iv.superseded_uninvoked_draft.full_source;
 const oldIndex=oldDraft.lastIndexOf("obtain ⟨");
 const newIndex=ownActual.full_source.lastIndexOf("obtain ⟨");
 add("inverse.tuple_delta_exact",oldDraft.slice(0,oldIndex)+oldDraft.slice(oldIndex).replace("obtain ⟨y,","obtain ⟨m,y,")===ownActual.full_source);
 add("inverse.current_tuple105",ownActual.full_source.slice(newIndex).startsWith("obtain ⟨m,y,v,z,u,r,s,k,A,B,a,b,e,"));
 const edgeSet=new Set(a.current_boundary.edges.map(e=>e.from+"=>"+e.to));
 add("boundary.nodes",nodes.size===574&&a.current_boundary.nodes.length===574);
 add("boundary.no_missing",a.current_boundary.missing.length===0&&a.current_boundary.cycles.length===0);
 let expectedEdges=0,projectEdges=0,sdkEdges=0;
 for(const n of nodes.values()){
   const r=registryMap.get(n.module);
   if(n.status==="ACCEPTED1038_RESTORE_ONLY"){
      add("accepted.source."+n.module,!!r&&pinEq(n.source,r.source));
      add("accepted.imports."+n.module,!!r&&JSON.stringify(n.imports)===JSON.stringify(r.imports));
   }else{
      add("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));
      add("pending.unaccepted."+n.module,!r);
      if(n.status==="ORIGINAL59_EXPLICIT_UNINVOKED_PENDING"){
        const old=records.get(n.module);
        add("pending.receipt."+n.module,old?.classification==="EXPLICIT_UNINVOKED"&&old.invocations===0&&pinEq(n.source,old.source));
      }
   }
   for(const im of n.imports){
      expectedEdges++; const project=im.startsWith("P196.");
      if(project)projectEdges++;else sdkEdges++;
      add("import.edge."+n.module+"."+im,edgeSet.has(n.module+"=>"+im)&&(!project||nodes.has(im)));
   }
 }
 add("boundary.edge_count",a.current_boundary.edges.length===expectedEdges&&projectEdges===1196&&sdkEdges===31);
 const visiting=new Set(),visited=new Set();let cyclic=false;
 function visit(m){if(visiting.has(m)){cyclic=true;return;}if(visited.has(m))return;visiting.add(m);for(const im of nodes.get(m)?.imports||[])if(nodes.has(im))visit(im);visiting.delete(m);visited.add(m);}
 for(const s of a.subjects)visit(s.module);
 add("boundary.closed_reachable",!cyclic&&visited.size===nodes.size);
 const statusCounts={};for(const n of nodes.values())statusCounts[n.status]=(statusCounts[n.status]||0)+1;
 add("boundary.status_counts",JSON.stringify(statusCounts)===JSON.stringify(a.current_boundary.counts.statuses),statusCounts);
 for(const b of a.fresh_repair_bindings){
    const n=nodes.get(b.module),old=records.get(b.module),w=whole.get(b.module);
    add("repair.current."+b.module,pinEq(n?.source,b.current_source)&&pinEq(w?.source,b.current_source));
    add("repair.original."+b.module,pinEq(old?.source,b.historical_source)&&old.raw_status==="REJECTED"&&consumed.has(b.historical_source.git_blob));
    add("repair.fresh."+b.module,!consumed.has(b.current_source.git_blob)&&b.imports_unchanged===true&&b.public_contracts_unchanged===true);
 }
 for(const b of a.direct_private_helper_bindings){
    const w=whole.get(b.binding_module),target=whole.get(b.target_module),local=whole.get(b.use_module);
    add("alias.binding."+b.alias,!!w&&w.full_source.includes(b.full_binding)&&pinEq(w.source,b.binding_source));
    add("alias.target."+b.alias,!!target&&pinEq(target.source,b.target_source)&&target.full_source.includes(b.target_declaration.full_declaration.trimEnd()));
    add("alias.local."+b.alias,!!local&&pinEq(local.source,b.use_source)&&local.full_source.includes(b.local_declaration.full_declaration.trimEnd()));
    add("alias.target_private."+b.alias,b.target_declaration.visibility==="private"&&b.full_binding.includes("Lean.mkPrivateNameCore")&&b.full_binding.includes(b.target_name));
    for(const route of [b.import_route,b.target_import_route])for(let i=1;i<route.length;i++)add("alias.route."+b.alias+"."+route[i-1],edgeSet.has(route[i-1]+"=>"+route[i]));
 }
 const parent=parsed.get("P196.W20ScalarT240.Terminal72NineSeventhExcludedActual#caps_phase57_five_seventeen_four69two_seventh72_refined_profile");
 const main=parsed.get(ownActual.module+"#caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile");
 const assumption=s=>s.slice(s.indexOf("(width"),s.indexOf(" :\n")).replace(/\s+/g," ").trim();
 add("caller.assumptions_exact",assumption(parent.full_type)===assumption(main.full_type));
 add("caller.105_witnesses",a.witnesses.count===105&&JSON.stringify(a.witnesses.prior)===JSON.stringify(a.witnesses.current));
 const parentProfile=parsed.get("P196.W20ScalarT240.Terminal72NineSeventhExcludedActual#OriginalProfile");
 const ownProfile=parsed.get(ownActual.module+"#OriginalProfile");
 const header=s=>s.slice(s.indexOf("(width"),s.indexOf(": Prop where")).replace(/\s+/g," ").trim();
 add("caller.profile_parameters_exact",header(parentProfile.full_declaration)===header(ownProfile.full_declaration));
 add("caller.parent_retained",ownProfile.full_declaration.includes("prior : Terminal72NineSeventhExcluded.OriginalProfile"));
 const witnessNames=a.witnesses.prior.map(w=>w.name).join(",");
 const obtainText=ownActual.full_source.match(/obtain ⟨[^\n]*old⟩ :=/g)||[];
 add("caller.original_obtain_tuple",obtainText.some(t=>t==="obtain ⟨"+witnessNames+",old⟩ :="));
 add("caller.conditional_sizes",a.witnesses.early_conditional===17&&a.witnesses.late_conditional===16);
 add("shared_supplier.identity",whole.get("P196.W20ScalarT240.Terminal69EightSeventhSeventeenFutureAlgebra")?.source.git_blob==="4a8ecaf2fb154284c8d7125f07b008c79a7c30d2");
 add("shared_supplier.external_peer",sharedPeer.status==="CLOSED_SOURCE_PEER"&&sharedPeer.findings===0);
 const ownNames=new Set(a.own_declarations.map(d=>d.qualified_name));
 add("audits.all_declared",a.subjects.every(s=>s.audits.every(n=>ownNames.has(n))));
 add("audits.count",a.subjects.reduce((n,s)=>n+s.audits.length,0)===18);
 const ixFiles=new Map(idx.files.map(f=>[f.path,f.pin]));
 for(const s of a.subjects)add("index.subject."+s.module,pinEq(ixFiles.get(s.relative_source.split("/").at(-1)),s.source));
 add("scope.zero_execution",a.execution.source_invocations===0&&a.execution.provider_invocations===0&&a.execution.controller_invocations===0&&a.execution.workflow_activations===0&&a.execution.source_reentry===false);
 return {schema:"p196-root-six-independent-static-checks-v1",scope:"Text, source identity, caller, import and custody checks only. No Lean, source-model, finite certificate, provider or native execution.",checks,counts:{checks:checks.length,findings:checks.filter(c=>!c.ok).length,whole_sources:whole.size,declarations:parsed.size,own_declarations:a.own_declarations.length,direct_contracts:a.selected_defining_contracts.length,private_aliases:a.direct_private_helper_bindings.length,nodes:nodes.size,accepted:statusCounts.ACCEPTED1038_RESTORE_ONLY,audits:18},findings:checks.filter(c=>!c.ok)};
}
