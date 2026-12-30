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
function checkRepair57(input) {
  const checks=[], check=(label,pass,detail)=>checks.push({label,pass:!!pass,...(pass?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b), utf8=s=>unescape(encodeURIComponent(s)).length;
  const pinEq=(a,b)=>a?.git_blob===b?.git_blob&&a?.bytes===b?.bytes&&a?.sha256===b?.sha256;
  const identity=(label,raw,pin)=>{
    check(label+": bytes",utf8(raw)===pin.bytes);
    check(label+": SHA256",sha256Text(raw)===pin.sha256);
    check(label+": Git blob",gitBlobText(raw)===pin.git_blob);
  };
  const lines=(s,re)=>[...s.matchAll(re)].map(m=>m[0]);
  const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));
  const inv=input.inverse, api=input.api, reg=input.registry, ledger=input.ledger, record=input.record;
  for(const [label,artifact] of Object.entries(input.artifacts))identity(label,artifact.raw,artifact.pin);
  check("canonical registry length",reg.length===1006);
  check("canonical consumed count",ledger.consumed_source_ids.length===655);
  check("canonical consumed uniqueness",new Set(ledger.consumed_source_ids).size===655);
  check("canonical record registry",pinEq(record.new_registry,input.artifacts.registry.pin));
  check("canonical record ledger",pinEq(record.cumulative_consumption,input.artifacts.ledger.pin));
  check("canonical exact original partition",eq(record.counts,{selected:82,pass:19,rejected:15,timeout:0,uninvoked:48,consumed:34,unknown:0,clean_audits:112,accepted_before:987,accepted_after:1006,new_object_bytes:19525808}));
  check("canonical exact original run",record.run_id===52789659888&&record.job_id===163399286679&&record.head==="dfa6e8e62805aed946a674aa5802a8ceea09d71a");
  check("canonical evidence six subjects",eq(inv.files.map(f=>f.original57_index),[16,19,20,28,32,43]));
  const currentIDs=new Set(inv.files.map(f=>f.current_source.git_blob));
  const registryByModule=new Map(reg.map(r=>[r.module,r])), consumed=new Set(ledger.consumed_source_ids);
  const batchByID=new Map(input.batch.results.map(r=>[r.source.git_blob,r]));
  const published=new Map(input.publication.published_files.map(r=>[r.path,r]));
  const dispositions=new Map(record.dispositions.map(r=>[r.index,r]));
  let headers=0,changed=0,unchanged=0,audits=0,edits=0;
  for(const f of inv.files){
    const p="source "+f.original57_index,old=f.original_full_source,cur=f.current_full_source;
    identity(p+" old",old,f.original_source);identity(p+" current",cur,f.current_source);
    check(p+" fresh identity",f.original_source.git_blob!==f.current_source.git_blob);
    check(p+" original consumed",consumed.has(f.original_source.git_blob));
    check(p+" current not consumed",!consumed.has(f.current_source.git_blob));
    check(p+" current not accepted",!reg.some(r=>r.source.git_blob===f.current_source.git_blob));
    check(p+" literal imports",eq(imports(old),imports(cur))&&eq(imports(cur),f.imports));
    check(p+" options",eq(lines(old,/^set_option .+$/gm),lines(cur,/^set_option .+$/gm))&&eq(f.options,lines(cur,/^set_option .+$/gm)));
    check(p+" literal audits",eq(lines(old,/^#print axioms .+$/gm),lines(cur,/^#print axioms .+$/gm))&&eq(f.literal_ordered_audit_lines,lines(cur,/^#print axioms .+$/gm)));
    let forward=old;
    f.exact_forward_edits.forEach((op,j)=>{
      check(p+" edit "+j+" exact before",forward.slice(op.offset_utf16,op.offset_utf16+op.before.length)===op.before);
      forward=forward.slice(0,op.offset_utf16)+op.after+forward.slice(op.offset_utf16+op.before.length);
    });
    check(p+" whole forward",forward===cur);
    let reverse=cur;
    [...f.exact_forward_edits].reverse().forEach((op,j)=>{
      check(p+" inverse "+j+" exact after",reverse.slice(op.offset_utf16,op.offset_utf16+op.after.length)===op.after);
      reverse=reverse.slice(0,op.offset_utf16)+op.before+reverse.slice(op.offset_utf16+op.after.length);
    });
    check(p+" whole inverse",reverse===old);
    const od=parseLeanText(old,f.module,f.original_source),nd=parseLeanText(cur,f.module,f.current_source);
    check(p+" declaration count",od.length===nd.length&&od.length===f.original_declarations.length&&nd.length===f.current_declarations.length);
    const observedChanged=[];
    for(let i=0;i<od.length;i++){
      const a=od[i],b=nd[i],label=p+" "+a.qualified_name;
      check(label+" name/order",a.qualified_name===b.qualified_name);
      check(label+" complete type",a.full_type===b.full_type);
      check(label+" kind/visibility",a.kind===b.kind&&a.visibility===b.visibility);
      check(label+" embedded original body",a.full_declaration===f.original_declarations[i].full_declaration);
      check(label+" embedded current body",b.full_declaration===f.current_declarations[i].full_declaration);
      const bodyChanged=a.full_declaration!==b.full_declaration;
      check(label+" exact change classification",bodyChanged===f.changed_declarations.includes(a.qualified_name));
      if(bodyChanged){changed++;observedChanged.push(a.qualified_name);}else unchanged++;
      headers++;
    }
    check(p+" changed list exact",eq(observedChanged,f.changed_declarations));
    check(p+" no inserted proof placeholders",!/\b(?:sorry|admit|axiom)\b/.test(cur.replace(/^#print axioms .+$/gm,"")));
    check(p+" no new native/kernel certificate",lines(cur,/^.*(?:native_decide|decide \+kernel).*$/gm).length<=lines(old,/^.*(?:native_decide|decide \+kernel).*$/gm).length);
    const ev=f.original_evidence,receipt=JSON.parse(ev.receipt.raw),marker=JSON.parse(ev.consumed_marker.raw),disp=dispositions.get(f.original57_index);
    for(const [name,a] of Object.entries({receipt:ev.receipt,marker:ev.consumed_marker,stdout:ev.stdout,stderr:ev.stderr}))identity(p+" original "+name,a.raw,a.pin);
    check(p+" receipt exact rejected",receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&receipt.adoptable_object===false);
    check(p+" receipt source/module",receipt.module===f.module&&pinEq(receipt.source,f.original_source));
    check(p+" receipt stdout",receipt.stdout.bytes===ev.stdout.pin.bytes&&receipt.stdout.sha256===ev.stdout.pin.sha256);
    check(p+" receipt stderr",receipt.stderr.bytes===ev.stderr.pin.bytes&&receipt.stderr.sha256===ev.stderr.pin.sha256);
    check(p+" original limits preserved",eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200})&&eq(marker.limits,receipt.limits));
    check(p+" marker source",marker.target.module===f.module&&pinEq(marker.target.source,f.original_source));
    check(p+" marker no reentry",marker.reentry_allowed===false&&marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY");
    check(p+" marker contract",eq(marker.target.imports,f.imports)&&eq(marker.target.audits,f.ordered_audits)&&marker.target.relative_source===f.relative_source);
    check(p+" raw batch exact",eq(receipt,batchByID.get(f.original_source.git_blob))&&eq(receipt,ev.batch_result));
    check(p+" canonical rejected disposition",disp?.classification==="CONSUMED_COMPLETE"&&disp?.raw_status==="REJECTED"&&pinEq(disp.source,f.original_source)&&pinEq(disp.receipt,ev.receipt.pin));
    for(const [filename,pin] of Object.entries({"SOURCE.lean.txt":f.original_source,"RECEIPT.json":ev.receipt.pin,"SOURCE_CONSUMED.json":ev.consumed_marker.pin,"STDOUT.txt":ev.stdout.pin,"STDERR.txt":ev.stderr.pin})){
      check(p+" publication "+filename,pinEq(published.get("originals/source_"+f.original57_index+"/"+filename),pin));
      check(p+" canonical file "+filename,pinEq(disp?.files?.[filename],pin));
    }
    audits+=f.ordered_audits.length;edits+=f.exact_forward_edits.length;
  }
  check("aggregate exact preservation",eq(inv.counts,{subjects:6,declarations:headers,changed_bodies:changed,unchanged_bodies:unchanged,audits,edit_regions:edits}));
  check("aggregate expected scope",headers===71&&changed===13&&unchanged===58&&audits===43&&edits===15);
  const oom=inv.files.find(f=>f.original57_index===32);
  check("OOM original exact stream",oom.original_evidence.stdout.raw===""&&oom.original_evidence.stderr.raw==="INTERNAL PANIC: out of memory\n");
  check("OOM only composition and projection",eq(oom.changed_declarations,["W20ScalarT240.Terminal2ElevenNineLowSixth.selected","W20ScalarT240.Terminal2ElevenNineLowSixth.port_values"]));
  check("OOM no theorem location claimed",api.scope.some(s=>s.includes("no theorem-level location")));
  const rows=new Map(api.import_closure.map(r=>[r.module,r])),whole=new Map(api.whole_sources.map(s=>[s.module,s])),order=new Map(api.import_order.map((m,i)=>[m,i]));
  check("129 total source identities",rows.size===129);
  check("123 accepted boundary",api.import_closure.filter(r=>r.status==="ACCEPTED1006_EXACT_PROVIDER_RESTORE_ONLY").length===123);
  check("six fresh subjects only",api.import_closure.filter(r=>!r.status.startsWith("ACCEPTED")).every(r=>currentIDs.has(r.source.git_blob))&&api.subjects.length===6);
  check("no unresolved external pending provider",api.pending_dependencies.length===0);
  check("full sources count",whole.size===85);
  for(const r of api.import_closure){
    const accepted=registryByModule.get(r.module);
    if(r.status.startsWith("ACCEPTED")){
      for(const key of ["source","object","provider","destination","imports"])check(r.module+" accepted "+key,eq(r[key],accepted?.[key]));
    }else check(r.module+" exact fresh selected source",inv.files.some(f=>f.module===r.module&&pinEq(f.current_source,r.source)));
    for(const dep of r.imports){
      check(r.module+" import "+dep,dep.startsWith("P196.")?rows.has(dep)&&order.get(dep)<order.get(r.module):api.sdk_imports.includes(dep));
    }
  }
  for(const s of api.whole_sources){
    identity(s.module+" whole source",s.full_source,s.source);
    check(s.module+" source pin in selected cone",pinEq(s.source,rows.get(s.module)?.source));
    check(s.module+" whole imports",eq(imports(s.full_source),s.imports)&&eq(s.imports,rows.get(s.module)?.imports));
  }
  const allDecls=[...api.own_declarations,...api.inherited_supplier_contracts];
  check("71 own declarations",api.own_declarations.length===71);
  check("895 retained declarations",api.inherited_supplier_contracts.length===895);
  for(const d of allDecls){
    const w=whole.get(d.module),label=d.module+" "+d.qualified_name;
    check(label+" whole body embedding",!!w&&w.full_source.includes(d.full_declaration.trimEnd()));
    check(label+" current source binding",!!w&&pinEq(d.source,w.source));
    check(label+" full type prefix",d.full_declaration.startsWith(d.full_type));
    const id=d.declaration_identity??{git_blob:d.declaration_git_blob,bytes:d.declaration_bytes,sha256:d.declaration_sha256};
    identity(label+" virtual declaration",d.full_declaration,id);
  }
  check("124 direct contracts",api.called_declarations.length===124);
  for(const d of api.called_declarations)check("direct "+d.qualified_name,api.inherited_supplier_contracts.some(r=>r.module===d.module&&r.qualified_name===d.qualified_name&&r.full_declaration===d.full_declaration));
  check("17 exact private bindings",api.private_helper_bindings.length===17);
  for(const b of api.private_helper_bindings){
    const w=whole.get(b.binding_module),target=whole.get(b.target_module);
    check("alias "+b.alias+" literal binding",!!w&&w.full_source.includes(b.full_binding));
    check("alias "+b.alias+" selected source",!!w&&pinEq(b.binding_source,w.source));
    check("alias "+b.alias+" full target",!!target&&target.full_source.includes(b.target.full_declaration.trimEnd())&&pinEq(b.target.source,target.source));
    check("alias "+b.alias+" target name",b.target_qualified_name===b.target.qualified_name&&b.full_binding.includes("`"+b.target_module)&&b.full_binding.includes("`"+b.target_qualified_name));
    for(const m of b.current_consumer_modules)check("alias "+b.alias+" current use "+m,whole.get(m)?.full_source.includes(b.alias));
  }
  check("current accepted Zero algebra successor",rows.get("P196.W20ScalarT240.Terminal2ElevenZeroAlgebra")?.source.git_blob==="308656eed9504681fa736f215ab1e638ae3b0727");
  check("historical rejected Zero algebra excluded",!api.import_closure.some(r=>r.source.git_blob==="90f2766000b4f033b2dc1e94ec47d49dfc8224ec"));
  check("all execution flags false",Object.values(api.execution).every(v=>v===false));
  return {schema:"P196_ORIGINAL57_SIX_REPAIR_TEXT_CHECKS_V1",status:checks.every(c=>c.pass)?"PASS_STATIC_ONLY":"FINDINGS",checks,counts:{checks:checks.length,findings:checks.filter(c=>!c.pass).length},findings:checks.filter(c=>!c.pass)};
}
({checkRepair57,sha256Text,gitBlobText,parseLeanText})
