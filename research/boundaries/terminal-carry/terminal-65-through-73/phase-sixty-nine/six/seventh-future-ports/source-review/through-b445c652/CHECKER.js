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




function reviewSixFuturePorts(input) {
  const a=input.api, checks=[];
  const check=(name,ok)=>checks.push({name,pass:!!ok});
  const eq=(name,left,right)=>check(name,JSON.stringify(left)===JSON.stringify(right));
  const bytes=s=>unescape(encodeURIComponent(s)).length;
  const pin=s=>({git_blob:gitBlobText(s),bytes:bytes(s),sha256:sha256Text(s)});
  const samePin=(p,q)=>!!p&&!!q&&["git_blob","bytes","sha256"].every(k=>p[k]===q[k]);
  const imports=s=>[...s.matchAll(/^import\s+(\S+)/gm)].map(m=>m[1]);
  const options=s=>[...s.matchAll(/^set_option\s+.*$/gm)].map(m=>m[0]);
  const audits=s=>[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[0]);
  const ws=new Map(a.whole_sources.map(w=>[w.module,w]));
  const nm=new Map(a.current_boundary.nodes.map(n=>[n.module,n]));
  const reg=new Map(input.registry.map(r=>[r.module,r]));
  const sel=new Map(input.selection.subjects.map(r=>[r.module,r]));
  const consumed=new Set(input.ledger.consumed_source_ids);
  const all=[...a.own_declarations,...a.retained_defining_contracts,...a.selected_defining_contracts];
  const lookup=(module,name)=>all.find(d=>d.module===module&&d.name===name);
  const actual=a.subjects.find(s=>s.module.endsWith("Actual"));
  const pure=a.subjects.find(s=>s.module.endsWith("Algebra"));
  const parentM="P196.W20ScalarT240.Terminal69SixSeventhColumnRefinedActual";
  const keypin=(name,raw,p)=>{const q=pin(raw);for(const k of ["git_blob","bytes","sha256"])eq(name+"."+k,q[k],p[k]);};
  eq("subject.count",a.subjects.length,2);
  for(const [label,obj] of Object.entries(input.exact))keypin("remote."+label,obj.raw,obj.pin);
  eq("remote.api.content",JSON.parse(input.exact.api.raw),a);
  eq("baseline.registry.count",input.registry.length,1038);
  eq("baseline.ledger.count",input.ledger.count,710);
  eq("baseline.ledger.unique",consumed.size,710);
  for(const [name,k] of [["registry","registry"],["ledger","consumption"],["selection","native60_selection"]])
    check("baseline."+name+".pin",samePin(input.exact[name].pin,a.baseline[k]));
  eq("whole.unique.modules",ws.size,a.whole_sources.length);
  for(const w of a.whole_sources) {
    keypin("whole."+w.module,w.full_source,w.source);
    eq("whole.imports."+w.module,imports(w.full_source),w.imports);
    const n=nm.get(w.module);
    if(w.role_in_current_packet==="REACHABLE_WHOLE_SOURCE") {
      check("whole.current.pin."+w.module,!!n&&samePin(n.source,w.source));
      eq("whole.current.imports."+w.module,n?.imports,w.imports);
    } else check("whole.supporting.outside."+w.module,!n);
  }
  for(const s of a.subjects) {
    check("subject.whole."+s.module,ws.get(s.module)?.full_source===s.full_source);
    eq("subject.imports."+s.module,imports(s.full_source),s.imports);
    eq("subject.options."+s.module,options(s.full_source),s.options);
    eq("subject.audits."+s.module,audits(s.full_source),s.audits.map(x=>x.command));
    check("subject.no.placeholder."+s.module,!/\b(?:sorry|admit|native_decide|run_tac|axiom)\b/.test(s.full_source.replace(/^#print axioms.*$/gm,"")));
    check("subject.unconsumed."+s.module,!consumed.has(s.source.git_blob));
    check("subject.unselected."+s.module,!sel.has(s.module));
    check("subject.not.accepted."+s.module,!reg.has(s.module));
    const parsed=parseLeanText(s.full_source,s.module,s.source);
    eq("subject.declaration.order."+s.module,parsed.map(d=>d.name),s.declarations.map(d=>d.name));
    eq("subject.declaration.visibility."+s.module,parsed.map(d=>d.visibility),s.declarations.map(d=>d.visibility));
    for(const q of s.audits)check("subject.audit.declaration."+q.qualified_name,s.declarations.some(d=>d.qualified_name===q.qualified_name&&d.kind==="theorem"));
  }
  for(const [group,ds] of [["own",a.own_declarations],["retained",a.retained_defining_contracts],["direct",a.selected_defining_contracts]]) {
    const unique=new Set;
    for(const d of ds) {
      const id=d.module+"."+d.name,w=ws.get(d.module);
      check(group+".unique."+id,!unique.has(id));unique.add(id);
      check(group+".whole."+id,!!w&&samePin(w.source,d.source));
      check(group+".body.nonempty."+id,typeof d.full_declaration==="string"&&d.full_declaration.trim().length>0);
      check(group+".type.nonempty."+id,typeof d.full_type==="string"&&d.full_type.trim().length>0);
      check(group+".body.exact."+id,!!w&&w.full_source.includes(d.full_declaration.trimEnd()));
      check(group+".body.offset."+id,!!w&&w.full_source.slice(d.source_start_utf16).startsWith(d.full_declaration.trimEnd()));
      check(group+".header.prefix."+id,d.full_declaration.startsWith(d.full_type));
      check(group+".name."+id,new RegExp("^(?:(?:private|protected|noncomputable)\\s+)*(?:"+d.kind+")\\s+"+d.name.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"(?:\\s|\\(|:)").test(d.full_declaration));
      keypin(group+".declaration.identity."+id,d.full_declaration,d.declaration_identity);
    }
  }
  for(const d of a.selected_defining_contracts) {
    const retained=a.retained_defining_contracts.find(x=>x.module===d.module&&x.name===d.name);
    check("direct.retained."+d.qualified_name,!!retained&&retained.full_declaration===d.full_declaration&&samePin(retained.source,d.source));
  }
  const statusCounts={};
  for(const n of a.current_boundary.nodes) {
    statusCounts[n.status]=(statusCounts[n.status]||0)+1;
    if(n.status==="ACCEPTED1038_RESTORE_ONLY"){
      check("accepted.pin."+n.module,samePin(reg.get(n.module)?.source,n.source));
      eq("accepted.imports."+n.module,reg.get(n.module)?.imports,n.imports);
    } else {
      check("pending.unconsumed."+n.module,!consumed.has(n.source.git_blob));
      check("pending.unaccepted."+n.module,!reg.has(n.module));
      if(n.status==="SELECTED_NATIVE60_OUTCOME_NOT_YET_RECONCILED"){
        check("selected.pin."+n.module,samePin(sel.get(n.module)?.source,n.source));
        eq("selected.index."+n.module,sel.get(n.module)?.index,n.native60_index);
        eq("selected.imports."+n.module,sel.get(n.module)?.imports,n.imports);
      } else check("outside.selection."+n.module,!sel.has(n.module));
    }
  }
  const projectEdges=[],sdkEdges=[],derivedEdges=[];
  for(const n of a.current_boundary.nodes)for(const imp of n.imports) {
    derivedEdges.push(n.module+"|"+imp);
    if(imp.startsWith("P196.")){projectEdges.push([n.module,imp]);check("import.resolved."+n.module+"."+imp,nm.has(imp));}
    else sdkEdges.push([n.module,imp]);
  }
  eq("graph.nodes.unique",nm.size,a.current_boundary.nodes.length);
  eq("graph.nodes.count",nm.size,576);
  eq("graph.project.count",projectEdges.length,1199);
  eq("graph.sdk.count",sdkEdges.length,31);
  eq("graph.edges.actual",derivedEdges.slice().sort(),a.current_boundary.edges.map(e=>e.from+"|"+e.to).sort());
  eq("graph.edges.unique",new Set(derivedEdges).size,derivedEdges.length);
  eq("graph.status.counts",statusCounts,a.current_boundary.counts.statuses);
  const reached=new Set,active=new Set,cycles=[];
  function walk(m){if(active.has(m)){cycles.push(m);return;}if(reached.has(m))return;reached.add(m);active.add(m);for(const i of nm.get(m)?.imports??[])if(nm.has(i))walk(i);active.delete(m);}
  a.subjects.forEach(s=>walk(s.module));
  eq("graph.reachable",reached.size,576);eq("graph.cycles",cycles,[]);
  const positions=new Map(a.current_boundary.topological_modules.map((m,i)=>[m,i]));
  eq("graph.topological.unique",positions.size,576);
  for(const [from,to]of projectEdges)check("graph.topological."+from+"."+to,positions.get(to)<positions.get(from));
  eq("graph.missing.record",a.current_boundary.missing,[]);eq("graph.cycles.record",a.current_boundary.cycles,[]);
  for(const alias of a.inherited_private_helper_bindings) {
    const id=alias.alias,b=ws.get(alias.binding_module),t=ws.get(alias.target_module),u=ws.get(alias.use_module);
    check("alias.binding.pin."+id,samePin(b?.source,alias.binding_source));
    check("alias.binding.body."+id,!!b&&b.full_source.includes(alias.full_binding));
    check("alias.target.pin."+id,samePin(t?.source,alias.target_source));
    check("alias.target.body."+id,!!t&&t.full_source.includes(alias.target_declaration.full_declaration.trimEnd()));
    check("alias.target.private."+id,alias.target_declaration.visibility==="private");
    check("alias.use.pin."+id,samePin(u?.source,alias.use_source));
    check("alias.use.body."+id,!!u&&u.full_source.includes(alias.local_declaration.full_declaration.trimEnd()));
    for(const [routeName,route]of [["use",alias.import_route],["target",alias.target_import_route]])
      for(let i=0;i+1<route.length;i++)check("alias.route."+id+"."+routeName+"."+i,nm.get(route[i])?.imports.includes(route[i+1]));
  }
  eq("alias.own.none",a.direct_private_helper_bindings,[]);
  eq("alias.inherited.count",a.inherited_private_helper_bindings.length,3);
  const inv=input.inverse;
  eq("inverse.embedded",inv,a.whole_completion_inverse_body);
  eq("inverse.old",inv.full_old_actual,input.exact.partial.raw);
  eq("inverse.new",inv.full_new_actual,actual.full_source);
  eq("inverse.pure",inv.pure_source,pure.full_source);
  for(const [direction,start,ops,end]of [["forward",inv.full_old_actual,inv.operations,inv.full_new_actual],["reverse",inv.full_new_actual,inv.inverse_operations,inv.full_old_actual]]){
    let value=start;
    for(const [i,op]of ops.entries()){
      eq("inverse."+direction+".offset.bytes."+i,bytes(value.slice(0,op.offset_utf16)),op.offset_bytes);
      eq("inverse."+direction+".old."+i,value.slice(op.offset_utf16,op.offset_utf16+op.old.length),op.old);
      value=value.slice(0,op.offset_utf16)+op.replacement+value.slice(op.offset_utf16+op.old.length);
    }
    eq("inverse."+direction+".whole",value,end);
  }
  eq("inverse.operation.count",inv.operations.length,1);
  eq("inverse.reverse.count",inv.inverse_operations.length,1);
  eq("inverse.old.imports",imports(inv.full_old_actual),imports(actual.full_source));
  eq("inverse.old.options",options(inv.full_old_actual),options(actual.full_source));
  for(const n of ["profile_high_gate","profile_late_port"]){
    const oldDecl=parseLeanText(inv.full_old_actual,actual.module,inv.old_actual).find(d=>d.name===n);
    eq("inverse.old.body."+n,oldDecl?.full_declaration.trimEnd(),lookup(actual.module,n)?.full_declaration.trimEnd());
  }
  const ownOriginal=lookup(actual.module,"OriginalProfile").full_declaration;
  const parentOriginal=lookup(parentM,"OriginalProfile").full_declaration;
  function binders(x){const b=x.slice(x.indexOf("(m y v z"),x.indexOf(": Prop where"));return [...b.matchAll(/\(([^():]+)\s*:\s*(Fin 19|Fin 2|Nat)\)/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));}
  eq("witnesses.own.header",binders(ownOriginal),a.witnesses.witness_order);
  eq("witnesses.parent.header",binders(parentOriginal),a.witnesses.witness_order);
  eq("witnesses.105",a.witnesses.witness_order.length,105);
  const names=a.witnesses.witness_order.map(x=>x.name),args=names.join(" ");
  check("witnesses.prior.entire",ownOriginal.includes("prior : Terminal69SixSeventhColumnRefined.OriginalProfile width rows base "+args));
  const main=lookup(actual.module,a.caller.profile_endpoint.split(".").at(-1));
  const existential=[...main.full_type.matchAll(/∃\s+([^:]+)\s*:\s*(Fin 19|Fin 2|Nat),/g)].flatMap(m=>m[1].trim().split(/\s+/).map(name=>({name,type:m[2]})));
  eq("witnesses.main.exists",existential,a.witnesses.witness_order);
  check("witnesses.main.obtain",main.full_declaration.includes("⟨"+names.join(",")+",old⟩"));
  check("witnesses.main.return",main.full_declaration.includes("⟨"+names.join(",")+",profile⟩"));
  check("witnesses.main.application",main.full_declaration.includes("profile_original width rows base "+args+" old"));
  const parentMain=lookup(parentM,"caps_phase57_five_seventeen_four69two_seventh69_six_columns_profile");
  const hypotheses=d=>d.full_type.slice(d.full_type.indexOf("(width : Nat)"),d.full_type.indexOf(" :\n    ∃")).replace(/\s+/g," ").trim();
  eq("caller.parent.hypotheses",hypotheses(main),hypotheses(parentMain));
  const childConditional=ownOriginal.slice(ownOriginal.indexOf("  future_columns :"),ownOriginal.indexOf("  future :")).trimEnd();
  const parentConditional=parentOriginal.slice(parentOriginal.indexOf("  late_columns :"),parentOriginal.indexOf("  six_width_nine :")).replace("late_columns :","future_columns :").replace("LateColumnProfile width","FutureColumns width").trimEnd();
  eq("witnesses.conditional.same16",childConditional,parentConditional);
  const body=actual.full_source;
  for(const [label,fragment]of [
    ["same71","simpa only [col.v71value] using actual_bounds"],
    ["same16.obtain","j70,j71,j72,j73,j74,j75,j76,j77,col⟩ := old.late_columns six"],
    ["old75cut","old75cut := old.prior.prior.ccut"],
    ["conditional.old75","have vone : V75.val=1 := col.old75cut.trans one"],
    ["same75.link","have vone : V75.val=1 := old.link75.trans one"],
    ["same77.link","have gate := old.link77.symm.trans bzero"],
    ["late.flow","ten old.prior.prior.prior.selected"],
    ["image75.76","rw [old.image76_high vone,old.image75] at gate"],
    ["bound.v75","have bound : v75≤18 := old.bounds.2.2.2.2.2.1"],
    ["shape.images","rw [←old.image75,←old.image76_high one] at shape"],
    ["all.prior","exact { prior := old, future_columns := future_columns, future := future }"]
  ])check("caller.body."+label,body.includes(fragment));
  const lp=lookup(parentM,"LateColumnProfile").full_declaration;
  for(const frag of ["J71cut : J71.val=H rows base 71 8","J72cut : J72.val=H rows base 72 8","J73cut : J73.val=H rows base 73 7","J75cut : J75.val=H rows base 75 7","J76cut : J76.val=H rows base 76 7","J77cut : J77.val=H rows base 77 6","link73 : A73.val=(t73+J73.val)/10","link75 : V75.val=(v75+J75.val)/10","link77 : B77.val=(r77+J77.val)/10","image76_high : V75.val=1 → r77=sixth77 z76 J76.val"])
    check("parent.port."+frag,lp.includes(frag));
  const incoming=lookup("P196.W20ScalarT240.Terminal73TenSixthIncomingActual","IncomingProfile").full_declaration;
  check("parent.old75cut.actual",incoming.includes("ccut : V75.val=H rows base 75 6"));
  const pc=lookup(pure.module,"late_certificate").full_declaration;
  check("pure.closed.late",pc.includes("∀ (x : Fin 5) (b c d e f g j : Fin 2)")&&pc.includes("decide +kernel"));
  check("pure.closed.high",lookup(pure.module,"high_shape_certificate").full_declaration.includes("∀ (p : Fin 19) (f g j : Fin 2)"));
  check("pure.nat.adapter",lookup(pure.module,"late_port").full_declaration.includes("have recover : 9+(v-9)=v"));
  eq("audits.total",a.subjects.reduce((s,x)=>s+x.audits.length,0),15);
  return {schema:"P196_SIX_FUTURE_PORTS_INDEPENDENT_TEXT_CHECKS_V1",scope:"Text, content identity, exact caller/inverse/import/status verification only; no Lean, classifier, certificate, model or provider execution.",checks:checks.length,failures:checks.filter(x=>!x.pass),rows:checks,counts:{whole_sources:ws.size,own_declarations:a.own_declarations.length,retained_declarations:a.retained_defining_contracts.length,direct_contracts:a.selected_defining_contracts.length,nodes:nm.size,project_edges:projectEdges.length,sdk_edges:sdkEdges.length,statuses:statusCounts,audits:15,witnesses:105,conditional_witnesses:16}};
}
