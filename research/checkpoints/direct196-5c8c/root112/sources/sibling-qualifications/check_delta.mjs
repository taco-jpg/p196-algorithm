const pin=new Function(I.integrity+";return pin;")(),checks=[],results=[];
const need=(p,name)=>checks.push({pass:Boolean(p),name});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const headers=t=>Object.fromEntries([...t.matchAll(/^theorem\s+([A-Za-z_][A-Za-z0-9_]*)\b([\s\S]*?) := by/gm)].map(m=>[m[1],m[2]]));
const imports=t=>t.split("\n").filter(l=>/^import /.test(l));
const prints=t=>t.split("\n").filter(l=>/^#print axioms /.test(l));
const defs=t=>[...t.matchAll(/^def\s+([A-Za-z_][A-Za-z0-9_]*)\b([\s\S]*?)(?=\n(?:def|theorem|#print axioms|end)\b|(?![\s\S]))/gm)].map(m=>({name:m[1],body:m[2].trimEnd()}));
for(const item of I.subjects){
 const s=item.spec,q="_root_.Direct196Overflow."+s.parent+".";
 const norm=t=>s.names.reduce((b,n)=>b.split(q+n).join(n),t);
 const oldSource=item.original.source,newSource=item.selected.source,oldAudit=item.original.audit,newAudit=item.selected.audit;
 for(const[kind,oldText,newText]of[["source",oldSource,newSource],["audit",oldAudit,newAudit]]){
  const e=item.selected.edits.find(x=>x.file===kind),open=e.operations[0];
  need(eq(pin(oldText),e.original),s.short+" "+kind+" original complete identity");
  need(eq(pin(newText),e.selected),s.short+" "+kind+" selected complete identity");
  need(oldText.split(s.opener).length===2,s.short+" "+kind+" one exact original open");
  need(open.old===s.opener && open.new==="" && open.count===1,s.short+" "+kind+" exact opener removal");
  let forward=oldText.replace(s.opener,"");
  for(const op of e.operations.slice(1)){
   const rx=new RegExp("\\b"+op.old+"\\b","g");
   need(s.names.includes(op.old)&&op.new===q+op.old,s.short+" "+kind+" approved qualification "+op.old);
   need((forward.match(rx)||[]).length===op.count,s.short+" "+kind+" exact occurrence count "+op.old);
   forward=forward.replace(rx,op.new);
  }
  need(forward===newText,s.short+" "+kind+" whole forward transform");
  let inverse=newText;
  for(const op of e.operations.slice(1).reverse())inverse=inverse.split(op.new).join(op.old);
  inverse=inverse.slice(0,open.index_utf16)+open.old+inverse.slice(open.index_utf16);
  need(inverse===oldText,s.short+" "+kind+" whole inverse transform");
  need(norm(newText)===oldText.replace(s.opener,""),s.short+" "+kind+" all remaining syntax byte literal");
  need(!newText.includes(s.opener),s.short+" "+kind+" original open absent");
  need(eq(imports(oldText),imports(newText)),s.short+" "+kind+" imports literal");
  need(eq(prints(oldText),prints(newText)),s.short+" "+kind+" all axiom print endpoints literal");
  need(eq(oldText.split("\n").filter(l=>/^set_option /.test(l)),newText.split("\n").filter(l=>/^set_option /.test(l))),s.short+" "+kind+" options literal");
  for(const name of s.names)need(!(newText.match(new RegExp("(?<![A-Za-z0-9_.])"+name+"(?![A-Za-z0-9_])","g"))||[]).length,s.short+" "+kind+" no bare parent API "+name);
 }
 need(Object.keys(headers(oldSource)).length===s.full,s.short+" full public theorem count");
 need(eq(headers(oldSource),headers(norm(newSource))),s.short+" complete public types unchanged modulo explicit parent spelling");
 need(defs(oldSource).length===s.predicates,s.short+" complete predicate count");
 need(eq(defs(oldSource),defs(norm(newSource))),s.short+" complete predicate bodies unchanged modulo explicit parent spelling");
 need((newAudit.match(/^example\b/gm)||[]).length===s.full+s.predicates,s.short+" full theorem and predicate-body examples retained");
 need((newAudit.match(/^#check /gm)||[]).length===s.predicates,s.short+" predicate signature audits retained");
 need(prints(newAudit).length===s.full+s.predicates,s.short+" audit axiom endpoints retained");
 need(item.parentSource.includes("namespace Direct196Overflow."+s.parent+"\n"),s.short+" actual parent namespace");
 need(pin(item.parentSource).blob===s.parentSource,s.short+" exact parent source identity");
 for(const name of s.names)need(new RegExp("^(?:def|theorem) "+name+"\\b","m").test(item.parentSource),s.short+" exact public parent declaration "+name);
 const old=JSON.parse(item.original.plan),chosen=JSON.parse(item.selected.plan),module="P196.Direct196Overflow."+s.module;
 const ot=old.target||old.targets[module],nt=chosen.target||chosen.targets[module];
 need(ot.module===module&&nt.module===module,s.short+" target module literal");
 const inversePlan=JSON.parse(item.selected.plan),it=inversePlan.target||inversePlan.targets[module];
 it.source=ot.source;it.audit=ot.audit;
 need(eq(old,inversePlan),s.short+" complete plan inverse, only own source/audit records changed");
 need(eq(old.accepted_providers??old.providers,chosen.accepted_providers??chosen.providers),s.short+" every accepted record literal");
 need(eq(old.pending_providers,chosen.pending_providers),s.short+" every pending record literal");
 need(eq(old.graph,chosen.graph)&&eq(old.topological_order,chosen.topological_order),s.short+" whole graph and topological order literal");
 need(eq(imports(newSource).map(l=>l.slice(7)),ot.imports),s.short+" actual imports equal frozen target imports");
 for(const[field,text]of[["source",newSource],["audit",newAudit]]){
  const x=pin(text);need(nt[field].bytes===x.bytes&&nt[field].sha256===x.sha256&&nt[field].git_blob===x.blob,s.short+" selected plan "+field+" exact identity");
 }
 need(pin(item.peerMap).blob===s.peerMap,s.short+" original whole-peer map exact");
 need(pin(item.peerReport).blob===s.peerReport,s.short+" original whole-peer report exact");
 const pm=JSON.parse(item.peerMap),pr=JSON.parse(item.peerReport);
 need((pm.failure_count??pm.failed)===0&&(pr.failure_count??pr.failed)===0,s.short+" original completed zero-failure review retained");
 const bindings=item.peerMap+item.peerReport+(item.peerInputs||"");
 need(bindings.includes(pin(oldSource).blob)&&bindings.includes(pin(oldAudit).blob),s.short+" original peer binds the exact old source and audit");
 const changedHeaders=Object.keys(headers(oldSource)).filter(k=>headers(oldSource)[k]!==headers(newSource)[k]);
 const changedPredicates=defs(oldSource).filter((x,i)=>x.body!==defs(newSource)[i].body).map(x=>x.name);
 results.push({short:s.short,module,full_theorems:s.full,predicates:s.predicates,source:pin(newSource),audit:pin(newAudit),plan:pin(item.selected.plan),source_net_bytes:pin(newSource).bytes-pin(oldSource).bytes,audit_net_bytes:pin(newAudit).bytes-pin(oldAudit).bytes,spelling_only_public_headers:changedHeaders,spelling_only_predicate_bodies:changedPredicates,original_peer_map:pin(item.peerMap),original_peer_report:pin(item.peerReport)});
}
return{schema:"p196.sibling-api-qualification.author-delta-checks.v1",status:checks.every(x=>x.pass)?"AUTHOR_DELTA_CHECKED_SOURCE_ONLY":"AUTHOR_DELTA_FINDING",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,subjects:results,native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,frozen_context_mutations:0};