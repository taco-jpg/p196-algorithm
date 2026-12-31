function(input,H){
 const checks=[];
 function check(name,condition,detail){checks.push({name,pass:!!condition,...(detail===undefined?{}:{detail})});}
 const ex=eval("("+input.extraction.source+")");
 const same=(a,b)=>{if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;if(Array.isArray(a)||Array.isArray(b))return Array.isArray(a)&&Array.isArray(b)&&a.length===b.length&&a.every((x,i)=>same(x,b[i]));const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&same(a[k],b[k]));};
 const pin=(s,p)=>H.equal(H.textPin(s),p);
 const lines=(s,re)=>s.match(re)||[];
 const counts={subjects:input.entries.length,headers:0,other_bodies:0,changed_bodies:0,audits:0,accepted:input.dependency_graph.accepted_nodes.length};
 const graph=new Map(input.dependency_graph.accepted_nodes.map(x=>[x.module,x]));
 check("two assigned subjects only",same(input.entries.map(x=>x.index),[38,55]));
 check("baseline 1084/773 unchanged",input.baseline.accepted_count===1084&&input.baseline.consumed_count===773);
 check("no missing project imports",input.dependency_graph.missing.length===0);
 for(const e of input.entries){
  const p="source"+e.index+": ";
  check(p+"old byte identity",pin(e.full_before,e.before));
  check(p+"fresh byte identity",pin(e.full_after,e.after));
  check(p+"fresh identity differs",e.before.git_blob!==e.after.git_blob);
  check(p+"unique forward region",e.full_before.split(e.operation.before).length===2);
  check(p+"unique reverse region",e.full_after.split(e.operation.after).length===2);
  check(p+"whole forward exact",e.full_before.replace(e.operation.before,e.operation.after)===e.full_after);
  check(p+"whole reverse exact",e.full_after.replace(e.operation.after,e.operation.before)===e.full_before);
  check(p+"character offset",e.full_before.indexOf(e.operation.before)===e.operation.offset_code_units);
  check(p+"byte offset",unescape(encodeURIComponent(e.full_before.slice(0,e.operation.offset_code_units))).length===e.operation.offset_utf8_bytes);
  const a=ex(e.full_before),b=ex(e.full_after);
  check(p+"declaration count",a.length===b.length&&a.length===e.declaration_comparison.length);
  for(let i=0;i<a.length;i++){
   check(p+"name "+i,a[i].qualified_name===b[i].qualified_name);
   check(p+"type "+a[i].name,a[i].full_type===b[i].full_type);counts.headers++;
   check(p+"stored old declaration "+i,same(a[i],e.declaration_comparison[i].before));
   check(p+"stored fresh declaration "+i,same(b[i],e.declaration_comparison[i].after));
   if(a[i].name===e.measured_theorem){
    check(p+"only measured theorem body changes",a[i].full_body!==b[i].full_body);counts.changed_bodies++;
    check(p+"kernel decision retained",b[i].full_body.trimEnd().endsWith("decide +kernel"));
    check(p+"no classical fallback",!/\bclassical\b|Classical\.propDecidable|\bnative_decide\b|\baxiom\b|\bsorry\b|\badmit\b/.test(e.operation.after));
    check(p+"local instances explicit",/\bletI\b/.test(e.operation.after)&&/\binfer_instance\b/.test(e.operation.after));
   }else{
    check(p+"other body "+a[i].name,a[i].full_body===b[i].full_body);counts.other_bodies++;
   }
  }
  for(const [field,re] of [["imports",/^import .+$/gm],["options",/^set_option .+$/gm],["audits",/^#print axioms .+$/gm]]){
   check(p+field+" literal preservation",same(lines(e.full_before,re),lines(e.full_after,re)));
  }
  check(p+"imports match target",same(lines(e.full_after,/^import .+$/gm).map(x=>x.slice(7)),e.imports));
  check(p+"options match target",same(lines(e.full_after,/^set_option .+$/gm),e.options));
  check(p+"audit lines match target",same(lines(e.full_after,/^#print axioms .+$/gm),e.literal_ordered_audits));
  const ns=(e.full_after.match(/^namespace\s+(\S+)/m)||[])[1];
  check(p+"qualified audit names",same(e.literal_ordered_audits.map(x=>ns+"."+x.slice("#print axioms ".length)),e.ordered_audits));
  counts.audits+=e.ordered_audits.length;
  for(const k of ["receipt","consumed","stdout","stderr"])check(p+k+" exact",pin(e[k].raw,e[k].pin));
  check(p+"receipt raw and parsed",same(JSON.parse(e.receipt.raw),e.receipt.parsed));
  check(p+"marker raw and parsed",same(JSON.parse(e.consumed.raw),e.consumed.parsed));
  const r=e.receipt.parsed,c=e.consumed.parsed;
  check(p+"receipt source",same(r.source,e.before)&&r.module===e.module);
  check(p+"one original failure",r.status==="REJECTED"&&r.exit_code===1&&r.original_invocations===1&&r.accepted_provider_invocations===0);
  check(p+"not adoptable",r.adoptable_object===false);
  check(p+"stdout binding",r.stdout.bytes===e.stdout.pin.bytes&&r.stdout.sha256===e.stdout.pin.sha256);
  check(p+"empty stderr binding",r.stderr.bytes===0&&r.stderr.sha256===e.stderr.pin.sha256);
  check(p+"consumed no reentry",c.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&c.reentry_allowed===false&&c.unknown_outcome_requires_preservation===true);
  check(p+"marker target identity",c.target.index===e.index&&same(c.target.source,e.before)&&c.target.module===e.module&&c.target.relative_source===e.relative_source);
  check(p+"marker limits",same(c.limits,r.limits)&&r.limits.timeout_seconds===1200&&r.limits.address_space_bytes===6442450944&&r.limits.jobs===1);
  check(p+"batch row exact",same(e.original_batch_row,r));
  check(p+"exact measured error",e.stdout.raw.startsWith(e.relative_source+":"+(e.index===38?"96":"137")+":2: error: failed to synthesize\n  Decidable"));
  check(p+"one diagnostic error",lines(e.stdout.raw,/: error:/g).length===1);
  check(p+"fresh absent from canonical consumption",!input.consumed773_ids.includes(e.after.git_blob));
  check(p+"fresh absent from accepted providers",![...graph.values()].some(x=>x.source.git_blob===e.after.git_blob));
  for(const m of e.imports)check(p+"accepted direct "+m,graph.has(m));
 }
 for(const s of input.defining_sources){
  check("supplier bytes "+s.module,pin(s.full_source,s.source));
  check("supplier source authority "+s.module,same(graph.get(s.module)?.source,s.source));
  check("supplier imports "+s.module,same(lines(s.full_source,/^import .+$/gm).map(x=>x.slice(7)),s.imports)&&same(s.imports,graph.get(s.module)?.imports));
  check("supplier declarations "+s.module,same(ex(s.full_source),s.declarations));
  for(const d of s.declarations)check("complete supplier header "+d.qualified_name,d.full_type.length>0);
 }
 for(const n of graph.values()){
  check("provider source pin "+n.module,!!n.source?.git_blob&&n.source.bytes>0);
  check("provider object authority "+n.module,!!n.object?.sha256&&n.object.bytes>0&&!!n.provider);
  for(const m of n.imports||[])check("graph resolves "+n.module+" -> "+m,graph.has(m)||input.dependency_graph.sdk_boundary.includes(m));
 }
 const trace=input.entries.find(x=>x.index===55).full_after.match(/structure Trace where\n([\s\S]*?)\ndef trace/)[1];
 check("Trace fields retain 29 Nat coordinates",(trace.match(/^  \w+ : Nat$/gm)||[]).length===29);
 const selected=input.entries.find(x=>x.index===55).declaration_comparison.find(x=>x.before.name==="selected_of_equations");
 check("record-valued public conclusion complete",selected.after.full_type.includes("Selected {c71:=")&&selected.after.full_type.includes("a1:=F,p2:=p2} "));
 check("all limits unchanged in repairs",input.entries.every(x=>!x.operation.after.includes("set_option")));
 check("local decision declarations 2 and5",input.entries[0].operation.after.match(/\bletI\b/g).length===2&&input.entries[1].operation.after.match(/\bletI\b/g).length===5);
 check("baseline plus Original66 overlay qualified",input.original_batch.summary.passes===9&&input.original_batch.summary.rejected===4&&input.original_batch.summary.uninvoked===49);
 check("no execution",Object.values(input.execution).every(x=>x===0));
 return {schema:"P196_NATIVE66_38_55_STATIC_CHECK_RESULT_V1",counts,comparisons:checks.length,failures:checks.filter(x=>!x.pass).length,checks,qualification:"Static source/metadata comparisons only. No Lean, source, predicate, certificate, arithmetic table, provider or control was evaluated."};
}
