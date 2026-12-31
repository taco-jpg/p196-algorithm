/* Independent static text/identity checks. No target proof or certificate evaluation. */
const parseSource = function(raw,module){
 const matches=[...raw.matchAll(/^(?:(private|protected)\s+)?(theorem|lemma|def|abbrev|structure|inductive|elab)\s+("[^"]+"|[^\s(:]+)/gm)];
 const ns=[...raw.matchAll(/^namespace ([^\n]+)$/gm)][0]?.[1]||"";
 const declarations=matches.map((m,i)=>{
  let end=i+1<matches.length?matches[i+1].index:raw.length;
  const tail=raw.slice(m.index,end),stop=tail.search(/^#print |^end(?: |$)/m);if(stop>=0)end=m.index+stop;
  const body=raw.slice(m.index,end).trimEnd()+"\n";
  const pos=m[2]==="elab"?body.indexOf("=>"):body.indexOf(":= by")>=0?body.indexOf(":= by"):body.indexOf(":=");
  const type=["structure","inductive"].includes(m[2])||pos<0?body.trimEnd():body.slice(0,pos).trimEnd();
  const name=m[3].replace(/^"|"$/g,"");
  return {module,name,qualified_name:m[2]==="elab"?name:ns+"."+name,kind:m[2],visibility:m[1]||"public",full_type:type,full_declaration:body,start_utf16:m.index,end_utf16:end};
 });
 return {module,namespace:ns,imports:[...raw.matchAll(/^import ([^\n]+)$/gm)].map(x=>x[1]),options:[...raw.matchAll(/^set_option [^\n]+$/gm)].map(x=>x[0]),literal_ordered_audits:[...raw.matchAll(/^#print axioms [^\n]+$/gm)].map(x=>x[0]),declarations};
};
const checkRootRepairs = function(api,inverse,evidence,selection,qualification,currentSources,registry,ledger,H,parse){
 const canonical=x=>Array.isArray(x)?x.map(canonical):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,canonical(x[k])])):x,eq=(a,b)=>JSON.stringify(canonical(a))===JSON.stringify(canonical(b));
 const checks=[];const check=(label,ok)=>checks.push({label,ok:!!ok});
 for(const s of api.subjects){
  const ev=evidence.rows.find(r=>r.index===s.index),inv=inverse.rows.find(r=>r.index===s.index),orig=selection.subjects.find(r=>r.index===s.index),actual=currentSources[s.index];
  check("old/source/"+s.index,eq(H.textPin(s.full_parent_source),s.parent));check("new/source/"+s.index,eq(H.textPin(s.full_current_source),s.current));check("independent new read/"+s.index,actual===s.full_current_source);check("original failure body/"+s.index,ev.originals["SOURCE.lean.txt"].raw===s.full_parent_source);check("original selection source/"+s.index,eq(orig.source,s.parent));check("inverse old/new/"+s.index,inv.whole_original===s.full_parent_source&&inv.whole_current===s.full_current_source);
  let work=inv.whole_original;for(const [j,e]of inv.operations.entries()){check("forward region/"+s.index+"/"+j,work.slice(e.offset_utf16,e.offset_utf16+e.before.length)===e.before);work=work.slice(0,e.offset_utf16)+e.after+work.slice(e.offset_utf16+e.before.length);}
  check("whole forward/"+s.index,work===s.full_current_source);for(const [j,e]of [...inv.operations].reverse().entries()){check("reverse region/"+s.index+"/"+j,work.slice(e.offset_utf16,e.offset_utf16+e.after.length)===e.after);work=work.slice(0,e.offset_utf16)+e.before+work.slice(e.offset_utf16+e.after.length);}check("whole reverse/"+s.index,work===s.full_parent_source);
  const p=parse(s.full_parent_source,s.module),n=parse(s.full_current_source,s.module);check("declaration count/"+s.index,p.declarations.length===n.declarations.length);check("imports/"+s.index,eq(p.imports,n.imports)&&eq(n.imports,s.imports));check("options/"+s.index,eq(p.options,n.options)&&eq(n.options,s.options));check("literal audit order/"+s.index,eq(p.literal_ordered_audits,n.literal_ordered_audits));check("qualified audits/"+s.index,eq(n.literal_ordered_audits.map(x=>n.namespace+"."+x.slice("#print axioms ".length)),s.ordered_audits));const changed=[];
  for(let i=0;i<p.declarations.length;i++){const a=p.declarations[i],b=n.declarations[i];check("name/"+s.index+"/"+i,a.name===b.name);check("full type/"+s.index+"/"+a.name,a.full_type===b.full_type);const declared=s.full_declarations.find(d=>d.name===b.name);check("API full type/"+s.index+"/"+a.name,declared?.full_type===b.full_type);check("API declaration/"+s.index+"/"+a.name,declared?.full_declaration.trim()===b.full_declaration.trim());if(a.full_declaration!==b.full_declaration)changed.push(a.name);else check("unchanged body/"+s.index+"/"+a.name,true);}
  check("changed proof bodies/"+s.index,eq(changed,s.changes));
  const receipt=JSON.parse(ev.originals["RECEIPT.json"].raw),marker=JSON.parse(ev.originals["SOURCE_CONSUMED.json"].raw);
  for(const [name,row]of Object.entries(ev.originals))check("exact measured blob/"+s.index+"/"+name,eq(H.textPin(row.raw),row.identity));
  check("receipt pin/"+s.index,eq(ev.receipt,s.original_receipt));check("receipt reject/"+s.index,receipt.status==="REJECTED"&&receipt.exit_code===1&&receipt.original_invocations===1&&receipt.accepted_provider_invocations===0&&!receipt.adoptable_object);check("receipt source/"+s.index,eq(receipt.source,s.parent));check("consumption before entry/"+s.index,marker.status==="CONSUMED_BEFORE_PROCESS_ENTRY"&&marker.reentry_allowed===false&&eq(marker.target.source,s.parent));
  check("limits/"+s.index,eq(receipt.limits,{address_space_bytes:6442450944,jobs:1,timeout_seconds:1200}));for(const k of ["stdout","stderr"]){const r=ev.originals[k.toUpperCase()+".txt"];check("API stream/"+s.index+"/"+k,eq(s.original_streams[k.toUpperCase()+".txt"],r));check("receipt stream/"+s.index+"/"+k,receipt[k].bytes===r.identity.bytes&&receipt[k].sha256===r.identity.sha256);}
  check("fresh absent canonical ledger/"+s.index,!ledger.consumed_source_ids.includes(s.current.git_blob));check("fresh absent original cohort/"+s.index,!selection.subjects.some(r=>r.source.git_blob===s.current.git_blob));const q=qualification.subjects.find(r=>r.index===s.index);check("qualified rejected/"+s.index,q.classification==="CONSUMED_COMPLETE_REJECTED"&&eq(q.source,s.parent)&&eq(q.receipt,s.original_receipt));
  const inserts=inv.operations.map(x=>x.after).join("\n");check("no proof escape/"+s.index,!/\bsorry\b|\badmit\b|\baxiom\b|\bnative_decide\b|\bunsafe\b/.test(inserts));
 }
 const supplier=api.return_supplier;check("Return supplier identity",eq(H.textPin(supplier.full_source),supplier.source));
 const sr=selection.subjects.find(r=>r.module===supplier.module),sq=qualification.subjects.find(r=>r.module===supplier.module);check("Return supplier exact selection",eq(sr?.source,supplier.source));check("Return supplier qualified PASS pending adoption",sq?.classification==="CONSUMED_COMPLETE_PASS"&&qualification.root_adoption_required&&!qualification.adoption_authorized);
 const s37=api.subjects.find(s=>s.index===37),s51=api.subjects.find(s=>s.index===51);
 const returnDecl=parse(supplier.full_source,supplier.module).declarations.find(d=>d.name==="ReturnPort"),refinedDecl=parse(s37.full_current_source,s37.module).declarations.find(d=>d.name==="RefinedReturnPort");
 function arms(d){return d.full_declaration.slice(d.full_declaration.indexOf(":=")+2).split("\n").map(x=>x.trim()).filter(x=>x.startsWith("(")).map(x=>x.replace(/\s*∨\s*$/,"").trim());}
 const old=arms(returnDecl),cur=arms(refinedDecl);check("Return seven arms",old.length===7);check("Refined five arms",cur.length===5);for(const [j,k]of [0,1,2,3,6].entries())check("retained exact branch/"+k,old[k]===cur[j]);for(const k of [4,5])check("discarded forbidden triple/"+k,old[k].startsWith("(b=1 ∧ c=1 ∧ i=0 ∧"));
 const d37=parse(s37.full_current_source,s37.module).declarations,ref=d37.find(d=>d.name==="return_refined").full_declaration,val=d37.find(d=>d.name==="refined_values").full_declaration,both=d37.find(d=>d.name==="refined_both_one").full_declaration;
 for(const fragment of ["rcases old with p0 | p1 | p2 | p3 | bad0 | bad1 | p4","Or.inl p0","Or.inr (Or.inl p1)","Or.inr (Or.inr (Or.inl p2))","Or.inr (Or.inr (Or.inr (Or.inl p3)))","forbidden ⟨bad0.1,bad0.2.1,bad0.2.2.1⟩","forbidden ⟨bad1.1,bad1.2.1,bad1.2.2.1⟩","Or.inr (Or.inr (Or.inr (Or.inr p4)))"])check("explicit return map/"+fragment,ref.includes(fragment));
 check("five projection branches",val.includes("rcases ports with p0 | p1 | p2 | p3 | p4"));check("both-one exact survivors",both.includes("⟨_,_,hi,hk,hz,hu,hK,hV⟩")&&both.includes("exact ⟨hi,hk,hz,hu,hK,hV⟩"));
 const ev37=evidence.rows.find(r=>r.index===37),ev51=evidence.rows.find(r=>r.index===51);check("OOM no source location",ev37.originals["STDOUT.txt"].raw===""&&ev37.originals["STDERR.txt"].raw==="INTERNAL PANIC: out of memory\n");check("OOM attribution qualified",api.explanations.source37.includes("No particular original line"));check("measured exact residue goal",ev51.originals["STDOUT.txt"].raw.includes("⊢ 7 + a + (9 + 1) % 10 = 7 + a"));check("source51 six-byte insertion",s51.full_current_source.length-s51.full_parent_source.length===6&&s51.full_current_source.includes("  rw [quotient,residue]\n  rfl\n\ntheorem image71_eight"));
 check("source/API no invocation",api.status.includes("SOURCE")&&registry.length===1053&&ledger.count===732);
 return {checks,check_count:checks.length,findings:checks.filter(c=>!c.ok),scope:"Static whole-source/delta/contract/evidence comparison only",source_execution:false,finite_evaluation:false};
};
