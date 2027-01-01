function inspectActualNondepletingTail(input,H) {
const checks=[],ck=(label,ok)=>checks.push({label,pass:!!ok});
const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>p==null?null:({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256});
const same=(a,b)=>eq(pin(a),pin(b)),norm=s=>s.replace(/\s+/g," ").trim();
const at=(o,path)=>path.reduce((a,k)=>a[k],o);
const a=input.api.data,src=input.source.raw,drv=input.driver.raw,c=input.closure.data;
const own=a.own_declarations,types=a.public_types,contracts=input.contracts.data.contracts;
ck("complete source identity",same(H.textPin(src),a.subject.source));
ck("complete driver identity",same(H.textPin(drv),a.subject.driver));
ck("API whole source literal",a.whole_source_utf8===src);
ck("API whole driver literal",a.complete_public_type_driver.whole_utf8===drv);
ck("exact declaration/private/type/audit counts",own.length===9&&own.filter(d=>d.visibility==="private").length===5&&types.length===4&&a.ordered_audits.length===4);
ck("declaration document literal",eq(own,input.declarations.data.declarations));
ck("type document literal",eq(types,input.types.data.public_types));
ck("type document driver",input.types.data.whole_driver_utf8===drv);
ck("source declaration count",[...src.matchAll(/^(?:private )?theorem /gm)].length===9);
ck("imported example count",[...drv.matchAll(/^example\b/gm)].length===4);
for(let i=0;i<2;i++)ck("whole addition "+i,input.inverse.data.files[i].before_utf8===""&&input.inverse.data.files[i].after_utf8===[src,drv][i]);
ck("existing sources unmodified",input.inverse.data.existing_sources_modified===false);
ck("addition source pin",same(input.inverse.data.source,a.subject.source));
ck("addition driver pin",same(input.inverse.data.driver,a.subject.driver));
for(const d of own){
ck(d.name+" source span",src.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
ck(d.name+" header span",src.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
ck(d.name+" header identity",same(H.textPin(d.full_header),d.header_identity));
ck(d.name+" declaration identity",same(H.textPin(d.full_declaration),d.declaration_identity));
ck(d.name+" source owner",same(d.source,a.subject.source));
}
for(const t of types){
const d=at(a,t.api_declaration_locator),ex=t.full_imported_example;
ck(t.name+" declaration binding",d.qualified_name===t.qualified_name&&d.full_header===t.full_header&&d.full_type===t.full_type);
ck(t.name+" driver span",drv.slice(t.driver_start_utf16,t.driver_end_utf16)===ex);
ck(t.name+" example identity",same(H.textPin(ex),t.example_identity));
ck(t.name+" full type equality",norm(t.full_header.replace(/^theorem\s+\S+/,""))===norm(ex.slice(7,ex.lastIndexOf(":="))));
ck(t.name+" exact arguments",ex.endsWith("@"+t.qualified_name+" "+t.explicit_arguments.join(" ")));
ck(t.name+" source/driver",same(t.source,a.subject.source)&&same(t.driver,a.subject.driver));
}
const audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]);
ck("source audit order",eq(audits(src).map(n=>a.subject.namespace+"."+n),a.ordered_audits));
ck("driver audit order",eq(audits(drv),a.ordered_audits));
ck("public order",eq(a.public_type_order,types.map(t=>t.qualified_name)));
ck("complete imported examples",eq(a.complete_public_type_driver.examples,types.map(t=>t.full_imported_example)));

const reuse=input.reuse.data;
ck("five credited adapters",reuse.private_adapters.length===5);
for(const r of reuse.private_adapters){
 const donor=input.suppliers.find(s=>s.pin.git_blob===r.donor_source.git_blob);
 ck(r.name+" donor pin",!!donor&&same(donor.pin,r.donor_source));
 ck(r.name+" donor span",!!donor&&donor.raw.slice(...r.donor_span)===r.full_declaration);
 ck(r.name+" own span",src.slice(...r.current_span)===r.full_declaration);
 ck(r.name+" copy identity",same(H.textPin(r.full_declaration),r.identity));
}
const rb=reuse.return_rank_block,cyc=input.suppliers.find(s=>s.pin.git_blob===rb.source.git_blob);
ck("credited rank donor",!!cyc&&cyc.raw.slice(rb.start_utf16,rb.end_utf16)===rb.full_utf8);
ck("credited rank own",src.slice(...rb.current_span)===rb.full_utf8);
const supplied=own.find(d=>d.name==="actual_supplied_window_stock_phases").full_declaration;
ck("supplied window input n",supplied.includes("(n t : Nat)")&&supplied.includes("(hWindow : ∀ j, j≤t")&&!supplied.includes("obtain ⟨n"));
ck("supplied step given hWindow",supplied.includes("(hWindow r (by omega))")&&supplied.includes("(n+r)"));
const period=own.find(d=>d.name==="actual_supplied_period_restores_reserve").full_declaration;
ck("period supplied start",period.includes("(n : Nat) (hStart : Realizes q L threshold c (2*p+3) n)"));
ck("period all-coordinate sign",period.includes("(hNonnegative : ∀ i : Nat, 0≤cycleStockShift c p i)"));
ck("period explicit return rewrite",period.includes("rw [hReturn] at hOnce\n      simpa only [iterate,Nat.add_zero] using hOnce"));
const tail=own.find(d=>d.name==="actual_supplied_nondepleting_tail").full_declaration;
ck("same n period induction",tail.includes("(n+p*k) ih")&&tail.includes("n+p*k+s=n+j"));
ck("every phase division",tail.includes("let k := j/p")&&tail.includes("let s := j%p")&&tail.includes("Nat.mod_add_div j p"));
ck("supplied tail no new n",!tail.includes("obtain ⟨n")&&!tail.includes("actual_cycle_stock_phases"));
const cofinal=own.find(d=>d.name==="actual_nondepleting_tail").full_declaration;
ck("cofinal n selected once",[...cofinal.matchAll(/obtain ⟨n,/g)].length===1);
ck("cofinal zero-horizon reserve",cofinal.includes("actual_cycle_stock_phases q L threshold ha c hc p hp hReturn 0 T (2*p+3)"));
ck("cofinal same n delegate",cofinal.includes("q L threshold ha c hc p hp hReturn hNonnegative n hStart"));
for(const d of own.filter(d=>d.visibility!=="private")){
 ck(d.name+" no maximality/LowBound",!/\bGreatestActual\b|\bhLow\b/.test(d.full_header));
 ck(d.name+" positive full return",d.full_header.includes("(hp : 0<p)")&&d.full_header.includes("(hReturn : iterate profileSuccessor p c=c)"));
}
ck("52 contracts",contracts.length===52);
ck("20 complete suppliers",input.suppliers.length===20);
for(const s of input.suppliers)ck(s.module+" complete source identity",same(H.textPin(s.raw),s.pin));
for(const d of contracts){
 const s=input.suppliers.find(s=>s.module===d.module);
 ck(d.qualified_name+" full supplier binding",!!s&&same(s.pin,d.source));
 ck(d.qualified_name+" full source slice",!!s&&s.raw.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck(d.qualified_name+" declaration identity",same(H.textPin(d.full_declaration),d.declaration_identity));
 ck(d.qualified_name+" header identity",same(H.textPin(d.full_header),d.header_identity));
 ck(d.qualified_name+" declaration header",d.full_declaration.startsWith(d.full_header));
}

ck("declaration document reference",same(a.declaration_document,input.declarations.pin));
ck("type document reference",same(a.public_type_document,input.types.pin));
ck("contract document reference",same(a.direct_defining_contracts.reference,input.contracts.pin));
ck("inline contracts literal",eq(a.direct_defining_contracts.contracts,contracts));
ck("closure reference",same(a.complete_source_closure.reference,input.closure.pin));
ck("inline closure modules literal",eq(a.complete_source_closure.modules,c.modules));
ck("71 module closure",c.modules.length===71&&new Set(c.modules.map(m=>m.module)).size===71);
ck("54/16/own closure counts",c.counts.artifact_available_rows===54&&c.counts.pending_parent_sources===16&&c.counts.own_uncompiled===1);
ck("topological order literal",eq(c.topological_order,c.modules.map(m=>m.module)));
const q=input.qualified.data.providers,g=input.graph.data.modules;
const order=new Map(c.modules.map((m,i)=>[m.module,i]));
for(const r of c.modules){
 if(r.module===a.subject.module){
  ck("own closure source",same(r.source,a.subject.source));
  ck("own closure object absent",r.object===null);
 } else {
  const gr=g.find(x=>x.module===r.module);
  ck(r.module+" graph source",!!gr&&same(gr.source,r.source));
  ck(r.module+" graph imports",!!gr&&eq(gr.imports,r.imports));
  ck(r.module+" graph object",!!gr&&same(gr.object,r.object));
 }
 for(const imp of r.imports)if(imp.startsWith("P196."))
  ck(r.module+" dependency "+imp,order.has(imp)&&order.get(imp)<order.get(r.module));
 if(r.object){
  const pr=q.find(x=>x.module===r.module);
  ck(r.module+" qualified source",!!pr&&same(pr.source,r.source));
  ck(r.module+" qualified object",!!pr&&same(pr.object,r.object));
  ck(r.module+" unchanged original scope",r.status==="EXISTING_QUALIFIED_PROVIDER_SCOPE_UNCHANGED"&&!!pr);
 }
}
ck("54 artifact rows",c.modules.filter(r=>r.object).length===54);
ck("whole prior object bytes",c.modules.reduce((n,r)=>n+(r.object?.bytes||0),0)===37465576);
ck("current qualified table binding",same(c.current54_table,input.qualified.pin));
ck("current graph binding",same(a.current_authority.current_graph,input.graph.pin));
ck("actual33 adoption binding",same(a.current_authority.adoption33,input.adoption.pin));
ck("current955 binding",same(a.current_authority.current955,input.context.pin));
ck("actual33 zero admissions",input.adoption.data.source_and_type_admissions.length===0&&input.adoption.data.new_original_object_bytes===0);
ck("actual33 prior54 unchanged",input.adoption.data.original_pool_unchanged===true&&input.adoption.data.provider_count_after_admission===54);
ck("current955 exact exclusion set",input.context.data.count===955&&input.context.data.excluded_source_ids.length===955&&new Set(input.context.data.excluded_source_ids).size===955);
ck("fresh tail unconsumed",!input.context.data.excluded_source_ids.includes(a.subject.source.git_blob));
for(const p of a.current_parent_bindings){
 const old=input.parent_APIs.find(x=>x.data.subject.module===p.module);
 ck(p.module+" parent source",!!old&&same(p.source,old.data.subject.source));
 ck(p.module+" parent driver",!!old&&same(p.driver,old.data.subject.driver));
 ck(p.module+" parent API",!!old&&same(p.API,old.pin));
 ck(p.module+" pending native",/NATIVE_PENDING/.test(p.status));
}
const code=src.replace(/\/-[\s\S]*?-\//g," ").replace(/--[^\n]*/g," ");
ck("no proof bypass token in code",!/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(code));
ck("source/driver/native/endpoint executions zero",["source","driver","provider","compiler","native","original_endpoint","archive","refs"].every(k=>a.execution[k]===0));
return {schema:"P196_ACTUAL_NONDEPLETING_TAIL_RUNTIME_PEER_CHECKS_V1",comparisons:checks.length,findings:checks.filter(x=>!x.pass),checks};
}
