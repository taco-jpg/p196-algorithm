function checkActualFirstContact(x,H){
const checks=[],ck=(label,pass)=>checks.push({label,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
const pin=p=>({git_blob:p.git_blob,bytes:p.bytes,sha256:p.sha256}),same=(a,b)=>eq(pin(a),pin(b));
const source=x.source.raw,driver=x.driver.raw,decls=x.declarations,types=x.types;
ck("source identity",same(H.textPin(source),x.source.pin));ck("driver identity",same(H.textPin(driver),x.driver.pin));
ck("source import",eq([...source.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalActualFirstReserveLoss"]));
ck("driver import",eq([...driver.matchAll(/^import ([^\n]+)$/gm)].map(m=>m[1]),["P196.CarrySwitchOriginalActualFirstContact"]));
ck("eight declarations",decls.length===8&&[...source.matchAll(/^(?:private )?theorem /gm)].length===8);
ck("five private adapters",decls.filter(d=>d.visibility==="private").length===5);ck("three public types",types.length===3);
ck("no proof bypass",!/\b(?:sorry|admit|native_decide|axiom|unsafe|implemented_by)\b/.test(source));
ck("source audits",eq([...source.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),types.map(t=>t.name)));
ck("driver audits",eq([...driver.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),types.map(t=>t.qualified_name)));
for(const d of decls){
 ck(d.name+" declaration extent",source.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
 ck(d.name+" header extent",source.slice(d.source_header_start_utf16,d.source_header_end_utf16)===d.full_header);
 ck(d.name+" declaration hash",same(H.textPin(d.full_declaration),d.declaration_identity));ck(d.name+" header hash",same(H.textPin(d.full_header),d.header_identity));
 const donor=x.donor_api.data.own_declarations[d.donor.declaration_locator[1]];
 ck(d.name+" donor span",x.donor_source.raw.slice(...d.donor.source_span)===donor.full_declaration);ck(d.name+" result literal",d.return_type===donor.return_type);
 if(d.visibility==="private")ck(d.name+" private literal",d.full_declaration===donor.full_declaration);
 else {ck(d.name+" actual premise",d.full_header.includes("(hc : ActualProfile q L threshold c)")&&!/\b(?:B|hLow|GreatestActual)\b/.test(d.full_header));ck(d.name+" positive period",d.full_header.includes("(p : Nat) (hp : 0<p) (hReturn : iterate profileSuccessor p c=c)"));ck(d.name+" full type",d.full_type==="∀ "+d.binders+",\n  "+d.return_type);}
}
for(const t of types){
 const d=decls[t.api_declaration_locator[1]],e=d.full_header.replace(/^theorem \w+/,"example")+" :=\n  @"+d.qualified_name+" "+d.explicit_arguments.join(" ");
 ck(t.name+" source binding",same(t.source,x.source.pin));ck(t.name+" driver binding",same(t.driver,x.driver.pin));ck(t.name+" full example",t.full_imported_example===e);
 ck(t.name+" driver extent",driver.slice(t.driver_start_utf16,t.driver_end_utf16)===e);ck(t.name+" full type join",t.full_type===d.full_type&&t.full_header===d.full_header);ck(t.name+" example hash",same(H.textPin(e),t.example_identity));
}

for(const f of x.inverse.files){const raw=f.name==="source"?source:driver;ck(f.name+" empty base",f.before_utf8===""&&same(f.before,H.textPin("")));ck(f.name+" whole addition",f.after_utf8===raw&&same(f.after,H.textPin(raw)));let s=f.before_utf8;
for(const [i,e]of f.regions.entries()){ck(f.name+" addition "+i,s.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length);}ck(f.name+" forward",s===raw);
for(const [i,e]of f.regions.slice().reverse().entries()){ck(f.name+" inverse "+i,s.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after);s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length);}ck(f.name+" reverse",s==="");}
let edits=0;
for(const t of x.reuse.public_transformations){ck(t.new_name+" donor whole",x.donor_source.raw.slice(...t.donor_extent)===t.before_utf8);let s=t.before_utf8;
for(const [j,e]of t.edits.entries()){ck(t.new_name+" forward "+j,s.slice(e.start_utf16,e.start_utf16+e.before.length)===e.before);s=s.slice(0,e.start_utf16)+e.after+s.slice(e.start_utf16+e.before.length);}
ck(t.new_name+" exact forward",s===t.after_utf8&&decls.find(d=>d.name===t.new_name).full_declaration===s);
for(const[j,e]of t.edits.slice().reverse().entries()){ck(t.new_name+" reverse "+j,s.slice(e.start_utf16,e.start_utf16+e.after.length)===e.after);s=s.slice(0,e.start_utf16)+e.before+s.slice(e.start_utf16+e.after.length);}ck(t.new_name+" exact reverse",s===t.before_utf8);edits+=t.edits.length;}
ck("18 public edits",edits===18);
const strict=x.reuse.strict_prefix_body;
ck("actual-prefix donor",x.actual_tail_source.raw.slice(...strict.donor_span)===strict.donor_full_declaration);
ck("strict input only",strict.old_body_utf8.replace("(hWindow r (by omega))","(hBefore r hr)")===strict.new_body_utf8);
ck("exact strict body",decls.find(d=>d.name==="actual_supplied_strict_prefix_stock_phases").full_declaration.endsWith(strict.new_body_utf8));
ck("no inclusive supplier call",!source.includes("actual_supplied_window_stock_phases"));
ck("strict affine input",source.includes("(iterate profileSuccessor r c) (hForward r).1 hRanks (n+r)\n      (hBefore r hr)"));
ck("adjacent rank equality",source.includes("(hStable (r+1)).trans (hStable r).symm"));
ck("horizon and period bound",types[2].full_header.includes("p<t ∧ t≤reserveLossHorizon q L c n p i0"));
ck("short stock bounds",types[1].full_header.includes("1≤actualStock q L c n t i ∧ actualStock q L c n t i≤2"));
ck("own negative shift",types[1].full_header.includes("cycleStockShift c p i<0"));
ck("exact timer quotient",types[1].full_header.includes("((t/p : Nat) : Int)*cycleStockShift c p i"));

ck("41 contracts",x.contracts.length===41);ck("22 whole suppliers",Object.keys(x.suppliers).length===22);
for(const [module,s]of Object.entries(x.suppliers))ck(module+" whole source",same(H.textPin(s.raw),s.pin));
for(const c of x.contracts){const s=x.suppliers[c.module];ck(c.qualified_name+" source binding",same(s.pin,c.source));ck(c.qualified_name+" complete extent",s.raw.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);ck(c.qualified_name+" header prefix",c.full_declaration.startsWith(c.full_header));ck(c.qualified_name+" declaration hash",same(H.textPin(c.full_declaration),c.declaration_identity));ck(c.qualified_name+" header hash",same(H.textPin(c.full_header),c.header_identity));}
ck("Std complete source",same(H.textPin(x.std_source.raw),x.std.source));ck("Std exact contract",x.std_source.raw.slice(x.std.source_start_utf16,x.std.source_end_utf16)===x.std.full_declaration);
const c=x.closure,base=x.parent_closure;
ck("73 modules",c.modules.length===73&&c.counts.modules===73);ck("unique modules",new Set(c.modules.map(r=>r.module)).size===73);
ck("54 qualified/18 pending/own",c.counts.qualified_providers===54&&c.counts.pending_parent_sources===18&&c.counts.own_uncompiled===1);
ck("topological order",eq(c.topological_order,c.modules.map(r=>r.module)));
for(let i=0;i<base.modules.length-1;i++)ck("literal inherited parent "+base.modules[i].module,eq(c.modules[i],base.modules[i]));
const own=c.modules.at(-1),parent=c.modules.at(-2);
ck("own source",same(own.source,x.source.pin));ck("own only import",eq(own.imports,["P196.CarrySwitchOriginalActualFirstReserveLoss"]));ck("own no object",own.object===null&&own.status==="OWN_SOURCE_ONLY_UNCOMPILED_OUTSIDE_FIXED_GUARD34");
ck("actual-loss parent source",same(parent.source,x.loss_peer.data.subject.source));ck("actual-loss parent API",same(parent.qualification.source_API,x.loss_peer.data.subject.API));ck("actual-loss closed peer",same(parent.qualification.distinct_peer,x.loss_peer.pin)&&x.loss_peer.data.findings.length===0);
for(const [i,m]of c.modules.entries()){for(const imp of m.imports)ck(m.module+" imports "+imp,c.standard_imports.includes(imp)||c.modules.slice(0,i).some(r=>r.module===imp));}
const qs=c.modules.filter(r=>r.object),qmap=new Map(x.qualified.data.providers.map(r=>[r.module,r]));
ck("54 exact qualified rows",qs.length===54);ck("unchanged prior object bytes",qs.reduce((s,r)=>s+r.object.bytes,0)===37465576&&c.counts.prior_object_bytes===37465576);
for(const r of qs){const q=qmap.get(r.module);ck(r.module+" prior source",!!q&&same(r.source,q.source));ck(r.module+" prior object",!!q&&same(r.object,q.object));}
ck("original33 zero admissions",x.adoption.data.source_and_type_admissions.length===0&&x.adoption.data.provider_count_after_admission===54&&x.adoption.data.new_original_object_bytes===0);
ck("current955 count",x.consumption.data.count===955&&x.consumption.data.excluded_source_ids.length===955);
ck("fresh source eligible",!x.consumption.data.excluded_source_ids.includes(x.source.pin.git_blob));
ck("donor remains unconsumed",!x.consumption.data.excluded_source_ids.includes(x.donor_source.pin.git_blob));
ck("exact original33 authority",same(c.latest_original33_boundary.adoption,x.adoption.pin)&&same(c.latest_original33_boundary.current955,x.consumption.pin));
ck("owned reservation readback",x.anchor.body===x.expected_anchor_body&&x.anchor.id===8272501285);
return {schema:"P196_ACTUAL_FIRST_CONTACT_AUTHOR_STATIC_CHECKS_V1",comparisons:checks.length,findings:checks.filter(c=>!c.pass),checks,execution:{pure_text_checks:true,lean:false,source:false,driver:false,provider:false,original_endpoint:false,ref_mutation:false}};
}
