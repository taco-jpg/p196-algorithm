const author = function(I,H){
 const checks=[];function ok(name,v,detail=null){checks.push({name,ok:!!v,...(v?{}:{detail})});}
 function same(name,a,b){ok(name,H.equal(a,b),{actual:a,expected:b});}
 const sp=I.source.pin,dp=I.driver.pin,S=I.source.raw,D=I.driver.raw,ns=I.module;
 same("source whole identity",H.textPin(S),sp);same("driver whole identity",H.textPin(D),dp);
 const audits=s=>[...s.matchAll(/^#print axioms ([^\s]+)$/gm)].map(m=>m[1]);
 same("source audits",audits(S),I.types.ordered_axiom_audits);same("driver audits",audits(D),I.types.ordered_axiom_audits);
 ok("three imported examples",(D.match(/^example\s*:/gm)||[]).length===3);
 ok("three public endpoints",I.declarations.declarations.filter(x=>!x.private).length===3);
 ok("no unproved source commands",!(/^\s*axiom\b|\bsorry\b|\badmit\b|\bnative_decide\b|\bunsafe\b/m.test(S)));
 same("driver single import",[...D.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]),[ns]);
 same("three public names",I.types.types.map(x=>x.qualified_name),I.types.ordered_axiom_audits);
 for(const d of I.declarations.declarations){
  same("own source "+d.name,d.source,sp);
  ok("own full extent "+d.name,S.slice(d.source_start_utf16,d.source_end_utf16)===d.full_declaration);
  same("own header digest "+d.name,H.textPin(d.full_header),d.header_identity);
  same("own body digest "+d.name,H.textPin(d.full_declaration),d.declaration_identity);
  ok("own header literal "+d.name,d.full_declaration.startsWith(d.full_header));
  ok("own start byte "+d.name,H.textPin(S.slice(0,d.source_start_utf16)).bytes===d.source_start_byte);
  ok("own end byte "+d.name,H.textPin(S.slice(0,d.source_end_utf16)).bytes===d.source_end_byte);
 }
 for(const t of I.types.types){
  const d=I.declarations.declarations.find(x=>x.qualified_name===t.qualified_name);
  same("public full header "+t.name,t.complete_source_type,d.full_header);
  same("public own source "+t.name,t.source,sp);
  ok("driver full type "+t.name,D.slice(t.driver_start_utf16,t.driver_end_utf16)===t.complete_imported_example);
  same("type hash "+t.name,H.textPin(t.complete_imported_type),t.type_identity);
  same("example hash "+t.name,H.textPin(t.complete_imported_example),t.example_identity);
  ok("all explicit arguments quantified "+t.name,t.complete_imported_example.startsWith("example : ∀ "));
  ok("qualified theorem RHS "+t.name,t.complete_imported_example.endsWith("@"+t.qualified_name));
 }
 const authority=I.providers.pin,P=JSON.parse(I.providers.raw).providers,prior=JSON.parse(I.priorProviders.raw).providers;
 ok("actual162 size",P.length===162);ok("historical159 size",prior.length===159);
 for(let i=0;i<159;i++)same("historical159 complete row "+i,P[i],prior[i]);
 for(const section of [["project",I.contracts],["SDK",I.sdk]]){
  const [tag,obj]=section;
  for(const w of obj.whole_sources)same(tag+" whole "+w.module,H.textPin(w.full_source_utf8),w.source);
  for(const c of obj.contracts){
   const w=obj.whole_sources.find(x=>x.module===c.module);
   ok(tag+" source owner exists "+c.qualified_name,!!w);if(!w)continue;
   same(tag+" owner identity "+c.qualified_name,c.source,w.source);
   ok(tag+" whole declaration "+c.qualified_name,w.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
   same(tag+" header digest "+c.qualified_name,H.textPin(c.full_header),c.header_identity);
   same(tag+" declaration digest "+c.qualified_name,H.textPin(c.full_declaration),c.declaration_identity);
   ok(tag+" header prefix "+c.qualified_name,c.full_declaration.startsWith(c.full_header));
   if(c.source_start_byte!==undefined)ok(tag+" byte start "+c.qualified_name,H.textPin(w.full_source_utf8.slice(0,c.source_start_utf16)).bytes===c.source_start_byte);
   if(c.source_end_byte!==undefined)ok(tag+" byte end "+c.qualified_name,H.textPin(w.full_source_utf8.slice(0,c.source_end_utf16)).bytes===c.source_end_byte);
   ok(tag+" public visibility "+c.qualified_name,!c.private);
   const short=c.qualified_name.split(".").at(-1).replace(/[.*+?^${}()|[\]\\]/g,"\\$&");
   ok(tag+" named header "+c.qualified_name,new RegExp("\\b(?:def|theorem|abbrev|structure|inductive)\\s+(?:[A-Za-z0-9_.]+\\.)?"+short+"(?=[\\s{(:]|$)").test(c.full_header));
   if(tag==="project"){
    const q=c.current_qualification,idx=q.path[1];same("project current authority "+c.qualified_name,q.authority,authority);
    ok("project module locator "+c.qualified_name,q.path[0]==="providers"&&Number.isInteger(idx)&&idx>=0&&P[idx]?.module===c.module);
    if(idx>=0&&P[idx])same("project exact current source "+c.qualified_name,P[idx].source,c.source);
   }
  }
 }
 const cl=I.closure;ok("31 module closure",cl.nodes.length===31);ok("30 qualified parents",cl.nodes.filter(x=>x.status==="QUALIFIED_CURRENT162").length===30);
 const own=cl.nodes.find(x=>x.module===ns);same("closure own source",own.source,sp);ok("closure own source full",own.full_source_utf8===S);
 for(const n of cl.nodes){
  same("closure source "+n.module,H.textPin(n.full_source_utf8),n.source);
  same("closure exact imports "+n.module,[...n.full_source_utf8.matchAll(/^import ([^\r\n]+)$/gm)].map(m=>m[1]),n.imports);
  if(n.module===ns)continue;
  const q=n.qualification,idx=q.path[1];
  same("closure current authority "+n.module,q.authority,authority);
  ok("closure module array locator "+n.module,q.path[0]==="providers"&&Number.isInteger(idx)&&idx>=0&&P[idx]?.module===n.module);
  if(idx>=0&&P[idx]){same("closure complete native scope "+n.module,q.complete_original_scope,P[idx]);same("closure object "+n.module,n.object,P[idx].object);same("closure qualified source "+n.module,n.source,P[idx].source);}
 }
 const idx=new Map(cl.topological_order.map((m,i)=>[m,i]));
 for(const e of cl.edges)ok("dependency edge "+e.from+" -> "+e.to,idx.has(e.from)&&idx.has(e.to)&&idx.get(e.to)<idx.get(e.from));
 same("own direct imports",own.imports,["P196.OriginalMotifCarryBudget","P196.OriginalMotifWidthBudget"]);
 for(const r of I.reuse.rows){const donor=I.reuse.whole_donor_sources.find(x=>x.module===r.donor_module),d=I.declarations.declarations.find(x=>x.name===r.name),ds=r.donor_complete_declaration;
  same("reuse own exact "+r.name,d,r.own_complete_declaration);
  ok("reuse donor extent "+r.name,donor.full_source_utf8.slice(ds.source_start_utf16,ds.source_end_utf16)===ds.full_declaration);
  const body=x=>x.slice(x.indexOf(":="));ok("literal donor body "+r.name,body(ds.full_declaration)===body(d.full_declaration));
  ok("donor not import "+r.name,!own.imports.includes(r.donor_module));
 }
 for(const inv of [I.stdInverse,I.sequenceInverse]){
  same("inverse before full",H.textPin(inv.before.full_source_utf8),inv.before.source);
  same("inverse after full",H.textPin(inv.after.full_source_utf8),inv.after.source);
  let text=inv.before.full_source_utf8;for(const r of inv.regions){ok("inverse exact region",text.slice(r.sequential_before_utf16,r.sequential_before_utf16+r.before.length)===r.before);text=text.slice(0,r.sequential_before_utf16)+r.after+text.slice(r.sequential_before_utf16+r.before.length);}ok("whole forward inverse",text===inv.after.full_source_utf8);
  ok("whole restoration",inv.inverse.restore_full_source_utf8===inv.before.full_source_utf8);
  same("inverse driver unchanged",inv.driver_unchanged,dp);
 }
 same("current source follows last inverse",I.sequenceInverse.after.source,sp);
 same("addition source",I.addition.after.source,sp);ok("addition complete source",I.addition.after.full_source_utf8===S);
 same("addition driver",I.addition.after.driver,dp);ok("addition complete driver",I.addition.after.full_driver_utf8===D);
 same("current authority qualification",I.qualification.current_authority,cl.current_authority);
 const findings=checks.filter(x=>!x.ok);return{schema:"P196_EIGHTEEN_FINITE_STATIC_CHECKS_V1",subject:{source:sp,driver:dp},comparisons:checks.length,findings,checks,scope:"Pure text, full declaration/type/contract/SDK/closure/provider/inverse consistency only; no Lean/native/source execution.",execution:{lean:0,native:0,source:0,provider:0,arithmetic_grid:0,refs:0}};
}
;
function reviewEighteenRoot(I,A,oldSource,current,H){
 const a=author(I,H),checks=[],eq=(name,x,y)=>checks.push({name,pass:H.equal(x,y)}),ok=(name,x)=>checks.push({name,pass:!!x});
 eq("whole source",A.subject.full_source_utf8,I.source.raw);eq("whole driver",A.subject.full_driver_utf8,I.driver.raw);eq("own declarations",A.own_declarations,I.declarations.declarations);eq("complete public types",A.public_types,I.types.types);eq("ordered audits",A.ordered_axiom_audits,I.types.ordered_axiom_audits);eq("original contracts",A.direct_defining_contracts,I.contracts.contracts);
 eq("whole reviewed predecessor",I.sequenceInverse.before.full_source_utf8,oldSource.raw);eq("whole final body",I.sequenceInverse.after.full_source_utf8,I.source.raw);
 eq("five tactic regions",I.sequenceInverse.regions.length,5);
 for(const r of I.sequenceInverse.regions)ok("tactic continuation "+r.sequential_before_utf16,r.after.includes("<;>")&&!r.after.includes("split"));
 const P=new Map(JSON.parse(I.providers.raw).providers.map(p=>[p.module,p]));
 eq("30 parents plus own",I.closure.nodes.length,31);
 for(const n of I.closure.nodes){if(n.module===I.module){eq("own source pin",n.source,I.source.pin);continue;}const p=P.get(n.module);ok("qualified parent "+n.module,!!p);if(p){eq("exact parent source "+n.module,n.source,p.source);eq("exact parent object "+n.module,n.object,p.object);eq("exact parent imports "+n.module,n.imports,p.imports);}}
 ok("fresh source",!current.excluded_source_ids.includes(I.source.pin.git_blob));
 const s=I.source.raw,strip=s.slice(s.indexOf("theorem eighteen_edge_strip"),s.indexOf("private theorem path_nil_end"));
 const fields=["overflow","port","finish","outLeft","outMotif","outRight","bridge","added","leftAdded","rightAdded","added_split","start_valid","prefixPath","loop","suffix","terminal","left_layout","bridge_layout","right_layout","center_layout"];
 for(const f of fields)ok("complete strip field "+f,new RegExp("\\b"+f+"\\s*:=").test(strip));
 for(const f of fields.filter(f=>!["outLeft","prefixPath","left_layout"].includes(f)))ok("retained original field "+f,strip.includes(f+" := e."+f));
 ok("prefix alignment after rigidity",s.includes("rw [hleft, hrigid.2.1] at hout"));
 ok("original post-low excludes aliases",s.includes("change 1 = (q + s.low) / 10 at hlo"));
 ok("full return closes propagation",s.includes("change (f p).left.getLastD 0 = 18\n        rw [hreturn]"));
 ok("finite prefix descent",s.includes("induction L using Nat.strongRecOn")&&s.includes("have hz' := ih (f' 0).left.length hless"));
 ok("original overflow retained",s.includes("Classical.choose_spec (hstripped j hj)"));
 ok("qualified terminal frequency",s.includes("motif_phase_terminal_frequency C i p hp hphase x"));
 const norm=s=>s.replace(/\s+/g," ").trim();
 eq("exact unrestricted zero-overflow type",norm(I.types.types[1].complete_imported_type),norm("∀ (p : Nat) (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1))) (hreturn : f p = f 0) (hmotif : (f 0).motif = [18]), ∀ j (hj : j < p), (e j hj).overflow = 0"));
 eq("exact unrestricted positive-return type",norm(I.types.types[2].complete_imported_type),norm("∀ (p : Nat) (hp : 0 < p) (f : Nat → Frame) (e : ∀ j, j < p → MotifEdge (f j) (f (j + 1))) (hreturn : f p = f 0), (f 0).motif ≠ [18]"));
 return {schema:"P196_EIGHTEEN_ROOT_CHECKS_V1",author_comparisons:a.comparisons,independent_comparisons:checks.length,comparisons:a.comparisons+checks.length,checks,findings:[...a.findings,...checks.filter(x=>!x.pass)],native_invocations:0};
}