function verifyP53PrefixDraft(d,H,L) {
 const checks=[];function check(topic,name,ok){checks.push({topic,name,ok:!!ok});}
 const api=JSON.parse(d.api.raw),closure=JSON.parse(d.closure.raw),providers=JSON.parse(d.providers.raw),data=JSON.parse(d.data.raw);
 for(const [k,v] of Object.entries(d))check("whole-bytes",k,H.equal(H.textPin(v.raw),v.pin));
 const build=new Function(d.generator.raw+";return buildP53Boundary;")();
 const built=build(d.oldBoundary.raw,data);
 check("reproduction","exact current source",built.source===d.source.raw);
 check("reproduction","API whole source",api.subject.full_source_utf8===d.source.raw&&H.equal(api.subject.source,d.source.pin));
 check("reproduction","API whole driver",api.subject.full_driver_utf8===d.driver.raw&&H.equal(api.subject.driver,d.driver.pin));
 check("scope","uncompiled declaration",api.status==="SOURCE_ONLY_UNCOMPILED_DISTINCT_PEER_PENDING"&&api.verification.source_compiler_invocations===0&&api.verification.imported_driver_invocations===0);
 const decl=L.contractDeclarations(d.source.raw),old=L.contractDeclarations(d.oldBoundary.raw),pub=decl.filter(x=>!x.private);
 check("declarations","22 complete declarations",decl.length===22&&api.complete_declarations.length===22);
 check("declarations","six public declarations",pub.length===6&&api.public_types.length===6);
 for(let i=0;i<decl.length;i++){const a=decl[i],b=api.complete_declarations[i];check("declarations",a.name,a.full_declaration===b.full_declaration&&a.full_header===b.full_header&&a.source_start_utf16===b.source_start_utf16&&a.source_end_utf16===b.source_end_utf16&&H.equal(H.textPin(a.full_declaration),b.declaration_identity));}
 for(const a of old){const b=decl.find(x=>x.name===a.name);check("historical-reuse",a.name,!!b&&L.maskLean(a.full_declaration).trim()===L.maskLean(b.full_declaration).trim());}
 const audit=raw=>[...L.maskLean(raw).matchAll(/^#print axioms ([^\r\n]+)$/gm)].map(x=>x[1]);
 const names=pub.map(x=>api.subject.namespace+"."+x.name);
 check("public-types","source audit order",H.equal(audit(d.source.raw),names)&&H.equal(api.ordered_source_axiom_audits,names));
 check("public-types","driver audit order",H.equal(audit(d.driver.raw),names)&&H.equal(api.ordered_imported_axiom_audits,names));
 for(let i=0;i<pub.length;i++){const p=api.public_types[i],type=L.typeFromHeader(pub[i].full_header),example="example : "+type+" :=\n  @"+names[i];check("public-types",names[i],p.complete_source_type===pub[i].full_header&&p.complete_imported_type===type&&p.complete_imported_example===example&&d.driver.raw.slice(p.driver_start_utf16,p.driver_end_utf16)===example&&H.equal(H.textPin(type),p.type_identity));}
 check("scope","no proof placeholders or native oracle",!(/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(L.maskLean(d.source.raw))));
 check("scope","current original import only",H.equal([...L.maskLean(d.source.raw).matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.OriginalMotifNineReturnSigns"]));
 const byModule=new Map(closure.nodes.map(n=>[n.module,n]));
 check("imports","40 qualified and no pending parents",closure.nodes.length===40&&closure.counts.qualified_providers===40&&closure.counts.pending_parents===0&&closure.topological_order.length===41);
 const seen=new Set();
 for(const n of closure.nodes){const row=providers.providers[n.authority_row];check("imports",n.module,!!row&&row.module===n.module&&H.equal(row.source,n.source)&&H.equal(row.object,n.object)&&H.equal(row.imports,n.imports)&&H.equal(row,n.qualification.row)&&H.equal(H.textPin(n.full_source_utf8),n.source));check("import-order",n.module,n.imports.every(m=>!m.startsWith("P196.")||seen.has(m)));seen.add(n.module);}
 check("imports","root follows qualified supplier",seen.has("P196.OriginalMotifNineReturnSigns")&&H.equal(closure.own.source,d.source.pin));
 for(const c of api.direct_defining_contracts){const n=byModule.get(c.module);check("contracts",c.qualified_name,!!n&&H.equal(n.source,c.source)&&n.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);}
 const donor=L.contractDeclarations(d.donor.raw);
 for(const r of api.literal_qualified_private_reuse){const a=decl.find(x=>x.name===r.name),b=donor.find(x=>x.name===r.name);check("literal-adapters",r.name,!!a&&!!b&&a.full_declaration===b.full_declaration&&r.full_declaration===b.full_declaration&&H.equal(H.textPin(b.full_declaration),r.identity));}
 const sdk=api.standard_library.whole_added_owner;check("SDK","whole exact owner",H.equal(H.textPin(sdk.full_source_utf8),sdk.source));
 for(const c of api.standard_library.exact_added_Bool_contracts)check("SDK",c.name,sdk.full_source_utf8.slice(c.source_start_utf16,c.source_end_utf16)===c.full_declaration);
 check("P53-data","original saved 12-clock source",data.cycle.period===12&&data.cycle.length===59&&data.cycle.edges.length===12&&data.cycle.prefixes.length===13);
 const initial=h=>({overflow:h,low:0,high:h,delay:h===0?-1:1,started:false});
 const next=(s,q,b)=>({overflow:s.overflow,low:Math.floor((q+s.low)/10),high:b,delay:s.overflow===0?-1:(q+b)%10,started:true});
 const transition=(s,q,t)=>Number.isInteger(q)&&0<=q&&q<=18&&(s.started||q>0)&&Number.isInteger(t.high)&&0<=t.high&&t.high<=1&&Math.floor((q+t.high)/10)===s.high&&H.equal(t,next(s,q,t.high));
 const emit=(s,q,b)=>s.overflow===0?(q+s.low)%10+(q+b)%10:(q+s.low)%10+Math.max(0,s.delay);
 for(let j=0;j<12;j++){const e=data.cycle.edges[j],s=e.states;
   check("P53-data","phase"+j+" initial",H.equal(s[0],initial(data.calendar[j]))&&e.overflow===data.calendar[j]&&e.overflow<=1);
   check("P53-data","phase"+j+" literal rows",H.equal(e.input.slice(0,53),built.rows[j])&&H.equal(e.output.slice(0,53),built.rows[j+1]));
   check("P53-data","phase"+j+" literal states",H.equal(s.slice(1,54),built.traces[j])&&H.equal(s[53],built.cuts[j]));
   for(let i=0;i<53;i++)check("original-transitions","phase"+j+" cell"+i,transition(s[i],e.input[i],s[i+1])&&emit(s[i],e.input[i],s[i+1].high)===e.output[i]);
   check("original-loop","phase"+j,transition(s[53],9,s[53])&&emit(s[53],9,s[53].high)===9);
 }
 check("P53-data","actual prefix closure",H.equal(built.rows[0],built.rows[12]));
 check("P53-data","all13 exact lengths",built.rows.length===13&&built.rows.every(x=>x.length===53));
 check("scope","only existing projection, no cap claim",api.P53_provenance.existing_data_only===true&&api.mathematical_scope.not_asserted.includes("A complete MotifEdge or terminal right-cap cycle"));
 const failures=checks.filter(x=>!x.ok);return{schema:"P196_P53_CURRENT_PREFIX_AUTHOR_CHECKS_V1",status:failures.length?"FAIL":"ALL_STATIC_CHECKS_MATCH",subject:d.source.pin,driver:d.driver.pin,API:d.api.pin,comparisons:checks.length,mismatches:failures.length,topics:[...new Set(checks.map(x=>x.topic))],checks,failures,native_invocations:0,scope:"Exact source/data/interface checks only; not Lean qualification."};
}