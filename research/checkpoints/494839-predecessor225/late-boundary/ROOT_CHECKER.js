function reviewWrap(p,H){
 const checks=[],ck=(name,pass,detail=null)=>checks.push({name,pass:!!pass,detail}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const {source,api,cone,originals}=p;
 ck("exact new source",eq(H.pin(source),api.source));
 ck("three accepted direct imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),["P196.W20ScalarT240.PrefixPhysical","P196.W20ScalarT240.PrefixTransport","P196.W20ScalarT240.HeadDomains"]));
 ck("no proof holes or new axioms",!/\b(sorry|admit|sorryAx|native_decide)\b|^\s*axiom\s/m.test(source));
 ck("four audits",eq([...source.matchAll(/^#print axioms (\S+)$/gm)].map(x=>x[1]),["caps_phase79_partial_edge","caps_phase79_inlet","caps_next_base_head","caps_239_to_zero_partial_edge"]));
 const block=(r,whole)=>{
  const at=whole.indexOf(r.full),span=r.span;
  ck("whole declaration "+r.name,at>=0&&whole.indexOf(r.full,at+1)<0);
  ck("declaration bytes "+r.name,eq(H.pin(r.full),r.full_pin)&&eq(H.pin(r.type),r.type_pin)&&eq(H.pin(r.body),r.body_pin));
  ck("complete type body "+r.name,r.full===r.type+r.separator+r.body);
  ck("exact byte span "+r.name,at>=0&&H.utf8(whole.slice(0,at)).length===(span.start_byte??span.byte_start)&&H.utf8(whole.slice(0,at+r.full.length)).length===(span.end_byte??span.byte_end));
 };
 ck("five own declarations",api.own.length===5);
 for(const r of api.own)block(r,source);
 ck("21 complete called declarations",api.called.length===21);
 for(const r of api.called){const key=typeof r.source==="string"?r.source:r.source.git_blob;const original=originals[key];ck("called accepted source "+r.name,!!original&&H.pin(original).git_blob===key);if(original)block(r,original);}
 const sources=new Map(api.source_map.map(r=>[r.module,r]));
 for(const row of cone.original_sources){
  const entry=sources.get(row.module),actual=originals[entry.pin.git_blob];
  ck("original source identity "+row.module,eq(H.pin(actual),entry.pin)&&row.source_sha256===entry.pin.sha256);
  ck("original import header "+row.module,eq([...actual.matchAll(/^import (\S+)$/gm)].map(x=>x[1]),cone.imports[row.module]));
  const object=cone.foundation_bundle.selected.find(x=>x.module===row.module);
  ck("accepted raw object record "+row.module,!!object&&object.source_sha256===entry.pin.sha256&&object.qualification==="EXISTING_ACCEPTED191_ORIGINAL_IMPORT_ONLY"&&object.object.bytes>0&&/^[a-f0-9]{64}$/.test(object.object.sha256));
 }
 ck("exact12 originals",cone.original_sources.length===12&&cone.foundation_bundle.selected.length===12&&new Set(cone.original_sources.map(x=>x.module)).size===12);
 const subject=cone.subjects[0],visited=new Set(),active=new Set();
 const walk=m=>{if(m==="Std")return;if(active.has(m))throw Error("cycle");if(visited.has(m))return;active.add(m);if(!cone.imports[m])throw Error("missing "+m);for(const n of cone.imports[m])walk(n);active.delete(m);visited.add(m);};walk(subject.module);
 ck("minimal complete13 graph",visited.size===13&&[...visited].every(m=>m===subject.module||sources.has(m)));
 ck("source subject binding",cone.subjects.length===1&&eq(subject.source,api.source)&&eq(subject.imports,[...source.matchAll(/^import (\S+)$/gm)].map(x=>x[1])));
 ck("one new four prints scope",cone.scope.new_subjects===1&&cone.scope.original_dependencies===12&&cone.scope.total_modules===13&&cone.scope.new_axiom_commands===4);
 const main=api.own.find(x=>x.name==="caps_phase79_partial_edge"),inlet=api.own.find(x=>x.name==="caps_phase79_inlet"),head=api.own.find(x=>x.name==="caps_next_base_head"),wrap=api.own.find(x=>x.name==="caps_239_to_zero_partial_edge");
 for(const [name,r] of [["edge",main],["inlet",inlet],["head",head]]){
  ck("same actual rows "+name,r.type.includes("(hc : capsB width rows = true)")&&r.type.includes("(hb : b = 0 ∨ b = 80 ∨ b = 160)"));
  ck("actual modulo destination "+name,r.type.includes("((rows.getD ((b+80)%240) []).take k)"));
 }
 ck("true suffix scalar carry",main.type.includes("(norm ((rows.getD (b+79) []).drop k).reverse\n        (scalarCarry (b+79))).2"));
 ck("physical actual edge application",main.body.includes("edge_partial_prefix width (b+79) (rows.getD (b+79) [])")&&main.body.includes("(rows.getD ((b+79+1)%240) []) k he ht hk0 hkw"));
 ck("only legitimate index rewrite",main.body.includes("have hn : (b+79+1)%240 = (b+80)%240 := by omega"));
 ck("actual Fin2 equality",inlet.type.includes("c.val = (norm ((rows.getD (b+79) []).drop k).reverse")&&inlet.body.includes("Nat.lt_succ_of_le hh.1.1.2"));
 ck("same next head17",head.type.includes("headDigit ((rows.getD ((b+80)%240) []).take k) = 17")&&head.body.includes("caps_head_domain width rows hc ((b+80)%240)"));
 ck("explicit real239-to0",wrap.type.includes("rows.getD 239")&&wrap.type.includes("rows.getD 0")&&wrap.type.includes("scalarCarry 239")&&wrap.body.includes("caps_phase79_partial_edge width rows hc 160"));
 for(const b of [0,80,160])ck("boundary index "+b,(b+79)<240&&(b+79)%4===3&&(b+79+1)%240===(b+80)%240);
 ck("raw original gate pending",cone.qualifications.raw_identity_before_install==="MANDATORY_PENDING"&&cone.qualifications.new_source_native_status==="NOT_INVOKED");
 return{schema:"p196-late-prefix-boundary-root-source-comparison-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_PEER_NATIVE_PENDING":"FAILED_REVIEW",source:api.source,checks_total:checks.length,passed:checks.filter(x=>x.pass).length,failures:checks.filter(x=>!x.pass),checks,actions:{native:0,physical_queries:0,original_replays:0}};
}