function check(I) {
  "use strict";
  const H=new Function(I.hash_helper.body)();
  const checks=[];
  function need(ok,label,detail) { checks.push({label,pass:!!ok,...(detail===undefined?{}:{detail})}); }
  function eq(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function pin(p){return {bytes:p.bytes,sha256:p.sha256,git_blob:p.git_blob||p.blob};}
  function whole(r,label){need(eq(H.pin(r.body),pin(r.pin)),label);}
  function imports(s){return [...s.matchAll(/^import\s+([^\n]+)$/gm)].flatMap(x=>x[1].trim().split(/\s+/));}
  function prints(s){return [...s.matchAll(/^#print axioms\s+([^\n]+)$/gm)].map(x=>x[1].trim());}
  function proofHeader(s,n){const key="theorem "+n, start=s.indexOf(key),end=s.indexOf(" := by",start); return start<0||end<0?null:s.slice(start+key.length,end);}
  function getDecl(s,n){const m=new RegExp("^(?:(?:private|protected|noncomputable)\\s+)?(?:theorem|def|abbrev)\\s+"+n+"\\b","m").exec(s);if(!m)return null;const tail=s.slice(m.index),e=/\n(?:(?:private|protected|noncomputable)\s+)?(?:theorem|def|abbrev|lemma|macro|end|#print)\b/.exec(tail.slice(1));return e?tail.slice(0,e.index+1):tail;}
  whole(I.hash_helper,"hash helper exact");
  for(const[k,r]of Object.entries(I.selected))whole(r,"selected body "+k);
  whole(I.original_c72_plan,"old124 source plan exact");
  whole(I.original_base140,"base140 original authority exact");
  for(const[k,r]of Object.entries(I.original_cp162))whole(r,"original CP162 "+k+" exact");
  const S=I.selected.source.body,F=I.selected.full.body,M=I.selected.imported.body;
  const C=JSON.parse(I.selected.contracts.body),P=JSON.parse(I.selected.plan.body),A=JSON.parse(I.selected.authority.body),AP=JSON.parse(I.selected.APIs.body).apis;
  const O=JSON.parse(I.original_c72_plan.body),B=JSON.parse(I.original_base140.body),CP=JSON.parse(I.original_cp162.sixteen_plan.body),CC=JSON.parse(I.original_cp162.sixteen_config.body);
  const target=P.targets[0],ns=C.module.slice(5);
  need(C.status==="SOURCE_ONLY_UNCOMPILED"&&P.status===C.status,"new source-only status");
  need(eq(C.source,I.selected.source.pin)&&eq(C.full_audit,I.selected.full.pin)&&eq(C.imported_audit,I.selected.imported.pin),"contract pins");
  need(eq(imports(S),target.imports),"literal selected source imports");
  need(eq(imports(F),[C.module])&&eq(imports(M),[C.module]),"both audit imports");
  need(eq(prints(S).map(x=>ns+"."+x),C.source_queries),"short source prints normalize inside exact namespace");
  need(eq(prints(F),C.source_queries)&&eq(prints(M),C.source_queries),"full and imported query order");
  need(eq(C.stage_query_counts,[2,0,2,2])&&eq(target.stage_query_counts,[2,0,2,2]),"four-stage future query counts");
  need((S.match(/^namespace /gm)||[]).length===1&&S.includes("namespace "+ns+"\n")&&S.includes("end "+ns),"one exact source namespace");
  need(C.declarations.length===2&&C.predicate_bodies===0&&C.definition_endpoints.length===0,"full2 no predicate");
  for(const d of C.declarations){
    need(proofHeader(S,d.name)===d.literal_type,"literal public declaration "+d.name);
    need(F.includes("example"+d.literal_type+" := by\n  exact _root_."+d.endpoint+" "+d.arguments.join(" ")+"\n"),"full-type audit application "+d.name);
    need(eq(d.arguments,["t","n","d","room","can","head"]),"six public arguments "+d.name);
    need(!/\bfifth\b|\bht\b|100\s*[≤<]|105\s*[≤<]/.test(d.literal_type),"no extra fifth or late-clock premise "+d.name);
  }
  need(C.declarations[0].literal_type.includes("(room : 5≤n)")&&C.declarations[0].literal_type.includes("[16,7,9,11]"),"intermediate width5 and exact head");
  need(C.declarations[1].literal_type.includes("(room : 6≤n)")&&C.declarations[1].literal_type.includes("[15,9,15,3]"),"main width6 and exact four-head");
  need(!/\b(sorry|admit|native_decide|by_contra)\b/.test(S),"no untrusted proof or unsupported bare tactic");
  need(!/^\s*(?:axiom|opaque)\b/m.test(S),"no new axiom or opaque placeholder");
  need(S.includes("set_option autoImplicit false")&&S.includes("set_option Elab.async false"),"explicit source options");
  for(const[m,r]of Object.entries(O.providers)){
    need(eq(P.providers[m],r),"literal inherited row "+m);
    need(eq(P.graph[m],O.graph[m]),"literal inherited imports "+m);
  }
  need(eq(P.pending_providers,[O.targets[0]]),"c72 complete original target moved literally to pending");
  need(P.pending_providers[0].object===null&&P.pending_providers[0].status==="SOURCE_ONLY_UNCOMPILED","c72 no object or acceptance invented");
  for(const[m,r]of Object.entries(A.original_base140_rows)){
    need(eq(r,B.providers[m]),"whole original base140 row "+m);
    need(eq(P.providers[m].source,r.source)&&eq(P.providers[m].object,r.object)&&eq(P.providers[m].imports,r.imports),"base140 projection "+m);
    need(eq(P.providers[m].authority.pin,I.original_base140.pin),"base140 immutable authority "+m);
    const e=r.evidence,st=e.actions||e.stages;
    need(st.length===3&&e.same_object===true,"original three stages and same object "+m);
    for(let j=0;j<st.length;j++){const q=st[j].original_action||st[j].action||st[j];need(q.exit_code===0&&q.wall_timeout!==true,"original stage success "+m+" "+j);}
    need((e.fourth_gate_imputed??e.full_type_gate_imputed)===false&&e.canonical_adoption_imputed===false,"original limited scope "+m);
  }
  const originalIndexes=[JSON.parse(I.original_cp162.eight_index.body),JSON.parse(I.original_cp162.sixteen_index.body)];
  for(let j=0;j<A.cp162_records.length;j++){
    const r=A.cp162_records[j],N=r.original_result,pr=P.providers[r.module],idx=originalIndexes[j].find(x=>x.module===r.module);
    need(eq(r.original_row,idx),"whole original CP162 index row "+r.module);
    need(eq(H.pin(r.source_body),pin(N.target.source))&&eq(pin(pr.source),pin(N.target.source)),"CP162 source join "+r.module);
    need(eq(pin(pr.object),pin(N.object))&&eq(pin(idx.object),pin(N.object)),"CP162 object join "+r.module);
    need(eq(N.target.imports,pr.imports)&&eq(idx.imports,pr.imports),"CP162 imports join "+r.module);
    need(eq(H.pin(JSON.stringify(N,null,2)+"\n"),r.original_result_pin),"whole original CP162 result serialization "+r.module);
    need(N.status==="PASSED"&&N.same_object_unchanged===true&&N.input_files_unchanged===true&&N.terminal_identity_errors.length===0,"CP162 original result success "+r.module);
    need(N.provider_compilations===0&&N.provider_replays===0&&N.proof_invocations===3,"CP162 original stage scope "+r.module);
    need(eq(N.stages.map(s=>s.name),["strict-build","official-replay","imported-audit"]),"CP162 only original three gates "+r.module);
    need(pr.authority.original_stage_count===3&&pr.authority.canonical_adoption===false&&pr.authority.fourth_gate_imputed===false,"CP162 no fourth gate or registry promotion "+r.module);
    need(eq(pin(pr.transport.opaque),pin(idx.opaque))&&pr.transport.codec===idx.codec&&pr.transport.metadata_only&&pr.transport.acquired===false,"original carrier metadata only "+r.module);
    for(let k=0;k<N.stages.length;k++){
      const st=N.stages[k],lg=r.original_stage_logs[k];
      need(st.exit_code===0&&st.status==="passed"&&st.wall_timeout===false,"CP162 original action "+r.module+" "+st.name);
      need(eq(st,lg.original_descriptor)&&eq(H.pin(lg.body),pin(st.log_pin)),"CP162 original whole log "+r.module+" "+st.name);
      need(st.limits.address_space_bytes===8589934592&&st.limits.cpu_seconds===1200&&st.limits.wall_seconds===1210&&st.limits.threads===1,"CP162 original limits "+r.module+" "+st.name);
      if(k!==1){const found=[...lg.body.matchAll(/'([^']+)' depends on axioms:\s*\[([\s\S]*?)\]/g)].map(x=>({name:x[1],axioms:x[2].split(",").map(y=>y.trim()).filter(Boolean)}));
        need(eq(found.map(x=>x.name),N.target.endpoints),"original query names "+r.module+" "+st.name);
        need(found.every(x=>eq(x.axioms,["propext","Classical.choice","Quot.sound"])),"original allowed axioms "+r.module+" "+st.name);
      }
    }
  }
  const actualParents=[];
  for(const[path,p]of Object.entries(CP.input_files)){
    const mark="/parents/sources/",pos=path.indexOf(mark);if(pos<0||!path.endsWith(".lean"))continue;
    const rel=path.slice(pos+mark.length,-5),module=rel.replaceAll("/",".");
    const objectPath=path.slice(0,pos)+"/parents/lib/"+rel+".olean",op=CP.input_files[objectPath],r=P.providers[module];
    need(!!op&&!!r&&eq(pin(p),pin(r.source))&&eq(pin(op),pin(r.object)),"original used source/object pair "+module);
    const original=CC.parents.find(x=>x.module===module);
    need(!!original&&eq(pin(original.source),pin(p))&&eq(pin(original.object),pin(op))&&eq(original.imports,r.imports),"original configured parent join "+module);
    actualParents.push(module);
  }
  need(actualParents.length===126,"actual CP162 used parent count126");
  need(actualParents.filter(m=>O.providers[m]).length===119&&actualParents.filter(m=>!O.providers[m]).length===7,"original119 overlap and7 extra pairs");
  const rows={...P.providers,...Object.fromEntries(P.pending_providers.map(r=>[r.module,r])),...Object.fromEntries(P.targets.map(r=>[r.module,r]))},standards=new Set(P.standard_roots);
  const visited=new Set(),gray=new Set(),order=[];
  function visit(m){if(standards.has(m))return;if(visited.has(m))return;if(gray.has(m)||!rows[m])throw Error("dependency cycle or missing module "+m);gray.add(m);for(const i of P.graph[m])visit(i);gray.delete(m);visited.add(m);order.push(m);}
  visit(target.module);
  need(eq(order,P.topological_order),"exact topological order");
  need(eq(order,P.minimal_target_closures[target.module]),"exact minimal target closure");
  need(Object.keys(P.providers).length===132&&P.pending_providers.length===1&&P.targets.length===1,"132 original providers plus c72 and target");
  need(visited.size===134&&P.node_count===134&&P.reachable_node_count===134,"134 nodes all reachable");
  let edges=0;
  for(const[m,r]of Object.entries(rows)){
    need(eq(P.graph[m],r.imports),"row graph import join "+m);
    edges+=r.imports.filter(x=>!standards.has(x)).length;
  }
  need(edges===206&&P.project_import_edges===206,"206 project edges");
  for(const[m,r]of Object.entries(I.consulted_source_bodies)){
    whole(r,"complete consulted source "+m);
    need(eq(pin(rows[m].source),r.pin),"consulted source selected row "+m);
    need(eq(imports(r.body),rows[m].imports),"complete source import header "+m);
  }
  need(AP.length===30,"30 complete consulted API declarations");
  for(const a of AP){
    const r=I.consulted_source_bodies[a.module],d=getDecl(r.body,a.name);
    need(d===a.body&&eq(H.pin(d),a.body_pin),"whole defining API "+a.module+"."+a.name);
    need(eq(r.pin,a.source)&&a.declared_private===d.startsWith("private "),"exact defining source/private status "+a.name);
  }
  const aliases={Core:["P196.Direct196Overflow.BFifteenZeroNineGrowingCuts","Direct196Overflow.BFifteenZeroNineGrowingCuts"],Ten:["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn"],Eight:["P196.Actual196EightTwoObstruction","Actual196TwoFourteenOuterOneZero"],Sixteen:["P196.Actual196SixteenSevenTwoObstruction","Actual196TwoFourteenOuterOneZero"]};
  const bt=String.fromCharCode(96);
  for(const[k,[m,n]]of Object.entries(aliases)){
    need(S.includes('macro "reuseG15Three'+k+'["')&&S.includes("let supplier := "+bt+m)&&S.includes("let space := "+bt+n),"exact private macro owner "+k);
  }
  let calls=0;for(const m of S.matchAll(/reuseG15Three(Core|Ten|Eight|Sixteen)\[([A-Za-z0-9_]+)\]/g)){
    const a=AP.find(x=>x.module===aliases[m[1]][0]&&x.name===m[2]);
    need(!!a&&a.declared_private,"exact private API call "+(++calls)+" "+m[1]+"."+m[2]);
  }
  need(S.includes("wordPrefix q 3=[7,9,17]")&&S.includes("wordPrefix q 4=[7,14,17,1]")&&S.includes("rcases choices with ⟨q1,_far3⟩ | ⟨q1,far3⟩"),"original159 neutral choices retained until actual exclusion");
  need(S.includes("wordPrefix q 4=[8,3,9,15]")&&S.includes("wordPrefix q 4=[8,3,14,15]"),"1679 neutral choices both handled");
  need(S.includes("wordPrefix q 3=[4,1,9]")&&S.includes("wordPrefix q 3=[4,1,14]"),"839 neutral choices both handled");
  need(S.includes("ng_zero_zero_zero")&&S.includes("ng_zero_zero_eighteen"),"zero/eighteen boundary cells use exact APIs");
  need(S.includes("actual_one_zero_nine_six_impossible (t-1) K e")&&S.includes("actual_two_zero_eighteen_thirteen_impossible (t-1) K e"),"same actual terminal chain");
  need(S.includes("rcases (show a=0 ∨ a=1 by omega)")&&S.includes("rcases (show b=0 ∨ b=1 by omega)")&&S.includes("rcases (show c=0 ∨ c=1 by omega)"),"growing third-cell bit split explicit");
  need(S.includes("let q := columnSum e K")&&S.includes("have same : K+1=n := by simpa [nextWidth,one] using next"),"actual growing width uses explicit let-bound carry");
  need(C.native_actions===0&&P.native_actions===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0,"no new native/provider/object action");
  need(I.qualifications.no_inverse_enumeration===true&&I.dedup_record.reused_local_evidence.rerun===false,"no repeated local inverse enumeration");
  need(A.qualification.canonical_1053_unchanged&&A.qualification.no_fourth_gate_imputed,"historical authority remains separate");
  return {schema:"p196-g15-nine-three-executed-author-checks-v1",status:checks.every(c=>c.pass)?"PASS_STATIC_SOURCE_METADATA_CHECKS_NATIVE_NOT_RUN":"FAIL_STATIC_SOURCE_METADATA_CHECKS",passed:checks.filter(c=>c.pass).length,failed:checks.filter(c=>!c.pass).length,checks,counts:{providers:132,pending:1,target:1,nodes:134,project_edges:206,consulted_source_bodies:Object.keys(I.consulted_source_bodies).length,complete_apis:AP.length,private_alias_calls:calls},qualifications:{lean_kernel_executed:false,native_actions:0,provider_replays:0,raw_object_acquisitions:0,local_inverse_enumerations:0}};
}
