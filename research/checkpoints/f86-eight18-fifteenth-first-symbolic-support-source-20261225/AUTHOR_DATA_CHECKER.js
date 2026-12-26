function verifyFifteenthFirst(files,reuseRows,apiBodies,expectedBodies,H){
  const checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed});
  const hashCache=new Map(); const js=p=>JSON.parse(files[p]),fp=s=>{if(!hashCache.has(s))hashCache.set(s,H.fingerprint(s));return hashCache.get(s);},same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const t=js("PUBLIC_TYPES.json"),p=js("reference/fourteenth_joint/PUBLIC_TYPES.json");
  const s=files[t.source.file],a=files[t.audit.file];
  const c=js("EXACT_SOURCE_CLOSURE.json"),oldc=js("reference/fourteenth_joint/EXACT_SOURCE_CLOSURE.json");
  const i=js("INPUT_BINDINGS.json"),oldi=js("reference/fourteenth_joint/INPUT_BINDINGS.json");
  const pd=js("PENDING_DEPENDENCIES.json").pending,comp=js("SOURCE_COMPOSITION.json");
  const endpoint=t.endpoint.split(".").at(-1),mark="theorem "+endpoint,si=s.indexOf(mark)+mark.length;
  const st=s.slice(si,s.indexOf(" := by",si)),ai=a.indexOf("\nexample")+"\nexample".length,at=a.slice(ai,a.indexOf(" := by",ai));
  for(const k of ["bytes","sha256","git_blob_sha1","mode"]){
    ck("current source identity "+k,fp(s)[k]===t.source[k]);
    ck("current audit identity "+k,fp(a)[k]===t.audit[k]);
  }
  ck("complete current source type",st===t.complete_source_type);
  ck("complete literal audit type",at===t.complete_literal_audit_type);
  ck("original telescope unchanged",t.public_telescope===p.public_telescope);
  ck("original17 binders",(t.public_telescope.match(/\([A-Za-z0-9_]+\s*:/g)||[]).length===17);
  ck("original14 premises",(t.public_telescope.match(/\(h[A-Za-z0-9_]*\s*:/g)||[]).length===14);
  ck("five implications unchanged",t.conclusion_implications===5&&t.new_premises===0);
  const marker="columnSum d L 9 = 18 →\n",cut=x=>x.indexOf(marker)+marker.length;
  ck("unchanged original source arrows",st.slice(0,cut(st))===p.complete_source_type.slice(0,cut(p.complete_source_type)));
  ck("unchanged original audit arrows",at.slice(0,cut(at))===p.complete_literal_audit_type.slice(0,cut(p.complete_literal_audit_type)));
  ck("whole previous source conclusion retained",st.includes(p.complete_source_type.slice(cut(p.complete_source_type))));
  ck("whole previous literal conclusion retained",at.includes(p.complete_literal_audit_type.slice(cut(p.complete_literal_audit_type))));
  ck("same new conditional in both types",st.includes(t.new_conditional)&&at.includes(t.new_conditional));
  ck("no original support tuple deletion",t.original_support_tuple_exclusions===0);
  ck("exact new raw support values",same(t.conditional_raw_U15_values,[6,7,8]));
  ck("exact new conditional exclusions",same(t.new_conditional_exclusions,[6,7]));
  const state={U15:8,T15:17,R15:15,Q15:11,cU16:0,cT16:0,cR16:1,cQ15:1,B15:4,C15:9,cB16:1,cC16:0};
  ck("exact forced state",same(t.forced_state,state));
  const rows=[[6,14,10,0,1,1,0,0],[7,15,11,2,0,0,0,0],[8,17,15,11,0,0,1,1]],vars=["u","t","r","q","a","b","c","k"];
  rows.forEach((row,n)=>ck("declared raw scalar row "+n,s.includes("("+row.map((v,j)=>vars[j]+" = "+v).join(" ∧ ")+")")));
  ck("no proof escape",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
  ck("no unsupported contradiction tactic",!/\bby_contra\b/.test(s));
  ck("audit has declared binders without intro",a.includes("example\n    (t : Nat)")&&!a.includes("intro t ht d L"));
  ck("source endpoint axiom print",(s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms "+t.endpoint));
  ck("audit endpoint axiom print",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+t.endpoint));
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck("source option "+line,s.includes(line));
  const suffix=s.slice(s.indexOf(mark));
  ck("one actual A/P witness",(suffix.match(/a, p, V, W, ha, hp/g)||[]).length===1);
  for(const text of ["hPrior.1.1.1.1.1.2","hPrior.1.1.1.2","hPrior.1.1.2","hPrior.2 hUten hQnine hQten hk","actual_width_room t d L hcan hpal","ancestor_width_room V W L","hActualFuture.2 15","incoming_thirteen_prefix (columnSum a V) (columnSum p W) (columnSum d L) V W L","incoming_first_fifteen_eight (columnSum a V) (columnSum p W) (columnSum d L) V W","hGrowA hGrowP hAP hPU","hU13 hU14 hU15cases"])ck("actual same-history join "+text,suffix.includes(text));
  for(const name of ["future_fifteen_scalar","q_after_two_low_zero","raw_first_fifteen_scalar","fourteen_after_seven","a14_after_seven_cases","a14_five_fourteen_delay_bounds","incoming_fifteen_eight_scalar","incoming_first_fifteen_eight","actual_future_fifteen","actual_q_fifteen","actual_raw_first_fifteen"])ck("required proof helper "+name,s.includes("private theorem "+name));
  ck("finite-width future bounds used",suffix.includes("actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal"));
  ck("range-only scalar input",s.includes("(hp : 4 ≤ p) (hp' : p ≤ 15)")&&s.includes("(hcut : b = (p + c) / 10)"));
  ck("no external model execution",comp.model_execution===0&&comp.native_execution===0);
  ck("scope46 six one",c.accepted_inputs===46&&c.pending_inputs===6&&c.new_modules===1&&i.accepted_inputs===46&&i.pending_inputs===6);
  ck("graph53 89 5",c.nodes===53&&c.project_edges===89&&c.standard_edges===5&&Object.keys(c.graph).length===53);
  ck("whole accepted records unchanged",same(i.accepted_records,oldi.accepted_records));
  ck("whole provider maps unchanged",same(i.accepted_provider_maps,oldi.accepted_provider_maps));
  ck("whole accepted source map unchanged",same(c.accepted_source_bindings,oldc.accepted_source_bindings));
  ck("46 exact accepted records",i.accepted_records.length===46&&Object.keys(c.accepted_source_bindings).length===46&&reuseRows.length===46);
  for(const [name,imports]of Object.entries(oldc.graph))ck("unchanged inherited imports "+name,same(imports,c.graph[name]));
  ck("one direct parent import",same(c.graph[t.module],[p.module])&&same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[p.module]));
  const seen=new Set();function dfs(m){if(seen.has(m))return;seen.add(m);for(const n of c.graph[m]||[])if(Object.hasOwn(c.graph,n))dfs(n);}dfs(t.module);
  ck("all53 reachable",seen.size===53&&same([...seen].sort(),c.reachable_nodes));
  let project=0,std=0;for(const[from,imports]of Object.entries(c.graph))for(const to of imports){
    const kind=Object.hasOwn(c.graph,to)?"project":"standard";if(kind==="project")project++;else std++;
    ck("actual edge "+from+" -> "+to,c.edges.some(e=>e.from===from&&e.to===to&&e.kind===kind));
  }
  ck("recomputed89 project5 standard",project===89&&std===5&&c.edges.length===94);
  ck("six exact pending records",pd.length===6&&same(pd,i.pending_dependencies)&&same(pd,c.pending_source_bindings));
  for(const dep of pd){
    ck("pending not admitted "+dep.module,dep.object===null&&dep.native_receipt===null&&dep.admission===null);
    for(const kind of ["source","audit"]){const b=files[dep[kind].file];ck("complete dependency "+dep.module+" "+kind,typeof b==="string");if(typeof b==="string")for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("dependency identity "+dep.module+" "+kind+" "+k,fp(b)[k]===dep[kind][k]);}
    ck("actual source stdout "+dep.module,same(files[dep.source.file].match(/^#print axioms .+$/gm)||[],dep.compile_print_axioms));
    ck("actual audit stdout "+dep.module,same(files[dep.audit.file].match(/^#print axioms .+$/gm)||[],dep.audit_print_axioms));
    if(dep.independent_source_review){const rr=dep.independent_source_review,b=files[rr.file];for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("genuine review identity "+dep.module+" "+k,fp(b)[k]===rr[k]);ck("review remains source only "+dep.module,JSON.parse(b).status==="PASS_UNCOMPILED");}
    else ck("direct parent review honestly pending",dep.module===p.module&&dep.status==="SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  }
  ck("selected ZeroTail635a",pd[0].candidate==="635a98cc7b08e84f38dfd44d6eb1113252e01fa0");
  ck("selected genuine ZeroTaild613",pd[0].independent_source_review.commit==="d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19");
  ck("later Fourteen approval separately bound",pd[4].independent_source_review.commit==="d145e540704fd38ca8ec6e13fe9fe57fafef4151");
  ck("later direct parent approval separately bound",pd[5].independent_source_review.commit==="8bcacab6fa5a32bb31fe3334016a700b1cba7b9d");
  ck("historical parent pending label retained",JSON.parse(files["reference/fourteenth_joint/PENDING_DEPENDENCIES.json"]).pending[4].independent_source_review===null);
  ck("failed source retained",fp(files["reference/zero_tail/ORIGINAL_FAILED_SOURCE.lean.txt"]).sha256==="5d814fa1a45a61d9fda8863368063d7c4f72ea807389173b2236a36b9e23a7a8");
  ck("failed original log retained",files["reference/zero_tail/ORIGINAL_COMPILE.log"].includes("type mismatch"));
  ck("repaired explicit False elimination retained",files["reference/zero_tail/Source.lean.txt"].includes("exact False.elim (not_compatible_fourteen_seventeen hbad)"));
  ck("genuine QFive acceptance",fp(files["authority/QFIVESIX_ROOT_ACCEPTANCE.json"]).sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab");
  const ds=js("DECLARATION_BINDINGS.json").declarations,ms=[...s.matchAll(/^(?:private )?(?:theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];
  ck("53 exact current declarations",ds.length===53&&ms.length===53&&new Set(ms.map(m=>m[1])).size===53);
  for(let n=0;n<ms.length;n++){
    const m=ms[n],r=ds[n],end=n+1<ms.length?ms[n+1].index:s.indexOf("\nend "+t.module,m.index),body=s.slice(m.index,end),header=body.slice(0,body.indexOf(":="));
    ck("declaration name "+r.name,r.name===m[1]);ck("declaration character offset "+r.name,r.character_offset===m.index);ck("declaration byte offset "+r.name,r.utf8_offset===H.utf8(s.slice(0,m.index)).length);ck("header text "+r.name,r.header===header);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"]){ck("declaration body "+r.name+" "+k,fp(body)[k]===r.body_identity[k]);ck("declaration header "+r.name+" "+k,fp(header)[k]===r.header_identity[k]);}
  }
  ck("33 exact private copies",comp.private_exact_copies.length===33);
  for(const r of comp.private_exact_copies){
    const body=r.exact_body,origin=files[r.provider.file];ck("copied body current "+r.name,s.includes(body));ck("copied body original "+r.name,origin.includes(body));
    ck("copied current offset "+r.name,H.utf8(s.slice(0,s.indexOf(body))).length===r.current_utf8_offset);
    ck("copied original offset "+r.name,H.utf8(origin.slice(0,origin.indexOf(body))).length===r.provider.utf8_offset);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("copied identity "+r.name+" "+k,fp(body)[k]===r.current[k]&&r.current[k]===r.provider[k]);
  }
  ck("one explicit ancestor adaptation",comp.explicit_adaptations.length===1);
  for(const r of comp.explicit_adaptations){let forward=r.original,inverse=r.current;for(const[a,b]of r.substitutions)forward=forward.split(a).join(b);for(const[a,b]of [...r.substitutions].reverse())inverse=inverse.split(b).join(a);ck("ancestor forward "+r.name,forward===r.current);ck("ancestor inverse "+r.name,inverse===r.original);ck("ancestor source "+r.name,s.includes(r.current)&&files[r.provider_file].includes(r.original));}
  const apis=js("API_BINDINGS.json").bindings;ck("20 exact API bindings",apis.length===20);
  for(const r of apis){const body=apiBodies[r.provider_file]||files[r.provider_file];ck("API body available "+r.name,typeof body==="string");if(typeof body!=="string")continue;
    ck("API exact header "+r.name,body.slice(r.character_offset,r.character_offset+r.header.length)===r.header);
    ck("API named header "+r.name,new RegExp("^(?:private )?(?:theorem|def|abbrev)\\s+"+r.name+"(?:\\s|\\()").test(r.header));
    ck("API UTF8 offset "+r.name,H.utf8(body.slice(0,r.character_offset)).length===r.utf8_byte_offset);
    for(const k of ["bytes","sha256","git_blob_sha1","mode"]){ck("API provider identity "+r.name+" "+k,fp(body)[k]===r.provider[k]);ck("API header identity "+r.name+" "+k,fp(r.header)[k]===r.header_identity[k]);}
  }
  for(const r of reuseRows){const mod=r.path.slice("reference/accepted_sources/".length).slice(0,-5).split("/").join("."),b=c.accepted_source_bindings[mod];ck("reused accepted module "+mod,!!b);if(b)for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("reused accepted identity "+mod+" "+k,r[k]===b[k]);}
  for(const r of expectedBodies){const body=files[r.path];ck("complete current body "+r.path,typeof body==="string");if(typeof body==="string")for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("complete current identity "+r.path+" "+k,fp(body)[k]===r[k]);}
  ck("unique DATA predicate names",new Set(checks.map(x=>x.name)).size===checks.length);
  const failed=checks.filter(x=>!x.passed);
  return{schema:1,status:failed.length?"FAIL_AUTHOR_DATA":"PASS_AUTHOR_DATA_ONLY_UNCOMPILED",check_count:checks.length,failed_count:failed.length,checks,failed,execution:{lean:0,model:0,helper:0,controller:0,provider:0,ref:0},qualification:"String, hash, exact declaration/API/type, graph and provenance checks only. No theorem is executed or independently approved."};
}
