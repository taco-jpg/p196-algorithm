function verifyFourteenthJoint(files,reuseRows,apiBodies,expectedBodies,H){
  const checks=[],ck=(name,passed)=>checks.push({name,passed:!!passed});
  const js=p=>JSON.parse(files[p]),fp=x=>H.fingerprint(x),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const t=js("PUBLIC_TYPES.json"),s=files[t.source.file],a=files[t.audit.file];
  const p=js("reference/fourteenth_exclusion/PUBLIC_TYPES.json");
  const c=js("EXACT_SOURCE_CLOSURE.json"),i=js("INPUT_BINDINGS.json");
  const oldi=js("reference/fourteenth_exclusion/INPUT_BINDINGS.json");
  const oldc=js("reference/fourteenth_exclusion/EXACT_SOURCE_CLOSURE.json");
  const pd=js("PENDING_DEPENDENCIES.json").pending,comp=js("SOURCE_COMPOSITION.json");
  const en=t.endpoint.split(".").at(-1),sm="theorem "+en,si=s.indexOf(sm)+sm.length;
  const st=s.slice(si,s.indexOf(" := by",si)),ai=a.indexOf("\nexample")+"\nexample".length;
  const at=a.slice(ai,a.indexOf(" := by",ai));
  for(const k of ["bytes","sha256","git_blob_sha1","mode"]){
    ck("current source identity "+k,fp(s)[k]===t.source[k]);
    ck("current audit identity "+k,fp(a)[k]===t.audit[k]);
  }
  ck("exact source full type",st===t.complete_source_type);
  ck("exact literal full audit",at===t.complete_literal_audit_type);
  ck("original public telescope",t.public_telescope===p.public_telescope);
  ck("17 original binders",(t.public_telescope.match(/\([A-Za-z0-9_]+\s*:/g)||[]).length===17);
  ck("14 original premises",(t.public_telescope.match(/\(h[A-Za-z0-9_]*\s*:/g)||[]).length===14);
  ck("five original implications",t.conclusion_implications===5&&t.new_premises===0);
  const m="columnSum d L 9 = 18 →",end=x=>x.indexOf(m)+m.length;
  ck("original source arrows",st.slice(0,end(st))===p.complete_source_type.slice(0,end(p.complete_source_type)));
  ck("original audit arrows",at.slice(0,end(at))===p.complete_literal_audit_type.slice(0,end(p.complete_literal_audit_type)));
  ck("whole earlier source conclusion",st.includes(p.complete_source_type.slice(end(p.complete_source_type))));
  ck("whole earlier literal conclusion",at.includes(p.complete_literal_audit_type.slice(end(p.complete_literal_audit_type))));
  ck("current conditional exact",st.includes(t.new_conditional));
  ck("current literal conditional exact",at.includes(t.literal_new_conditional));
  ck("source forbidden escape absent",!/\b(sorry|admit|native_decide|axiom|unsafe)\b/.test(s));
  ck("no unsupported contradiction tactic",!/\bby_contra\b/.test(s));
  ck("no duplicate audit binder introduction",!a.includes("intro t ht d L"));
  ck("no example colon before binders",!a.includes("example :"));
  ck("current source prints one endpoint",(s.match(/^#print axioms /gm)||[]).length===1&&s.includes("#print axioms "+en));
  ck("current audit prints one endpoint",(a.match(/^#print axioms /gm)||[]).length===1&&a.includes("#print axioms "+t.endpoint));
  for(const line of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 1024","set_option maxHeartbeats 8000000"])ck("source option "+line,s.includes(line));
  const rows=[[17,14,9,0,2,0,1,1,0],[17,15,12,5,11,1,0,0,1],[18,16,14,10,2,1,1,1,0],[18,17,16,14,9,1,1,0,0],[18,18,17,15,11,0,0,0,1]];
  ck("five exact declared joint rows",same(t.joint_rows,rows));
  ck("no original support deletion claimed",t.original_support_tuple_exclusions===0);
  ck("three exact new conditional exclusions",same(t.new_conditional_exclusions,[{U13:17,U14:15,Q14:7},{U13:18,U14:17,Q14:7},{U13:18,U14:18,Q14:16}]));
  ck("earlier U13=17 U14!=16 retained",same(t.retained_conditional_exclusion,{U13:17,U14:16}));
  const vars=["x","u","t","r","q","a","b","c","k"];
  const terms=["columnSum d L 13","columnSum d L 14","T (columnSum d L) L 14","R (columnSum d L) L 14","Q (columnSum d L) L 14","carry (columnSum d L) (L - 15)","carry (T (columnSum d L) L) (L - 15)","carry (R (columnSum d L) L) (L - 15)","carry (Q (columnSum d L) L) (L - 14)"];
  for(let n=0;n<rows.length;n++){
    ck("declared support row "+n,s.includes("("+rows[n].map((v,j)=>vars[j]+" = "+v).join(" ∧ ")+")"));
    ck("literal support row "+n,at.includes("("+rows[n].map((v,j)=>terms[j]+" = "+v).join(" ∧\n        ")+")"));
  }
  const suffix=s.slice(s.indexOf(sm));
  ck("single selected A/P witness in endpoint",(suffix.match(/a, p, V, W, ha, hp/g)||[]).length===1);
  ck("accepted incoming endpoint selected",suffix.includes("OuterElevenTenEightFourNineEighteen.actual196_0001000_ten_eight_four_nine_eighteen"));
  ck("retained whole parent endpoint selected",suffix.includes("OuterElevenTenEightEighteenFourteenExclusion.actual196_0001000_ten_eight_eighteen_fourteen_exclusion"));
  for(const text of ["hPrior.1.1.1.1.2","hPrior.1.1.2","hPrior.1.2","hPrior.2 hUten hQnine hQten hk","actual_width_room t d L hcan hpal","ancestor_width_room V W L","actual_future_constraints t d L hcan hcU hcT hcR hg h0 h1 h2 hpal","hActualFuture.2 14","(columnSum a V) (columnSum p W) (columnSum d L) V W L"])ck("actual bridge join "+text,suffix.includes(text));
  for(const text of ["incoming_thirteen_prefix","incoming_first_fifteen_nine","incoming_second_fourteenth_data","qseven_zero_b_fifteen_impossible","third_fifteen_nine_impossible","actual_raw_first_fourteen","actual_raw_second_fourteen","joint_future_details"])ck("required exact helper "+text,s.includes("private theorem "+text));
  ck("all contradiction goals explicitly eliminated",s.includes("False.elim (hExcluded hU13 hu)")&&s.includes("False.elim (qseven_zero_b_fifteen_impossible")&&s.includes("False.elim (third_fifteen_nine_impossible"));
  ck("isolated raw first cases",s.includes("private theorem raw_first_fourteen_scalar")&&s.includes("hR : 0 = (r + c) / 10"));
  ck("isolated raw second cases",s.includes("private theorem raw_second_fourteen_scalar")&&s.includes("hR : 1 = (r + c) / 10"));
  ck("no new model interpreter",!s.includes("native_decide")&&comp.model_evaluations===0&&comp.proof_execution===0);
  ck("scope46 accepted five pending one target",c.accepted_inputs===46&&c.pending_inputs===5&&c.new_modules===1&&i.accepted_inputs===46&&i.pending_inputs===5);
  ck("graph52 88 5",c.nodes===52&&c.project_edges===88&&c.standard_edges===5);
  ck("graph key count",Object.keys(c.graph).length===52);
  ck("accepted entire records unchanged",same(i.accepted_records,oldi.accepted_records));
  ck("accepted provider maps unchanged",same(i.accepted_provider_maps,oldi.accepted_provider_maps));
  ck("accepted source map unchanged",same(c.accepted_source_bindings,oldc.accepted_source_bindings));
  ck("accepted46 count",Object.keys(c.accepted_source_bindings).length===46&&reuseRows.length===46);
  for(const [name,imports]of Object.entries(oldc.graph))ck("unchanged previous import graph "+name,same(imports,c.graph[name]));
  ck("sole current direct import",same(c.graph[t.module],[p.module])&&same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[p.module]));
  const seen=new Set();function dfs(m){if(seen.has(m))return;seen.add(m);for(const n of c.graph[m]||[])if(Object.hasOwn(c.graph,n))dfs(n);}dfs(t.module);
  ck("exact52 reachable",seen.size===52&&same([...seen].sort(),c.reachable_nodes));
  let project=0,std=0;for(const[from,imports]of Object.entries(c.graph))for(const to of imports){
    const kind=Object.hasOwn(c.graph,to)?"project":"standard";
    if(kind==="project")project++;else std++;
    ck("edge "+from+" -> "+to,c.edges.some(e=>e.from===from&&e.to===to&&e.kind===kind));
  }
  ck("recomputed edge counts",project===88&&std===5&&c.edges.length===93);
  ck("five pending rows",pd.length===5&&same(pd,i.pending_dependencies)&&same(pd,c.pending_source_bindings));
  for(const dep of pd){
    ck("no pending object "+dep.module,dep.object===null&&dep.native_receipt===null&&dep.admission===null);
    for(const kind of ["source","audit"]){
      ck("pending body available "+dep.module+" "+kind,typeof files[dep[kind].file]==="string");
      if(typeof files[dep[kind].file]==="string")for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("pending identity "+dep.module+" "+kind+" "+k,fp(files[dep[kind].file])[k]===dep[kind][k]);
    }
    ck("actual pending source output "+dep.module,same(files[dep.source.file].match(/^#print axioms .+$/gm)||[],dep.compile_print_axioms));
    ck("actual pending audit output "+dep.module,same(files[dep.audit.file].match(/^#print axioms .+$/gm)||[],dep.audit_print_axioms));
    if(dep.independent_source_review){
      const rr=dep.independent_source_review,b=files[rr.file];
      for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("genuine dependency review "+dep.module+" "+k,fp(b)[k]===rr[k]);
      const r=JSON.parse(b);ck("dependency review is source only "+dep.module,r.status==="PASS_UNCOMPILED");
    }else ck("unreviewed Fourteen marked pending",dep.module===p.module&&dep.status==="SOURCE_ONLY_UNCOMPILED_INDEPENDENT_REVIEW_PENDING");
  }
  ck("current selected ZeroTail635a",pd[0].candidate==="635a98cc7b08e84f38dfd44d6eb1113252e01fa0");
  ck("genuine selected ZeroTaild613",pd[0].independent_source_review.commit==="d61326eeeebfc5ec8096f73d2da4f1c04c0e0a19");
  ck("historical failed log retained",files["reference/zero_tail/ORIGINAL_COMPILE.log"].includes("type mismatch"));
  ck("original failed source retained",fp(files["reference/zero_tail/ORIGINAL_FAILED_SOURCE.lean.txt"]).sha256==="5d814fa1a45a61d9fda8863368063d7c4f72ea807389173b2236a36b9e23a7a8");
  ck("new selected False elimination source retained",files["reference/zero_tail/Source.lean.txt"].includes("exact False.elim (not_compatible_fourteen_seventeen hbad)"));
  ck("accepted QFive genuine authority",fp(files["authority/QFIVESIX_ROOT_ACCEPTANCE.json"]).sha256==="77c2d76cc3f08204700a4194a11da43d26aa7f0aa61ea7ceafbf4783e43e9fab");
  const dr=js("DECLARATION_BINDINGS.json").declarations;
  const matches=[...s.matchAll(/^(private )?(theorem|def|abbrev|structure)\s+([A-Za-z0-9_']+)/gm)];
  ck("77 exact declarations",matches.length===77&&dr.length===77);
  ck("unique declaration names",new Set(matches.map(m=>m[3])).size===77);
  for(const r of dr){
    const m=matches.find(m=>m[3]===r.name);ck("declared name "+r.name,!!m);if(!m)continue;
    const ix=matches.indexOf(m),next=matches[ix+1]?.index??s.length,ax=s.indexOf("\n#print axioms",m.index),e=ax>=0&&ax<next?ax:next,b=s.slice(m.index,e),h=b.slice(0,b.indexOf(":="));
    ck("exact header "+r.name,h===r.header);
    ck("header digest "+r.name,fp(h).sha256===r.header_identity.sha256);
    ck("body digest "+r.name,fp(b).sha256===r.body_identity.sha256);
    ck("UTF8 offset "+r.name,H.utf8(s.slice(0,m.index)).length===r.utf8_byte_offset);
  }
  ck("29 exact copied spans",comp.private_exact_copies.length===29);
  for(const r of comp.private_exact_copies){
    const b=files[r.provider.file];const pos=s.indexOf(r.name),src=H.utf8(s),pb=H.utf8(b);
    const textCurrent=src.slice(r.current_utf8_offset,r.current_utf8_offset+r.current.bytes);
    const textPrior=pb.slice(r.provider.utf8_offset,r.provider.utf8_offset+r.provider.bytes);
    ck("exact copied bytes "+r.name,same(textCurrent,textPrior));
    ck("copy size "+r.name,textCurrent.length===r.current.bytes&&r.current.bytes===r.provider.bytes);
    ck("copy digest equality "+r.name,r.current.sha256===r.provider.sha256&&r.current.git_blob_sha1===r.provider.git_blob_sha1);
    ck("copy declaration exists "+r.name,pos>=0);
  }
  ck("three explicit ancestor adaptations",comp.adaptations.length===3);
  for(const r of comp.adaptations){
    let f=r.before;for(const[x,y]of r.substitutions)f=f.split(x).join(y);
    let b=r.after;for(const[x,y]of [...r.substitutions].reverse())b=b.split(y).join(x);
    ck("adaptation forward "+r.name,f===r.after&&s.includes(f));
    ck("adaptation inverse "+r.name,b===r.before&&files[r.provider_file].includes(b));
    ck("adaptation original hash "+r.name,fp(b).sha256===r.before_identity.sha256);
    ck("adaptation current hash "+r.name,fp(f).sha256===r.after_identity.sha256);
  }
  const ap=js("API_BINDINGS.json").bindings;
  ck("19 exact API bindings",ap.length===19);
  for(const r of ap){
    const b=apiBodies[r.provider_file]??files[r.provider_file];
    ck("API whole body present "+r.name,typeof b==="string");if(typeof b!=="string")continue;
    ck("API whole digest "+r.name,fp(b).sha256===r.provider.sha256);
    ck("API complete header "+r.name,b.slice(r.character_offset,r.character_offset+r.header.length)===r.header);
    ck("API UTF8 offset "+r.name,H.utf8(b.slice(0,r.character_offset)).length===r.utf8_byte_offset);
    ck("API header digest "+r.name,fp(r.header).sha256===r.header_identity.sha256);
    ck("API header names exact "+r.name,new RegExp("^(?:private )?(?:theorem|def) "+r.name+"\\b").test(r.header));
  }
  for(const r of reuseRows){
    ck("reused source mode "+r.path,r.mode==="100644");
    ck("reused source recorded identity "+r.path,typeof r.sha256==="string"&&r.sha256.length===64&&r.git_blob_sha1.length===40&&r.bytes>0);
    ck("reused whole-body authority "+r.path,!!r.reuse.commit&&!!r.reuse.path&&!!r.reuse.previous_full_readback);
  }
  for(const r of expectedBodies){
    ck("complete current DATA body "+r.path,typeof files[r.path]==="string");if(typeof files[r.path]!=="string")continue;
    const got=fp(files[r.path]);for(const k of ["bytes","sha256","git_blob_sha1","mode"])ck("DATA body "+r.path+" "+k,got[k]===r[k]);
  }
  return{schema:1,status:checks.every(x=>x.passed)?"PASS_AUTHOR_DATA_ONLY_UNCOMPILED":"FAIL_AUTHOR_DATA",check_count:checks.length,passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed),checks,limitations:["This checks source strings, exact bytes, headers, closure and provenance only.","No Lean elaboration, kernel check, native stage, model evaluation, provider acquisition or ref operation was performed.","These author checks are not an independent source approval or native acceptance."]};
}
