function checkPhase13Fifth(I,H){
 const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const test=(name,ok)=>{checks.push({name,pass:!!ok});if(!ok)throw Error(name)};
 const texts={};
 for(const r of I.api.whole_sources){
  texts[r.path]=r.source_text;test("whole identity "+r.module,same(H.pin(r.source_text),r.pin));
  if(r.status==="ACCEPTED_SUPPLIER_REUSE_ONLY"){
   const a=I.scope.installed.find(x=>x.module===r.module);
   test("accepted supplier "+r.module,!!a);
   test("accepted source SHA "+r.module,(a?.source?.sha256??a?.source_sha256)===r.pin.sha256);
  }
 }
 for(const kind of ["own","anonymous_instances","called"])for(const r of I.api[kind]){
  const name=r.name??r.label,t=texts[r.source_file];
  test(kind+" source exists "+name,typeof t==="string");
  test(kind+" source identity "+name,same(H.pin(t),r.source));
  test(kind+" complete span "+name,same(H.utf8(t).slice(r.span.byte_start,r.span.byte_end),H.utf8(r.full)));
  for(const f of ["full","type","body"])test(kind+" "+f+" identity "+name,same(H.pin(r[f]),r[f+"_pin"]));
  test(kind+" assembly "+name,r.type+r.separator+r.body===r.full);
 }
 const src=I.api.whole_sources.at(-1).source_text;
 const own=Object.fromEntries(I.api.own.map(x=>[x.name,x]));
 test("12 named declarations",I.api.own.length===12);
 test("three complete anonymous instances",I.api.anonymous_instances.length===3);
 test("instance boundary Profile",!own.Profile.full.includes("private instance"));
 test("instance boundary Gate",!own.Gate.full.includes("private noncomputable instance"));
 test("only accepted LowFourth import",same(src.match(/^import .+$/gm),["import P196.W20ScalarT240.Terminal17LowFourthAlgebra"]));
 for(const [row,phase,prior,args,depth] of [[14,13,"[8,6,6,8,v.val]","a",5],[15,14,"(row14 v a)","b",5],[16,15,"(row15 v a b)","c",5],[17,16,"(row16 v a b c)","d",4]])
  test("exact row"+row,own["row"+row].body.trim()==="(step "+phase+" "+prior+" "+args+".val).take "+depth);
 test("k absent from row constructors",[14,15,16,17].every(n=>!/\bk\b/.test(own["row"+n].full)));
 test("gate13 same source coefficient and bit",own.Gate.full.includes("(v.val+a.val)/10=k.val →"));
 test("gate15 same row and cut",own.Gate.full.includes("((row15 v a b).getD 4 0+c.val)/10=1 →"));
 test("same FourthCover k row17 e",own.Gate.full.includes("Terminal17LowFourth.FourthCover k.val ((row17 v a b c d).getD 3 0) e.val →"));
 test("all five bits distinct in result",own.Gate.full.includes("Profile k.val v.val a.val b.val c.val d.val e.val"));
 test("certificate exact three gate order",own.certificate.body.includes("gate0 v a b c d e gate13 gate15 cover17")&&own.certificate.body.includes("gate1 v a b c d e gate13 gate15 cover17"));
 test("two closed kernel finite proofs",own.gate0.type.includes("∀ v : Fin 19, ∀ a b c d e : Fin 2")&&own.gate1.type.includes("∀ v : Fin 19, ∀ a b c d e : Fin 2")&&own.gate0.body.includes("decide +kernel")&&own.gate1.body.includes("decide +kernel"));
 test("noncomputable annotation limited to private Gate instance",I.api.anonymous_instances.filter(x=>x.noncomputable).length===1&&I.api.anonymous_instances.find(x=>x.noncomputable).label==="decidable_Gate");
 test("explicit16-arm instance constructor",I.api.anonymous_instances.find(x=>x.label==="decidable_Profile").body.match(/@instDecidableOr/g).length===15);
 test("data original identity",same(H.pin(I.result_text),I.projection.result));
 test("program original identity",same(H.pin(I.program_text),I.projection.program));
 test("source projection identity",same(I.projection.source,H.pin(src)));
 test("saved1216 input assignments",I.result.evaluated===1216);
 test("saved80 retained outputs",I.result.survivor_count===80&&I.result.survivors.length===80);
 test("source16 literal branches",I.projection.branches.length===16);
 const canon=s=>JSON.stringify([s.k,s.fifth13,s.suffixes13to17,[13,14,15,16,17].map(t=>s.rows[t])]);
 const saved=I.result.survivors.map(canon).sort(),projected=[];
 for(const [i,p] of I.projection.branches.entries()){
  test("literal branch "+i,own.Profile.body.includes(p.lean_clause.trim()));
  const sets=p.independent_bit_values;
  for(const b of sets[0])for(const c of sets[1])for(const d of sets[2])for(const e of sets[3])
   projected.push(canon({k:p.k,fifth13:p.v,suffixes13to17:[p.a,b,c,d,e],rows:p.rows}));
  test("source literal widths "+i,p.rows[13].length===5&&p.rows[14].length===5&&p.rows[15].length===5&&p.rows[16].length===5&&p.rows[17].length===4);
 }
 test("saved literal projection exact80",same(saved,projected.sort()));
 test("no duplicate saved assignments",new Set(saved).size===80);
 const cover=[...new Set(I.result.survivors.map(s=>JSON.stringify([s.k,s.fifth13,s.suffixes13to17[0]])))].map(JSON.parse).sort((a,b)=>a[0]-b[0]||a[1]-b[1]||a[2]-b[2]);
 test("exact12 cover triples",same(cover,I.projection.cover)&&same(cover,I.result.cover_k_v_H13cut5)&&cover.length===12);
 for(const [k,v,a] of cover)test("cover literal "+k+"/"+v+"/"+a,own.FifthCover.body.includes("(v="+v+" ∧ a="+a+")"));
 test("cover profile proof16 cases",own.profile_cover.body.split("rcases profile with ")[1].split(" <;>")[0].split(" | ").length===16);
 test("no dead-end gate",!src.includes("MovingColumn")&&!src.includes("ea0f")&&!/\b(?:moving_no_low_dead_end|caps_phase15_81161114_excluded)\b/.test(src));
 const mods=new Set(I.scope.installed.map(r=>r.module));
 test("eight distinct accepted suppliers",mods.size===8&&I.scope.installed.length===8);
 for(const r of I.api.whole_sources)for(const m of r.source_text.matchAll(/^import (.+)$/gm))
  test("closed import "+r.module+" "+m[1],m[1]==="Std"||mods.has(m[1]));
 test("scope1/8/9/2",same(I.scope.scope,{new:1,accepted:8,total:9,prints:2}));
 test("exact source subject",same(I.scope.subjects[0].source,H.pin(src)));
 test("exact selectors",same(I.scope.subjects[0].prints,I.api.prints.map(x=>x.selector)));
 test("no forbidden proof placeholder",!/^(?:axiom|opaque)\s|\b(?:sorry|admit|native_decide)\b/m.test(src));
 test("no author native/query/replay",I.scope.author_native_invocations===0&&I.scope.accepted_source_replays===0&&I.scope.original_endpoint_requests===0&&I.projection.new_queries===0&&I.projection.physical_evaluations===0);
 return{schema:"phase13-low-fifth-source-saved-record-comparison-v1",status:"PASS",pass:checks.length,fail:0,checks,qualification:"Full static source, interface and saved-result projection; no step/physical evaluation, query replay or native invocation."};
}
