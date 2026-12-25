function reviewFourthPhysicalRepair(x,U,G) {
  const checks=[],same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const pin=s=>{const b=U.utf8encode(s);return {bytes:b.length,sha256:U.sha256(b),git_blob:G(b)};};
  const check=(name,ok,detail=null)=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
  const s=x.source,o=x.original,a=x.audit;
  check("entire revised source13503 exact declared identity",same(pin(s),{bytes:13503,sha256:"c31f14a898ba6be0a0941eeef92e3c257e7538b60c8d98fd51bd7ffd89c50598",git_blob:"003827b10e1866d9d751694934555272caddbe99"}));
  check("entire original source12362 exact immutable identity",same(pin(o),{bytes:12362,sha256:"89232dea329d945fd58ee1845a8299a265361b256781742f715fe630c26dc706",git_blob:"81b0d8c20e552818dc3d87355b365f2edfe1377d"}));
  check("entire unchanged audit1407 exact immutable identity",same(pin(a),{bytes:1407,sha256:"9e63de605178b6be075852c5093974a70da3d7ca05c526cc1f17b24baa6afed5",git_blob:"c97a0d85f35191214fe8e24a1782482da076e39a"}));
  check("exactly six bounded author patches supplied",x.patches.length===6&&same(x.patches.map(p=>p.id),["P1","P2","P3","P4","P5","P6"]));
  let f=o;
  for(const p of x.patches){check("sequential forward literal "+p.id,f.slice(p.offset_before,p.offset_before+p.before.length)===p.before);f=f.slice(0,p.offset_before)+p.after+f.slice(p.offset_before+p.before.length);}
  check("whole source forward reconstruction",f===s);
  let b=s;
  for(const p of [...x.patches].reverse()){check("sequential inverse literal "+p.id,b.slice(p.offset_before,p.offset_before+p.after.length)===p.after);b=b.slice(0,p.offset_before)+p.before+b.slice(p.offset_before+p.after.length);}
  check("whole source inverse reconstruction",b===o);
  const declarations=z=>[...z.matchAll(/^(private )?(def|theorem)\s+([A-Za-z_][A-Za-z_0-9]*)/gm)].map((m,i,ms)=>({private:!!m[1],kind:m[2],name:m[3],start:m.index,body:z.slice(m.index,i+1<ms.length?ms[i+1].index:z.indexOf("#print axioms",m.index))}));
  const ds=declarations(s),od=declarations(o);
  check("one original public endpoint only",same(ds.filter(d=>!d.private).map(d=>d.name),["nine_step_fourth_column_support"]));
  check("only three private abstractions added",same(ds.filter(d=>!od.some(e=>e.name===d.name)).map(d=>d.name),["LowQuad","quad_low","candidate_of_rows"]));
  const strip=z=>z.replace(/\n\/--[\s\S]*?-\/\s*$/,"").trimEnd();
  for(const name of ["quad","high_cut","nongrowth_at","growth_at","iter_width_ge","encode9","encode9_spec","checked_prefix"]){
    const old=strip(od.find(d=>d.name===name).body),now=strip(ds.find(d=>d.name===name).body);
    check("unchanged complete existing helper: "+name,old===now,pin(now));
  }
  const oldStep=strip(od.find(d=>d.name==="physical_step").body),newStep=strip(ds.find(d=>d.name==="physical_step").body);
  check("physical_step changes only two explicit reflexivity closes",oldStep.replaceAll("    rw [e0, e1, e2, e3]","    rw [e0, e1, e2, e3]\n    rfl")===newStep);
  check("two actual reflexivity closes",newStep.split("\n    rfl").length===3);
  const decl="theorem nine_step_fourth_column_support\n",getType=z=>{const i=z.indexOf(decl)+decl.length;return z.slice(i,z.indexOf(" := by",i));};
  const type=getType(s),oldtype=getType(o),ei=a.indexOf("example\n")+8,auditType=a.slice(ei,a.indexOf(" :=",ei));
  check("complete original public binder type unchanged",type===oldtype);
  check("complete809-byte framed type retained",pin("\n"+type).bytes===809);
  check("complete source and imported audit types byte equal",type===auditType);
  check("exact audit argument order",a.includes("    s L ha hL hclock hheads hthird hterminal\n"));
  check("one expanded imported example",([...a.matchAll(/^example\b/gm)]).length===1);
  const endpoint="P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical.nine_step_fourth_column_support";
  check("source fully qualified axiom query retained",same([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint]));
  check("audit fully qualified check and axiom query retained",same([...a.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[endpoint])&&a.includes("#check "+endpoint));
  check("source direct import order unchanged",same([...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]),[...o.matchAll(/^import (.+)$/gm)].map(m=>m[1])));
  check("audit imports exactly the reviewed physical module",same([...a.matchAll(/^import (.+)$/gm)].map(m=>m[1]),["P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnPhysical"]));
  check("all options unchanged",same([...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[1]),[...o.matchAll(/^set_option (.+)$/gm)].map(m=>m[1])));
  check("existing four-million heartbeat limit retained",s.includes("set_option maxHeartbeats 4000000\n"));
  check("no added axiom/admit/sorry/native_decide/unsafe declaration",!/\b(?:sorry|admit|native_decide|unsafe)\b|^axiom\s/m.test(s));
  const ql=ds.find(d=>d.name==="quad_low").body,cand=ds.find(d=>d.name==="candidate_of_rows").body;
  check("terminal helper is independent of iterated-word unfolding",!ql.includes("iterPairs")&&ql.includes("(hW : 4 ≤ W)")&&ql.includes("(ht : ∀ i, i < W → q i ≤ 9)"));
  for(let i=0;i<4;i++)check("terminal helper actual column bound "+i,ql.includes("ht "+i+" (Nat.lt_of_lt_of_le (by decide : "+i+" < 4) hW)"));
  check("symbolic candidate helper has no actual iterPairs or boundary term",!cand.includes("iterPairs")&&!cand.includes("encode9")&&!cand.includes("boundary"));
  check("symbolic candidate helper preserves actual output time6",cand.includes("candidate x code = some (row 6).d"));
  const clocks=[0,1,0,1,0,0,1,0,0];
  for(let k=0;k<9;k++){
    check("candidate symbolic edge "+k,cand.includes("have he"+k+" : step (row "+k+") "+clocks[k]+" (cut code "+k+") =")&&cand.includes("some (row "+(k+1)+") := hstep ⟨"+k+", by decide⟩"));
  }
  const triples=[[14,8,18],[5,13,17],[11,7,16],[2,9,14],[5,9,9],[11,9,9]];
  for(let k=1;k<=6;k++)check("unchanged candidate prefix row "+k,cand.includes("(hp"+k+" : withPrefix (row "+k+") "+triples[k-1].join(" ")+" = some (row "+k+"))"));
  check("candidate helper retains complete terminal conjunction",cand.includes("have ht9' : (row 9).a ≤ 9 ∧ (row 9).b ≤ 9 ∧\n      (row 9).c ≤ 9 ∧ (row 9).d ≤ 9 := ht9"));
  check("candidate helper closes only accepted definition and original equations",cand.includes("  unfold candidate\n  rw [← hrow0]\n")&&cand.includes("Option.bind,\n    if_pos ht9']"));
  check("one actual shared row function is retained",s.includes("let row : Nat → Quad := fun k => quad (iterPairs s L k).2"));
  check("one actual shared high-cut stream is retained",s.includes("let boundary : Nat → Nat := fun k =>\n    carry (iterPairs s L k).2 ((iterPairs s L k).1 - 4)"));
  check("all physical transitions retain actual clock and cut equalities",s.includes("rw [← hclock k, hcuts k]")&&s.includes("(cut (encode9 boundary) k.val) = some (row (k.val + 1))"));
  check("terminal helper receives same exact ninth row and width",s.includes("have ht9 := quad_low (iterPairs s L 9).2 (iterPairs s L 9).1\n    (hw 9) hterminal"));
  check("symbolic candidate is specialized to same actual initial coefficient and cuts",s.includes("have hcand := candidate_of_rows row (s 3) (encode9 boundary)\n    hrow0 hstep hp1 hp2 hp3 hp4 hp5 hp6 ht9"));
  check("final projection transport is restricted to local row/quad notation",s.includes("dsimp only [row, quad] at hcand"));
  check("original accepted scalar support endpoint is used once",([...s.matchAll(/\bexact candidate_support\b/g)]).length===1);
  check("original scalar support arguments remain exact",s.includes("exact candidate_support ⟨s 3, hx⟩ ⟨encode9 boundary, hcode⟩\n    ((iterPairs s L 6).2 3) hcand"));
  check("original alignment arguments remain exact",s.includes("six_step_third_alignment\n      s L ha hL hclock6 hheads hthird"));
  const graph=[...x.classifierDefinitions.matchAll(/let q(\d+) ← step q(\d+) ([01]) \(cut code (\d+)\)/g)].map(m=>m.slice(1).map(Number));
  check("cached accepted candidate has exactly nine sequential clocked transitions",same(graph,clocks.map((g,k)=>[k+1,k,g,k])));
  check("cached accepted candidate uses original seed and returned time6 coordinate",x.classifierDefinitions.includes("let q0 : Quad := ⟨7, 4, 9, x⟩")&&x.classifierDefinitions.includes("some q6.d"));
  check("cached accepted step validates total carry before emission",x.classifierDefinitions.includes("if h0 = g then\n    if g = 0 then"));
  check("cached accepted candidate tests all four terminal columns",x.classifierDefinitions.includes("if q9.a ≤ 9 ∧ q9.b ≤ 9 ∧ q9.c ≤ 9 ∧ q9.d ≤ 9 then"));
  check("candidate is logically unfoldable noncomputable definition",x.classifierDefinitions.includes("noncomputable def candidate"));
  return {schema:"p196-fourth-physical-symbolic-repair-independent-static-checks-v1",status:"PASS_SOURCE_CHECKS_NATIVE_PENDING",checks_passed:checks.length,checks_failed:0,checks,public_type:"\n"+type,public_type_pin:pin("\n"+type),source:pin(s),audit:pin(a),original:pin(o),native_calls:0,payload_calls:0,Git_reads_during_shared_rate_limit:0};
}
