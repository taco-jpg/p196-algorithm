function tenPlusFourEvidence(){
 const rows=[],failures=[];
 for(const u of[0,1])for(let x=0;x<=18;x++)for(const b of[0,1])for(const c of[0,1])for(const t of[0,1]){
  if(c!==Math.floor((x+t)/10)||10+4*u!==(x+b)%10+(5+9*b+c)%10)continue;
  const row=[u,x,b,c,t,Math.floor((x+b)/10)];rows.push(row);
  if(x!==5+4*u+9*c||(u===1&&(b>c||t>c))||Math.floor((x+b)/10)!==c)failures.push(row);
 }
 return {scope:"Only the new fourth paired-cell scalar; no profile graph or orbit census.",rows,by_u:[rows.filter(r=>r[0]===0).length,rows.filter(r=>r[0]===1).length],failures,native_acceptance:false};
}
function checkTenPlusFour(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,API=JSON.parse(I.api_file),T=JSON.parse(I.type_extension_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),expanded=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("whole source pin",same(H(S),I.source_pin)&&H(S).bytes===18442);
 add("whole imported audit pin",same(H(A),I.audit_pin)&&H(A).bytes===6321);
 add("three full public endpoints",same(ps.map(d=>d.name),I.names)&&ps.length===3);
 add("three complete source and audit types",same(raw,expanded)&&same(raw,I.raw_types)&&same(raw.map(r=>H(r).bytes),[1307,1377,2355]));
 for(let i=0;i<3;i++){
  const args=[...raw[i].slice(0,raw[i].indexOf(" :\n")).matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("all eleven explicit callers "+i,same(args,I.callers[i])&&args.length===11&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 for(const k of["raw_public_types","raw_expanded_types"])add(k,same(Object.values(API[k]),raw));
 for(const k of["full_public_types","full_expanded_types"])add(k,same(Object.values(API[k]),raw.map(r=>r.trim())));
 add("complete API endpoint and caller counts",API.full_type_count===3&&API.full_endpoint_count===3&&API.explicit_imported_types===3&&same(Object.values(API.explicit_argument_counts),[11,11,11]));
 add("all five exact direct imports",same(S.match(/^import .+$/gm),I.dependencies.direct_imports.map(d=>"import "+d.module)));
 add("no holes or unchecked mechanisms",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|norm_num|unsafe|implemented_by|run_tac)\b/.test(s)));
 const donor=decls(I.helper_source);
 for(const n of I.dependencies.literal_donor.names){
  const d=ds.find(d=>d.name===n),o=donor.find(d=>d.name===n);add("literal donor "+n,!!d&&!!o&&I.helper_source.slice(o.start,o.start+d.full.length)===d.full);
 }
 add("whole eleven-declaration donor",I.dependencies.literal_donor.names.length===11&&same(H(I.helper_source),I.dependencies.literal_donor.hash));
 add("whole accepted Foundation",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole accepted PrefixObstruction",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 const endpoints=[
  [I.parent_source,I.parent_audit,JSON.parse(I.parent_api),"actual196_two_eleven_nine_one_or_eight_incoming",I.dependencies.direct_imports[2]],
  [I.bound_source,I.bound_audit,JSON.parse(I.bound_api),"actual196_ten_thirteen_five_fourth_le_eight",I.dependencies.direct_imports[3]],
  [I.root_source,I.root_audit,JSON.parse(I.root_genuine),"actual196_ten_thirteen_fourteen_impossible",I.dependencies.direct_imports[4]]
 ];
 for(const[ss,aa,api,name,D]of endpoints){
  const d=decls(ss).find(d=>d.name===name),r=d.full.slice(("theorem "+name).length,d.full.indexOf(":="));
  add("whole direct source and audit "+name,same(H(ss),D.source)&&same(H(aa),D.audit));
  add("complete consumed interface "+name,r===D.complete_consumed_raw_type&&same(H(r),D.raw_type)&&aa.includes(r)&&api.raw_public_types[D.consumed_endpoint]===r);
 }
 const RG=JSON.parse(I.root_genuine),B=I.dependencies.direct_imports[4];
 add("Root cut genuine authority remains pending-native",same(H(I.root_genuine),B.genuine_report)&&RG.status==="SOURCE_API_PASS_NATIVE_PENDING"&&RG.source_origin_commit===B.source_core&&RG.native_acceptance===false);
 add("Task20 and new bound not misclassified as compiled",I.dependencies.direct_imports[2].native_acceptance===false&&I.dependencies.direct_imports[3].native_acceptance===false);
 const TC=I.dependencies.transitive_sources.task19_corrected,ZC=I.dependencies.transitive_sources.zero_arm_bound,TG=JSON.parse(I.task19_genuine),ZG=JSON.parse(I.zero_bound_genuine);
 add("whole corrected Task19 transitive source",same(H(I.task19_corrected_source),TC.source)&&same(H(I.task19_corrected_audit),TC.audit)&&TG.source_origin===TC.source_core&&TG.reviewed_commit===TC.source_core&&TG.native_acceptance===false);
 add("whole terminal-bound transitive source",same(H(I.zero_bound_source),ZC.source)&&same(H(I.zero_bound_audit),ZC.audit)&&ZG.source_origin_commit===ZC.source_core&&ZG.native_acceptance===false);
 const prof=ds.find(d=>d.name==="incoming_one_five_nine_ten_plus_four_profile"),old=donor.find(d=>d.name==="incoming_one_five_nine_profile");
 add("literal incoming first-three proof",prof.full.slice(prof.full.indexOf(":= by")+5,prof.full.indexOf("  have hback3"))===old.full.slice(old.full.indexOf(":= by")+5,old.full.indexOf("  have hback3")));
 add("new fourth scalar retains high quotient and remainder",S.includes("(_ht : c = (x+t)/10)")&&S.includes("(_he : 10+4*u = (x+b)%10 + (5+9*b+c)%10)"));
 add("u1 low-carry wrap uses its guard",S.includes("have hbc := (hselect hu1).1")&&S.includes("have hlow : (x+b)/10 = c"));
 add("physical profile keeps both four-bit sides",prof.full.includes("[0,1,a,b,c]")&&prof.full.includes("[1,a,b,c,t]")&&prof.full.includes("(u = 1 → b ≤ c ∧ t ≤ c)"));
 add("all physical fourth equations retained",prof.full.includes("c = (5+4*u+9*c+t)/10")&&prof.full.includes("c = (5+4*u+9*c+b)/10")&&prof.full.includes("10+4*u = (5+4*u+9*c+b)%10+(5+9*b+c)%10"));
 add("actual generic uses SAME immediately preceding row",ps[0].full.includes("actual_predecessor k W d hkpos hcanon hW")&&raw[0].includes("Canonical (orbit 196 (k-1)) p (W-1)")&&raw[0].includes("(k-1) < k"));
 add("actual generic width from growth and original nextWidth",ps[0].full.includes("have hplus : L+1 = W")&&ps[0].full.includes("have hLW : L = W-1")&&ps[0].full.includes("hcanP,ha,hg,hnext,hjoin,hpre,hlow,hhigh,hhquot,hlquot,hem"));
 add("generic entire pointwise join to target retained",raw[0].includes("∀ i : Nat, i < W →")&&raw[0].includes("nextColumns (columnSum p (W-1)) (W-1) i = columnSum d W i"));
 const F=T.generic_to_selected.frames,back=raw[1].replace(F.after,F.before).replace(F.input_width_after,F.input_width_before);
 add("full selected type inverse",back===raw[0]&&T.generic_to_selected.original===raw[0]&&T.generic_to_selected.extended===raw[1]);
 add("selection states its width condition",raw[1].includes("(hW : 6 ≤ W)")&&ps[1].full.includes("have hPW : 5 ≤ W-1 := by omega"));
 add("Root cut applied to SAME actual p",ps[1].full.includes("ZeroArmHighSecondChainObstruction.actual196_ten_thirteen_fourteen_impossible\n        (k-1) (W-1) p hcanP hPW hp0 hp1thirteen (by omega)"));
 add("new bound applied to SAME actual p",ps[1].full.includes("TenThirteenFiveFourthBound.actual196_ten_thirteen_five_fourth_le_eight\n      (k-1) (W-1) p hcanP hPW hp0 hp1thirteen hp2five"));
 add("high-second selector retains both u alternatives",raw[1].includes("(a = 1 → u = 0 ∧ b = 0 ∧ c = 0)")&&raw[1].includes("(u = 1 → a = 0)")&&!raw[1].includes("u = 0 ∧ b = 0 ∧ c = 0 ∧\n      Canonical"));
 add("selection returns every original witness field",ps[1].full.includes("hcanP,haP,hg,hnext,hjoin,hpre,hlow,hhigh,hhquot,hlquot,hem"));
 const E=T.parent_to_two_step,oldParent=endpoints[0][4].complete_consumed_raw_type;
 add("exact whole1115-byte parent recovered",E.original===oldParent&&E.parent_raw_type===oldParent&&raw[2].endsWith(E.append)&&raw[2].slice(0,-E.append.length)+" "===oldParent&&H(oldParent).bytes===1115);
 add("exact1240-byte complete extension",E.extended===raw[2]&&E.expanded_raw_type===raw[2]&&H(raw[2]).bytes-H(oldParent).bytes===1240);
 let instantiated=raw[1].slice(raw[1].indexOf("    (k-1) < k")).trimEnd().replace(/\bp\b/g,"q").replace(/\bd\b/g,"p").replace(/\bk\b/g,"(k-1)").split("\n").map(l=>"    "+l).join("\n");
 add("complete selected conclusion attached without projection",E.append===" ∧\n"+instantiated+" ");
 add("two actual canonical clocks kept distinct",raw[2].includes("Canonical (orbit 196 (k-1)) p W")&&raw[2].includes("Canonical (orbit 196 ((k-1)-1)) q (W-1)")&&raw[2].includes("((k-1)-1) < (k-1)"));
 add("second join targets SAME first p",raw[2].includes("nextColumns (columnSum q (W-1)) (W-1) i = columnSum p W i"));
 add("first parent fields returned literally",ps[2].full.includes("hW6,hk,hstrictP,p,hcanP,haP,hngP,hnextP,hjoinP,hpreP,hlowP,hhighP,\n    hpLowQuot,hpHighQuot,hpEmission"));
 add("selected theorem consumes SAME first p",ps[2].full.includes("(k-1) W u p hcanP hW6 hu hp0 hp1 hp2 hp3"));
 add("second witness all ports and equations returned",ps[2].full.includes("hboundary,hhighSecond,huOne,hcanQ,haQ,hgQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,\n    hhquotQ,hlquotQ,hemQ"));
 const X=tenPlusFourEvidence();
 add("complete new scalar evidence",same(X,I.scalar_evidence)&&X.failures.length===0&&X.rows.length===13);
 add("both u branches survive",same(X.by_u,[8,5]));
 add("u0 does not inherit u1 b guard",X.rows.some(r=>same(r,[0,5,1,0,0,0])));
 add("u0 does not inherit u1 t guard",X.rows.some(r=>same(r,[0,5,0,0,1,0])));
 add("u1 source9 boundary retained",X.rows.some(r=>same(r,[1,9,0,0,0,0])));
 add("u0 source14 and u1 source18 retained",X.rows.some(r=>r[0]===0&&r[1]===14)&&X.rows.some(r=>r[0]===1&&r[1]===18));
 add("native and global qualifications explicit",I.native_acceptance===false&&API.native_acceptance===false&&I.full_B_exclusion===false&&I.orbit_occurrence_claim===false);
 return {schema:"p196-author-source-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,native_acceptance:false,lean_execution:false,new_graph_census_executions:0};
}
