function tenFourFiveEvidence(oldNgRows){
 const second=[],third=[],failures=[];
 for(let x=0;x<=18;x++)for(const a of[0,1]){
  if(1===Math.floor((x+a)/10)&&4===x%10){second.push([x,a]);if(x!==14)failures.push({kind:"second",x,a});}
  for(const b of[0,1])if(a===Math.floor((x+b)/10)&&5===(x+1)%10+(14+a)%10){
   third.push([x,a,b,(x+b)%10,Math.floor((x+1)/10)]);
   if(x!==9*a||a>b||(x+b)%10>1||Math.floor((x+1)/10)!==a)failures.push({kind:"third",x,a,b});
  }
 }
 for(const[x,y,a,b]of oldNgRows)if(!(0<=x&&x<=18&&a<=1&&b<=1&&a===Math.floor(x/10)&&1===Math.floor((x+b)/10)&&y+10*(a+1)===2*x+b&&y<=17))failures.push({kind:"reused_ng",x,y,a,b});
 return {scope:"Reused prior nongrowing fourth-cell rows plus the two new isolated growing scalar equations; no profile graph or orbit census.",nongrowing_rows_reused:oldNgRows,nongrowing_max:Math.max(...oldNgRows.map(r=>r[1])),growing_second_rows:second,growing_third_rows:third,growing_reflected_max:Math.max(...third.map(r=>r[3])),failures,native_acceptance:false,new_ng_enumeration:false};
}
function checkTenFourFiveBound(I,H){
 const C=[],add=(name,pass)=>C.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),S=I.source,A=I.audit,API=JSON.parse(I.api_file),T=JSON.parse(I.type_extension_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":="))),expanded=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index)));
 add("whole source pin",same(H(S),I.source_pin)&&H(S).bytes===14570);
 add("whole audit pin",same(H(A),I.audit_pin)&&H(A).bytes===3932);
 add("three full endpoints",same(ps.map(d=>d.name),I.names)&&ps.length===3);
 add("complete source and audit types",same(raw,expanded)&&same(raw,I.raw_types)&&same(raw.map(r=>H(r).bytes),[197,212,2387]));
 for(let i=0;i<3;i++){
  const args=[...raw[i].slice(0,raw[i].indexOf(" :\n")).matchAll(/\(([^():]+)\s*:/g)].flatMap(m=>m[1].trim().split(/\s+/));
  add("complete ordered caller "+i,same(args,I.callers[i])&&args.length===[7,8,11][i]&&A.includes("exact "+I.module+"."+I.names[i]+" "+args.join(" ")));
 }
 for(const k of["raw_public_types","raw_expanded_types"])add(k,same(Object.values(API[k]),raw));
 for(const k of["full_public_types","full_expanded_types"])add(k,same(Object.values(API[k]),raw.map(r=>r.trim())));
 add("API endpoint and caller counts",API.full_type_count===3&&API.full_endpoint_count===3&&API.explicit_imported_types===3&&same(Object.values(API.explicit_argument_counts),[7,8,11]));
 add("exact direct imports",same(S.match(/^import .+$/gm),I.dependencies.direct_imports.map(d=>"import "+d.module)));
 add("no holes or unchecked mechanisms",![S,A].some(s=>/\b(sorry|admit|axiom|native_decide|norm_num|unsafe|implemented_by|run_tac)\b/.test(s)));
 const donor=decls(I.helper_source);
 for(const n of I.dependencies.literal_donor.names){const d=ds.find(d=>d.name===n),o=donor.find(d=>d.name===n);add("literal utility "+n,!!d&&!!o&&I.helper_source.slice(o.start,o.start+d.full.length)===d.full);}
 add("whole eleven-utility donor",I.dependencies.literal_donor.names.length===11&&same(H(I.helper_source),I.dependencies.literal_donor.hash));
 add("whole accepted Foundation",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole accepted PrefixObstruction",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 const D=I.dependencies.direct_imports[2],P=JSON.parse(I.parent_api),pd=decls(I.parent_source).find(d=>d.name==="actual196_two_eleven_nine_one_or_eight_two_step_frontier"),pr=pd.full.slice(("theorem "+pd.name).length,pd.full.indexOf(":="));
 add("whole parent source and audit",same(H(I.parent_source),D.source)&&same(H(I.parent_audit),D.audit));
 add("whole consumed2355-byte interface",pr===D.complete_consumed_raw_type&&same(H(pr),D.raw_type)&&I.parent_audit.includes(pr)&&P.raw_public_types[D.consumed_endpoint]===pr&&H(pr).bytes===2355);
 add("exact full parent inverse",T.parent_raw_type===pr&&T.expanded_raw_type===raw[2]&&raw[2].endsWith(T.append)&&raw[2].slice(0,-T.append.length)+" "===pr);
 add("only32-byte guarded extension",H(raw[2]).bytes-H(pr).bytes===32&&T.net_added_bytes===32&&T.append===" ∧\n          (u = 1 → b = c) ");
 add("complete transitive parent input locator",D.native_acceptance===false&&D.complete_transitive_input.hash.bytes===543489&&D.complete_transitive_input.hash.git_blob==="01cc2dfc7454980ac14951e1954a7a147a18789d");
 const G=JSON.parse(I.current_ancestor_review.full_report);
 add("current ancestor genuine binds exact donor",same(H(I.current_ancestor_review.full_report),I.current_ancestor_review.hash)&&G.source_origin_commit===I.dependencies.literal_donor.source_core&&G.status==="SOURCE_API_PASS_NATIVE_PENDING"&&G.native_acceptance===false);
 const ng=ds.find(d=>d.name==="ng_zero_one_output_le_seventeen"),g=ds.find(d=>d.name==="growing_ten_four_five_fourth_le_ten");
 add("nongrowing cap keeps whole NgCell",ng.full.includes("(h : NgCell x 0 1 y a b)")&&ng.full.includes("rcases h with ⟨_hx,_ha,_hb,_hl,_hh,_he⟩"));
 add("growing head and both ports retained",g.full.includes("have hp0 : p 0 = 9")&&g.full.includes("have hl1 : carry p 1 = 0")&&g.full.includes("have hh1 : carry p (L-1) = 1"));
 add("growing second high quotient retained",g.full.includes("change carry p (L-1) = (p 1+a)/10 at hback1")&&g.full.includes("rw [hh1] at hback1"));
 add("growing third correlated scalar",g.full.includes("change a = (p 2+b)/10 at hback2")&&g.full.includes("growing_ten_four_five_third_scalar (p 2) a b hx2 hab hbb hback2 he2"));
 add("growing fourth reflected bound1",g.full.includes("have hright : (9*a+b)%10 ≤ 1 := by omega")&&g.full.includes("have hmod : (p 3+a)%10 < 10"));
 add("both incoming widths retained",ps[0].full.includes("by_cases hng : carry p L = 0")&&ps[0].full.includes("growing_ten_four_five_fourth_le_ten p L ha hL hg h0 h1 h2"));
 add("nongrowing paired fourth0/1 retained",ps[0].full.includes("ng_cell p L 2 0 0 5")&&ps[0].full.includes("ng_cell p L 3 0 1 (nextColumns p L 3)"));
 add("actual lift uses SAME predecessor and join",ps[1].full.includes("actual_predecessor\n    k W d (actual_positive_clock k W d hcanon hW) hcanon hW")&&ps[1].full.includes("rw [hjoin 3 (by omega)] at hbound"));
 add("actual bound has no fourth hypothesis",!raw[1].includes("(h3")&&raw[1].includes("Canonical (orbit 196 k) d W")&&raw[1].includes("(hW : 5 ≤ W)")&&raw[1].endsWith("columnSum d W 3 ≤ 17 "));
 add("full parent consumed once",ps[2].full.includes("OneFiveNineTenPlusFourIncoming.actual196_two_eleven_nine_one_or_eight_two_step_frontier\n      k W u d hcanon hW hu h0 h1 h2 h3"));
 add("new bound targets SAME q exact clock and width",ps[2].full.includes("((k-1)-1) (W-1) q hcanQ hQW hq0 (by omega) (by omega)"));
 add("q width adequacy derives from parent",ps[2].full.includes("have hQW : 5 ≤ W-1 := by omega")&&ps[2].full.includes("⟨hW6,hk,hstrictP,p,"));
 add("both u1 guards consumed",ps[2].full.includes("have ha0 := huOne hu1")&&ps[2].full.includes("have hbc := (hboundary hu1).1"));
 add("only unequal b0/c1 contradicted",ps[2].full.includes("have hb0 : b = 0 := by omega")&&ps[2].full.includes("have hc1 : c = 1 := by omega"));
 add("all q fields returned with new guard",ps[2].full.includes("hboundary,hhighSecond,huOne,hcanQ,haQ,hgQ,hnextQ,hjoinQ,hpreQ,hlowQ,hhighQ,\n    hhquotQ,hlquotQ,hemQ,hcorr"));
 add("u0 remains unchanged",T.append.includes("(u = 1 → b = c)")&&!T.append.includes("u = 0"));
 const OLD=JSON.parse(I.reused_ng_evidence_file),NG=OLD.cases[1].all_fourth_cells;
 add("complete prior evidence pin",same(H(I.reused_ng_evidence_file),I.dependencies.reused_ng_evidence.hash));
 add("nineteen NgCell states reused without recensus",NG.length===19&&same(NG,I.scalar_evidence.nongrowing_rows_reused)&&I.dependencies.reused_ng_evidence.new_enumeration===false);
 const E=tenFourFiveEvidence(NG);
 add("complete scalar evidence",same(E,I.scalar_evidence)&&E.failures.length===0);
 add("nongrowing maximum17",E.nongrowing_max===17);
 add("growing second14 with both high bits",same(E.growing_second_rows,[[14,0],[14,1]]));
 add("all three growing third cases",same(E.growing_third_rows,[[0,0,0,0,0],[0,0,1,1,0],[9,1,1,0,1]]));
 add("growing reflected maximum1",E.growing_reflected_max===1);
 add("native and global scope explicit",I.native_acceptance===false&&API.native_acceptance===false&&I.full_B_exclusion===false&&I.orbit_occurrence_claim===false);
 return {schema:"p196-author-source-checks-v1",checks_passed:C.filter(c=>c.pass).length,checks_failed:C.filter(c=>!c.pass).length,checks:C,native_acceptance:false,lean_execution:false,new_graph_census_executions:0,new_ng_scalar_enumerations:0};
}
