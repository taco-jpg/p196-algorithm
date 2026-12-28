function tenFourCorrelatedEvidence(reusedSecond) {
 const ng=[],third=[],fourth=[],failures=[];
 for(let x=0;x<=18;x++)for(const b of[0,1])for(const s of[0,1])for(const t of[0,1]){
  if(s===Math.floor(x/10)&&1-b===Math.floor((x+t)/10)&&9+9*b+10*(s+1-b)===2*x+t){
   ng.push([x,b,s,t]);if(x!==9+5*s||t!==1-b||b+s>1)failures.push({kind:"ng",x,b,s,t});
  }
  for(const a of[0,1])if(a===Math.floor((x+s)/10)&&5+9*b===(x+1)%10+(14+a)%10){
   const row=[x,a,b,s,Math.floor((x+1)/10)];
   if(t===0){third.push(row);if(x!==9*(a+b)||b>a||Math.floor((x+1)/10)!==a)failures.push({kind:"third",row});}
  }
  if(1===Math.floor((9*(1+b)+s)/10)&&s===Math.floor((x+t)/10)&&9+9*b===(x+1)%10+(9*(1+b)+s)%10){
   fourth.push([x,b,s,t]);if(x!==18||s!==1)failures.push({kind:"fourth",x,b,s,t});
  }
 }
 for(const[x,a]of reusedSecond)if(x!==14||a>1||1!==Math.floor((x+a)/10)||4!==x%10)failures.push({kind:"reused_second",x,a});
 return {scope:"Only the new correlated third/fourth scalar equations. The previously checked second14 rows are reused. No profile graph, orbit enumeration, or claim that a scalar row is a realizable history.",nongrowing_fourth_rows:ng,growing_second_rows_reused:reusedSecond,growing_third_rows:third,growing_fourth_rows:fourth,failures,native_acceptance:false,new_graph_census:false,new_second_enumeration:false};
}

function checkTenFourCorrelated(I,H) {
 const checks=[],add=(name,pass)=>checks.push({name,pass:!!pass}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const S=I.source,A=I.audit,P=JSON.parse(I.api_file),T=JSON.parse(I.type_extension_file);
 const decls=s=>{const ms=[...s.matchAll(/^(private )?(def|theorem) (\w+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:s.indexOf("\nend ",m.index);return{name:m[3],private:!!m[1],start:m.index,full:s.slice(m.index,end).trimEnd()+"\n"};});};
 const ds=decls(S),ps=ds.filter(d=>!d.private),raw=ps.map(d=>d.full.slice(("theorem "+d.name).length,d.full.indexOf(":=")));
 const ar=[...A.matchAll(/^example\b/gm)].map(m=>A.slice(m.index+7,A.indexOf(":=",m.index))),cd=decls(I.cuts_source),pd=decls(I.parent_source);
 add("whole source pin",same(H(S),I.source_pin)&&same(P.source,I.source_pin));
 add("whole expanded audit pin",same(H(A),I.audit_pin)&&same(P.audit,I.audit_pin));
 add("exact two public endpoints",same(ps.map(d=>d.name),I.names)&&ps.length===2);
 add("complete source input and expanded raw types",same(raw,I.raw_types)&&same(raw,ar));
 add("endpoint inventory",P.full_type_count===2&&P.full_endpoint_count===2&&P.explicit_imported_types===2);
 I.names.forEach((n,i)=>{const fq=I.module+"."+n;
  add("four full API maps "+n,P.raw_public_types[fq]===raw[i]&&P.raw_expanded_types[fq]===ar[i]&&P.full_public_types[fq]===raw[i].trim()&&P.full_expanded_types[fq]===ar[i].trim());
  add("complete ordered imported caller "+n,A.includes("example"+raw[i]+":= by\n  exact "+fq+" "+I.callers[i].join(" ")+"\n"));
  add("eleven callers "+n,P.explicit_argument_counts[fq]===11&&same(P.argument_order[fq],I.callers[i]));
  add("source and imported axiom commands "+n,S.includes("#print axioms "+fq)&&A.includes("#print axioms "+fq));
 });
 add("exact four direct imports",same([...S.matchAll(/^import (.+)$/gm)].map(m=>m[1]),I.dependencies.direct_imports.map(d=>d.module)));
 add("no holes or unchecked mechanisms",!/^\s*(axiom|constant)\b/m.test(S)&&! /\b(sorry|admit|native_decide|implemented_by|unsafe|norm_num)\b/.test(S));
 for(const n of I.dependencies.literal_helpers.names){const a=ds.find(d=>d.name===n),b=cd.find(d=>d.name===n);add("literal utility "+n,!!a&&!!b&&a.full.trimEnd()===b.full.trimEnd());}
 add("eleven helpers without new credit",I.dependencies.literal_helpers.count===11&&I.dependencies.literal_helpers.new_credit===false&&same(H(I.cuts_source),I.dependencies.literal_helpers.source));
 add("whole accepted Foundation input",same(H(I.foundation_source),I.dependencies.direct_imports[0].hash));
 add("whole accepted Prefix input",same(H(I.prefix_source),I.dependencies.direct_imports[1].hash));
 add("whole pending cut source and audit",same(H(I.cuts_source),I.dependencies.direct_imports[2].source)&&same(H(I.cuts_audit),I.dependencies.direct_imports[2].audit));
 const CA=JSON.parse(I.cuts_api),deps=I.dependencies.direct_imports[2];
 for(const e of deps.consumed_endpoints){
  const n=e.name.split(".").pop(),d=cd.find(x=>x.name===n),r=d.full.slice(("theorem "+n).length,d.full.indexOf(":="));
  add("full actual cut interface "+n,r===e.raw_type&&r===CA.raw_public_types[e.name]&&H(r).git_blob===e.raw_type_pin.git_blob&&I.cuts_audit.includes("example"+r+":= by\n  exact "+e.name+" "+e.callers.join(" ")+"\n"));
 }
 add("cut author checks not promoted to genuine or native",I.cuts_author_checks.checks_passed===62&&I.cuts_author_checks.checks_failed===0&&deps.genuine_review==="PENDING"&&deps.native_acceptance===false);
 add("whole parent source and audit",same(H(I.parent_source),I.dependencies.direct_imports[3].source)&&same(H(I.parent_audit),I.dependencies.direct_imports[3].audit));
 const pn="actual196_two_eleven_nine_one_or_eight_equal_bits_frontier",parent=pd.find(d=>d.name===pn),pr=parent.full.slice(("theorem "+pn).length,parent.full.indexOf(":="));
 add("whole2387-byte parent interface",H(pr).bytes===2387&&pr===T.parent_full_raw_type&&pr===I.dependencies.direct_imports[3].complete_consumed_raw_type);
 add("current4120-byte full attachment",raw[1]===T.current_full_raw_type&&H(raw[1]).bytes===4120);
 const added=T.exact_frame.after.slice(0,-1);
 add("exact1733-byte conditional extension",H(added).bytes===1733&&T.extension_bytes===1733&&raw[1]===pr.slice(0,-1)+T.exact_frame.after);
 add("complete parent inverse",raw[1].slice(0,-T.exact_frame.after.length)+" "===pr&&T.complete_parent_inverse);
 const G=JSON.parse(I.parent_genuine);
 add("whole genuine parent review pin",same(H(I.parent_genuine),I.dependencies.direct_imports[3].genuine_review.hash));
 add("genuine parent correctly qualified",G.checks_passed===59&&G.checks_failed===0&&G.native_acceptance===false&&G.reviewed_commit==="b3f7c9b29c0f04d683b59acfe8c355dd54cecb56");
 const generic=ps[0].full,full=ps[1].full;
 add("actual width-five exclusion uses same-array reflection",generic.includes("haD.2.2.2.1 1")&&generic.includes("have hind : W-1-1 = 3")&&generic.includes("rw [hind,h1,h3] at hsym"));
 add("actual clock and canonical predecessor retained",generic.includes("actual_positive_clock k W d hcanon hW")&&generic.includes("actual_predecessor k W d hk hcanon hW"));
 add("complete common canonical join",raw[0].includes("Canonical (orbit 196 (k-1)) p L")&&raw[0].includes("5 ≤ L")&&raw[0].includes("nextColumns (columnSum p L) L i = columnSum d W i"));
 add("both incoming widths remain",raw[0].includes("L = W ∧ carry (columnSum p L) L = 0")&&raw[0].includes("b = 0 ∧ L = W-1 ∧ carry (columnSum p L) L = 1"));
 add("nonnegative NG bit sum keeps both wraps",raw[0].includes("b+s ≤ 1")&&raw[0].includes("[5,2,2+5*b,9+5*s]")&&raw[0].includes("[0,0,0,0,s]")&&raw[0].includes("[0,0,0,1-b,1-b]"));
 add("growing exact profile and both port vectors",raw[0].includes("[9,14,9,18]")&&raw[0].includes("[0,0,1,1,1]")&&raw[0].includes("[1,1,1,1,t]"));
 add("NG width equality and G plus-one equality actual",generic.includes("simpa only [nextWidth,if_pos hng] using hnext")&&generic.includes("simpa only [nextWidth,if_neg hng] using hnext"));
 add("both actual cuts target SAME predecessor",generic.includes("(k-1) L p hcanP hL5 hp0 hp1 hp2zero")&&generic.includes("(k-1) L p hcanP hL5 hp0 hp1 hp2eighteen"));
 add("growing zero third excluded before fourth selection",generic.indexOf("have ha1 : a = 1")<generic.indexOf("growing_correlated_fourth_scalar (q 3)")&&generic.indexOf("growing_correlated_fourth_scalar (q 3)")<generic.indexOf("have hb0 : b = 0 := by\n      by_contra"));
 add("full parent consumed once",full.split("TenFourFiveFourthBound."+pn).length===2);
 add("unchanged earlier fields returned with only new goal",full.includes("hhquotQ,hlquotQ,hemQ,hcorr,?_⟩")&&full.includes("intro hu1")&&full.includes("have ha0 := huOne hu1")&&full.includes("have hbc := hcorr hu1"));
 add("generic theorem targets SAME q with correlated bit",full.includes("((k-1)-1) (W-1) b q hcanQ (by omega) hbb"));
 add("attached actual clock remains nested",raw[1].includes("Canonical (orbit 196 (((k-1)-1)-1)) r J")&&raw[1].includes("nextColumns (columnSum r J) J i = columnSum q (W-1) i"));
 add("attached widths both retained",raw[1].includes("J = (W-1) ∧")&&raw[1].includes("J = (W-1)-1 ∧"));
 add("u0 unchanged; condition only u1",T.guard==="u = 1"&&T.unchanged_other_branch==="u = 0"&&added.startsWith(" ∧\n          (u = 1 →"));
 add("whole reused second evidence pin",same(H(I.reused_scalar_evidence_file),I.dependencies.reused_scalar_evidence.hash));
 const ev=tenFourCorrelatedEvidence(JSON.parse(I.reused_scalar_evidence_file).growing_second_rows);
 add("complete narrow scalar reproduction",same(ev,I.scalar_evidence)&&ev.failures.length===0);
 add("both NG b0 wraps and b1 survivor",same(ev.nongrowing_fourth_rows,[[9,0,0,1],[9,1,0,0],[14,0,1,1]]));
 add("all five G third configurations",ev.growing_third_rows.length===5&&ev.growing_third_rows.filter(r=>r[2]===1).length===2);
 add("all four G fourth configurations before actual cut",same(ev.growing_fourth_rows,[[18,0,1,0],[18,0,1,1],[18,1,1,0],[18,1,1,1]]));
 add("native and full-B status remain unresolved",I.native_acceptance===false&&I.lean_execution===false&&P.native_acceptance===false&&I.full_B_exclusion===false&&I.orbit_occurrence_claim===false);
 return {schema:"p196-author-source-checks-v1",checks_passed:checks.filter(x=>x.pass).length,checks_failed:checks.filter(x=>!x.pass).length,checks,native_acceptance:false,lean_execution:false,independent_review:false,new_graph_census_executions:0,new_second_enumerations:0};
}
