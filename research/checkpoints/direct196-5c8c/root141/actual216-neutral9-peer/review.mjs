export function run(I) {
  const pin=new Function(I.integrity_source+";return pin;")();
  const checks=[],add=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),norm=s=>s.replace(/\s+/g,"");
  const exact=(s,p)=>{const q=pin(s);return q.blob===(p.git_blob??p.blob??p.sha)&&
    (p.bytes===undefined||q.bytes===p.bytes)&&(p.sha256===undefined||q.sha256===p.sha256);};
  const strip=s=>{let out="",depth=0,line=false,quote=false,escape=false;
    for(let i=0;i<s.length;i++){const c=s[i],n=s[i+1];
      if(line){if(c==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(c==="/"&&n==="-"){depth++;out+="  ";i++;}
        else if(c==="-"&&n==="/"){depth--;out+="  ";i++;}else out+=c==="\n"?"\n":" ";continue;}
      if(quote){out+=" ";if(escape)escape=false;else if(c==="\\")escape=true;else if(c==='"')quote=false;continue;}
      if(c==="-"&&n==="-"){line=true;out+="  ";i++;continue;}
      if(c==="/"&&n==="-"){depth=1;out+="  ";i++;continue;}
      if(c==='"'){quote=true;out+=" ";continue;}out+=c;
    }return out;};
  const balanced=s=>{const stack=[],closes={")":"(","]":"[","}":"{","⟩":"⟨"};
    for(const c of strip(s)){if("([{⟨".includes(c))stack.push(c);else if(c in closes){if(stack.pop()!==closes[c])return false;}}
    return stack.length===0;};
  const imports=s=>[...strip(s).matchAll(/^import\s+([A-Za-z0-9_.]+)/gm)].map(m=>m[1]);
  const decl=(s,name)=>{const m=new RegExp("^(?:private\\s+)?(?:def|theorem|lemma)\\s+"+name+"\\b","m").exec(s);
    if(!m)return null;const begin=m.index,end=s.indexOf(":=",begin);return end<0?null:s.slice(begin,end).trim();};
  const defBody=(s,name)=>{const m=new RegExp("^def "+name+"\\b","m").exec(s);if(!m)return null;
    const b=s.indexOf(":=",m.index)+2,rest=s.slice(b),end=rest.search(/\n\n(?:theorem|end)\b/);
    return rest.slice(0,end<0?rest.length:end).replace(/^\n/,"").trimEnd();};

 const O=I.original_author_inputs,S=strip(I.selected_small_source.body),N=strip(O.neutral_source.body),A=strip(O.small_audit.body),NA=strip(O.neutral_audit.body);
 const P=JSON.parse(I.selected_small_plan.body),Q=JSON.parse(O.neutral_plan_text),C=JSON.parse(I.selected_combined_plan.body),B=JSON.parse(O.provider_basis),oldP=JSON.parse(O.small_plan_text),oldC=JSON.parse(O.combined_plan_text),fix=JSON.parse(I.correction.body);
 for(const k of ["selected_small_source","selected_small_plan","selected_combined_plan","correction"])add("selected exact "+k,exact(I[k].body,I[k].pin));
 add("original author map exact",exact(I.original_packet.body,I.original_packet.pin));
 const M=JSON.parse(I.original_packet.body);add("all11 original payload readbacks exact",M.files.length===11&&I.original_packet.whole_payload_readbacks.length===11&&M.files.every(f=>I.original_packet.whole_payload_readbacks.some(r=>r.relative_path===f.relative_path&&r.git_blob===f.git_blob&&r.bytes===f.bytes&&r.sha256===f.sha256&&r.independent_whole_readback===true)));
 for(const k of ["small_source","small_audit","neutral_source","neutral_audit"])add("original full source audit "+k,pin(O[k].body).blob===O[k].sha);
 add("literal accepted124 basis pin",pin(O.provider_basis).blob==="30ebb5fc912f91d59896e9a4d7b021a953b22d90"&&P.literal_provider_basis===pin(O.provider_basis).blob&&Q.literal_provider_basis===pin(O.provider_basis).blob);
 add("source correction old/new identities",O.small_source.sha===fix.original_source&&pin(I.selected_small_source.body).blob===fix.selected_source);
 add("unique exact source correction forward/inverse",O.small_source.body.split(fix.old_text).length===2&&I.selected_small_source.body.split(fix.new_text).length===2&&O.small_source.body.replace(fix.old_text,fix.new_text)===I.selected_small_source.body&&I.selected_small_source.body.replace(fix.new_text,fix.old_text)===O.small_source.body);
 add("proposed explicit neutral arithmetic only",fix.new_text==="  simp only [Nat.mul_zero, Nat.sub_zero, Nat.zero_add] at h2");
 add("correction no native failure or source-contract change",fix.native_actions===0&&fix.native_failure_observed===false&&!fix.public_headers_changed&&!fix.audit_changed&&!fix.accepted_provider_rows_changed);
 add("corrected plans retain old providers/import graph",eq(oldP.providers,P.providers)&&eq(oldP.graph,P.graph)&&eq(oldC.providers,C.providers)&&eq(oldC.graph,C.graph));
 add("balanced both sources and full audits",balanced(S)&&balanced(N)&&balanced(A)&&balanced(NA));
 add("no sorry/custom axiom/unsafe/native_decide",![S,N].some(x=>/\b(sorry|admit|axiom|unsafe|native_decide)\b/.test(x)));
 const ns=["actual_one_eight_small_third_impossible","actual_two_sixteen_small_third_impossible"];
 const nh=["(t L v : Nat) (d : Nat → Nat) (room : 4≤L) (small : v≤3) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 3=[1,8,v]) : False","(t L v : Nat) (d : Nat → Nat) (room : 4≤L) (lower : 1≤v) (upper : v≤7) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 3=[2,16,v]) : False"];
 const args=["t L v d room small can head","t L v d room lower upper can head"];
 add("small exact2 public theorems and zero predicates",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),ns)&&!/^def\s/m.test(S));
 const ex=A.split(/^example\s*/m).slice(1);add("small full2 examples",ex.length===2);
 for(let i=0;i<2;i++){
  add("small entire public header "+ns[i],norm(decl(S,ns[i]))===norm("theorem "+ns[i]+" "+nh[i]));
  add("small header literal before correction "+ns[i],decl(S,ns[i])===decl(strip(O.small_source.body),ns[i]));
  add("small full audit type/application "+ns[i],norm(ex[i].slice(0,ex[i].indexOf(":=")))===norm(nh[i])&&norm(ex[i].slice(ex[i].indexOf(":=")+2).split("#print")[0])===norm("Direct196Overflow.BTwoSixteenSmallThird."+ns[i]+" "+args[i]));
 }
 const nn=["neutral_nine_one_zero_source_cases","neutral_nine_one_zero_both_sources"];
 const ntypes=["(x a z : Nat) (cell : acceptedNeutralNineTen[NgCell] x 1 0 9 a z) : (x=4 ∧ a=0 ∧ z=0) ∨ (x=9 ∧ a=1 ∧ z=0)",": acceptedNeutralNineTen[NgCell] 4 1 0 9 0 0 ∧ acceptedNeutralNineTen[NgCell] 9 1 0 9 1 0"],nargs=[" x a z cell",""];
 add("neutral exact2 public theorems zero predicates",eq([...N.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),nn)&&!/^def\s/m.test(N));
 const ne=NA.split(/^example\s*/m).slice(1);add("neutral full2 examples",ne.length===2);
 for(let i=0;i<2;i++){
  add("neutral complete public type "+nn[i],norm(decl(N,nn[i]))===norm("theorem "+nn[i]+" "+ntypes[i]));
  add("neutral complete audit type/application "+nn[i],norm(ne[i].slice(0,ne[i].indexOf(":=")))===norm(ntypes[i])&&norm(ne[i].slice(ne[i].indexOf(":=")+2).split("#print")[0])===norm("Direct196Overflow.BNeutralNineOneZero."+nn[i]+nargs[i]));
 }
 add("no actual orbit claim in neutral theorem bodies",!/\borbit\b|\bCanonical\b/.test(N));

 for(const[role,G,src,audit]of [["small",P,S,A],["neutral",Q,N,NA]]){
  const t=G.targets[0];
  add(role+" source audit bytes match target",exact(role==="small"?I.selected_small_source.body:O.neutral_source.body,t.source)&&exact(role==="small"?O.small_audit.body:O.neutral_audit.body,t.audit));
  add(role+" exact actual imports",eq(imports(src),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"])&&eq(imports(src),t.imports)&&eq(imports(audit),[t.module]));
  add(role+" exact source/audit full2 axiom endpoints",eq([...src.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),t.theorem_endpoints)&&eq([...audit.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),t.theorem_endpoints)&&t.full_theorem_count===2&&t.definition_count===0);
 }
 add("both targets literal in combined plan",eq(C.targets,[P.targets[0],Q.targets[0]]));
 add("exact124 provider set unchanged",Object.keys(P.providers).length===124&&eq(Object.keys(P.providers).sort(),Object.keys(B.providers).sort()));
 for(const[m,r]of Object.entries(B.providers)){
  add("all three complete retained provider rows "+m,eq(r,P.providers[m])&&eq(r,Q.providers[m])&&eq(r,C.providers[m]));
  add("all three provider import edges literal "+m,eq(B.graph[m],P.graph[m])&&eq(B.graph[m],Q.graph[m])&&eq(B.graph[m],C.graph[m]));
 }
 for(const[role,G,count,edges,targets]of [["small",P,125,193,1],["neutral",Q,125,193,1],["combined",C,126,194,2]]){
  const rows={...G.providers,...Object.fromEntries(G.targets.map(t=>[t.module,t]))},mods=Object.keys(rows),pos=new Map(G.topological_order.map((m,i)=>[m,i]));
  add(role+" exact declared counts",G.accepted_provider_count===124&&G.pending_provider_count===0&&G.target_count===targets&&G.node_count===count&&G.project_import_edges===edges);
  add(role+" graph/topology exact node sets",mods.length===count&&eq(Object.keys(G.graph).sort(),mods.slice().sort())&&pos.size===count&&G.topological_order.length===count&&mods.every(m=>pos.has(m)));
  let e=0,ok=true;for(const[m,r]of Object.entries(rows)){ok&&=eq(G.graph[m],r.imports);for(const d of r.imports)if(d.startsWith("P196.")){e++;ok&&=pos.has(d)&&pos.get(d)<pos.get(m);}else ok&&=["Lean","Std"].includes(d);}
  add(role+" complete topological import-edge count",ok&&e===edges);
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of G.graph[m]||[])if(d.startsWith("P196."))visit(d);}for(const t of G.targets)visit(t.module);
  add(role+" minimal exact target union",reached.size===count&&mods.every(m=>reached.has(m)));
  add(role+" no pending accepted upgrades or native",Object.keys(G.pending_providers).length===0&&G.native_actions===0&&G.targets.every(x=>x.status==="SOURCE_ONLY_UNCOMPILED"));
 }
 for(const[m,s]of Object.entries(I.supplier_sources))add("whole supplier source identity and imports "+m,exact(s,P.providers[m].source)&&eq(imports(s),P.providers[m].imports));
 const ten=I.supplier_sources["P196.Direct196Overflow.BTenEighteenZeroNineReturn"],slice=I.supplier_sources["P196.Actual196FourteenSourceNineReturnSlice01"],gr=I.supplier_sources["P196.Actual196BSecondNongrowingRootOneGrowingRestriction"],mode=I.supplier_sources["P196.Actual196BSecondNongrowingRootOneLowFourStepMode"],s5=I.supplier_sources["P196.Actual196FourteenSourceNineReturnSlice05"];
 add("exact private NgCell six clauses",norm(ten).includes(norm("private def NgCell (x lo hi y a b : Nat) : Prop := x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b")));
 add("private ng_old_inverse exact domain and tuple",norm(decl(ten,"ng_old_inverse")).includes(norm("(positive : 1≤y) (bound : y≤17) (notNine : y≠9) (lobit : lo<2) : x=10*hi+(y-lo)/2 ∧ b=(y-lo)%2 ∧ a=hi")));
 add("growing output bound exact lower bound",norm(decl(gr,"growing_output_bounds")).endsWith(norm("A ≤ v+1 ∧ v ≤ A+10")));
 add("accepted actual positive clock only ownwidth4",norm(decl(slice,"actual_width_four_positive")).includes(norm("(hL : 4 ≤ L) (hd : Canonical (orbit 196 t) d L) : 0 < t")));
 add("accepted head-one mode exact same actual time",norm(decl(mode,"actual_head_one_growing_predecessor")).includes(norm("∃ e K, Canonical (orbit 196 (t-1)) e K ∧ nextWidth (columnSum e K) K = L")));
 add("public Slice01 short nongrowing and uncons accessible",decl(slice,"short_forward_nongrowing").startsWith("theorem ")&&decl(slice,"overflow_uncons").startsWith("theorem "));
 add("actual frame exact own prefix length",norm(decl(s5,"growing_prefix_frame")).includes(norm("(hK : p.length+1 ≤ K)")));
 const bt=String.fromCharCode(96);
 for(const[role,raw]of [["small",I.selected_small_source.body],["neutral",O.neutral_source.body]])add(role+" official defining-module private alias",raw.includes("let supplier := "+bt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&raw.includes("let space := "+bt+"Direct196Overflow.BTenEighteenZeroNineReturn")&&raw.includes("Lean.mkPrivateNameCore supplier (space ++ n.getId)"));

 add("both public actual clocks derived from width4", (norm(S).match(/actual_width_four_positivetLdroomcan/g)||[]).length===2);
 add("head-one supplier uses same canonical row",norm(S).includes(norm("actual_head_one_growing_predecessor t L d positive (by omega) can first")));
 add("growing source width at least3 from K+1=L",norm(S).includes(norm("have width : K+1=L := by simpa [nextWidth,one] using next"))&&norm(S).includes(norm("growing_prefix_frame 1 [8,v] q K ad (by change 3≤K; omega) one image3")));
 add("three image columns use same predecessor map twice", (norm(S).match(/rw\[maps0\(byomega\),maps1\(byomega\),maps2\(byomega\)\]/g)||[]).length===2);
 add("one-eight raw first balance and ordered substitutions",norm(S).includes(norm("growing_source_balance 1 7 1 a z w"))&&norm(S).includes(norm("rw [low1,source1] at hv2 rw [source1] at hy2"))&&norm(S).includes(norm("growing_output_bounds 7 z v b w hz hw hy2 hv2")));
 add("two-sixteen raw growing first emission upper11",norm(S).includes(norm("change 16=(a+1)%10+(11+z)%10 at hv"))&&norm(S).includes(norm("have right : (11+z)%10≤2"))&&norm(S).includes(norm("Nat.mod_lt (a+1)")));
 add("same actual predecessor selected once in216 endpoint", (norm(S).match(/ZeroGapASecondActual.previous_columnstLdpositivecan/g)||[]).length===1);
 add("same actual nongrowing mode and own width equality",norm(S).includes(norm("short_forward_nongrowing 2 [16,v] (by decide) (by decide) (two_sixteen_growing_impossible v) q K ad (by change 3≤K; omega) image3"))&&norm(S).includes(norm("have width : K=L := by simpa [nextWidth,zero] using next")));
 const cells=[[0,2,1],[1,16,8],[2,"v","v/2"]];
 for(const[i,y,x]of cells)add("same physical inverse cell"+i,norm(S).includes(norm("accepted216Ten[ng_cell] q K "+i+" 0 0 "+y+" ad"))&&norm(S).includes(norm("(q "+i+") 0 0 "+y+" (carry q "+(i+1)+") (carry q (K-"+(i+1)+")) cell"+i)));
 add("third inverse exact positive/non-nine domain",norm(S).includes(norm("cell2 lower (by omega) (by omega) (by decide)")));
 add("explicit h2 neutral normalization selected",norm(S).includes(norm(fix.new_text))&&!norm(S).includes(norm(fix.old_text)));
 add("same NG actual source passed at its t-1 width",norm(S).includes(norm("actual_one_eight_small_third_impossible (t-1) K (v/2) x (by omega) small canX headX")));
 add("no time100 or palindrome entrance added",!/\bPalindrome\b|100\s*≤/.test(S));
 add("neutral unfolds all exact NgCell clauses",norm(N).includes(norm("rcases cell with ⟨bound,abit,zbit,low,far,emission⟩")));
 add("neutral both a branches preserved",norm(N).includes(norm("rcases (show a=0 ∨ a=1 by omega) with a0 | a1"))&&norm(N).includes(norm("exact ⟨by omega,a0,z0⟩"))&&norm(N).includes(norm("exact ⟨by omega,a1,z0⟩")));
 add("both local witnesses requested by ordinary decide",norm(N).includes(norm("theorem neutral_nine_one_zero_both_sources : acceptedNeutralNineTen[NgCell] 4 1 0 9 0 0 ∧ acceptedNeutralNineTen[NgCell] 9 1 0 9 1 0 := by decide")));
 const ev=I.official_conversion_evidence;
 add("official add recursion second argument",ev.some(x=>x.url.endsWith("/src/Init/Prelude.lean")&&x.excerpt.includes("| a, Nat.zero   => a")&&x.excerpt.includes("| a, Nat.succ b => Nat.succ (Nat.add a b)")));
 add("official symbolic left zero is theorem rewrite",ev.some(x=>x.url.endsWith("/src/Init/Data/Nat/Basic.lean")&&x.excerpt.includes("protected theorem zero_add")&&x.excerpt.includes("congrArg succ (Nat.zero_add n)")));
 add("official native arithmetic reduction needs both numeral literals",ev.some(x=>x.url.endsWith("/src/kernel/type_checker.cpp")&&x.excerpt.includes("if (!is_nat_lit_ext(arg1)) return none_expr();")&&x.excerpt.includes("if (!is_nat_lit_ext(arg2)) return none_expr();")));
 const sc=new Function(I.scalar_checker_source.replace("export function runScalar","function runScalar")+";return runScalar;")()();
 add("all76 NgCell bounded triples exactly two alternatives",sc.neutral_domain_size===76&&eq(sc.neutral,[{x:4,a:0,z:0},{x:9,a:1,z:0}]));
 for(const r of sc.ng216)add("NG216 exact full profile at v"+r.v,eq(r.rows,[{source:[1,8,Math.floor(r.v/2)],low:[0,0,0],far:[0,0,r.v%2]}])&&r.v>=1&&r.v<=7&&Math.floor(r.v/2)<=3);
 add("G18v impossible for all v0..3",sc.g18.length===4&&sc.g18.every(x=>x.rows.length===0));
 add("G216v impossible for all stated v1..7",sc.g216.length===7&&sc.g216.every(x=>x.rows.length===0));
 add("all38 first growing emissions at most11",sc.first16.length===38&&sc.first16.every(x=>x.emission<=11));
 add("zero native/replay/object actions",I.native_actions===0&&I.object_reads===0&&I.accepted_replays===0&&O.native_actions===0);
 return{schema:"p196.small216-neutral910.independent-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,scalar_result:sc,source_findings_resolved:1,open_source_findings:0,native_actions:0,accepted_provider_replays:0};
}
