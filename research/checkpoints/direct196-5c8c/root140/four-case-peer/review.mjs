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

 const K=I.core,C=I.consumer,P=JSON.parse(K.selected_plan_text),OP=JSON.parse(K.parent_plan_text),CP=JSON.parse(C.plan_text),PP=JSON.parse(C.parent_plan_text);
 const S=strip(K.source),A=strip(K.audit),T=strip(C.source.body),TA=strip(C.audit.body);
 const records=[];
 for(const pkt of I.packets){
  add(pkt.role+" exact original packet",exact(pkt.body,pkt.pin));
  const M=JSON.parse(pkt.body);
  add(pkt.role+" all original payload readbacks retained",M.files.length===pkt.whole_payload_readbacks.length&&M.files.every(f=>pkt.whole_payload_readbacks.some(r=>(r.path??r.relative_path)===(f.path??f.relative_path)&&r.git_blob===f.git_blob&&r.bytes===f.bytes&&r.sha256===f.sha256&&r.independent_whole_readback===true)));
 }
 add("core selected exact source",exact(K.source,K.source_pin)&&pin(K.source).blob==="d6b4c5ff41b3e82bd723c8e3fa3111b0ed6d31ea");
 add("core selected exact audit",exact(K.audit,K.audit_pin)&&pin(K.audit).blob==="38389d132b56572d995cd2c13f4f5cc8dc28429f");
 add("core selected exact plan",exact(K.selected_plan_text,K.selected_plan_pin)&&pin(K.selected_plan_text).blob==="7534cda13dcf763ffff0080199602c4fc7741f2b");
 add("core exact old136 plan",exact(K.parent_plan_text,K.parent_plan_pin)&&pin(K.parent_plan_text).blob==="bd339621580240b323d021dc4b6fc0c6ea49377a");
 for(const k of ["source","audit","parent_source","parent_audit","core_source","core_audit"])add("consumer exact "+k,pin(C[k].body).blob===C[k].sha);
 add("consumer target source exact selected",C.source.sha==="12dfb86e613f37f1efafb84c02edcf7025e4071f");
 add("consumer audit exact selected",C.audit.sha==="dee5819f8197403d07320f3f3e2af9ad2899b1df");
 add("consumer plan exact selected",pin(C.plan_text).blob==="0024d4a6039c2584c91fa03427753ad564b45f39");
 add("consumer earlier complete five-case source",C.parent_source.sha==="2486a78e69e39ac5616d87042055be20e6a96a53");
 add("consumer literal parent plan",pin(C.parent_plan_text).blob==="70973d155e0a8756a22016f75fdd6b3d429cd64d"&&CP.literal_parent_plan===pin(C.parent_plan_text).blob);
 add("shared core source audit plan identical",C.core_source.body===K.source&&C.core_audit.body===K.audit&&C.core_plan_text===K.selected_plan_text);
 add("source/audit balanced delimiters",balanced(S)&&balanced(A)&&balanced(T)&&balanced(TA));
 add("no admissions custom axioms native_decide or unsafe definitions",![S,T].some(x=>/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(x)));
 const repair=JSON.parse(I.core_repair_body);
 add("original uncons source exact",exact(K.original_source,K.original_source_pin)&&pin(K.original_source).blob===repair.original.git_blob);
 add("uncons correction unique forward and inverse",K.original_source.split(repair.before).length===2&&K.source.split(repair.after).length===2&&K.original_source.replace(repair.before,repair.after)===K.source&&K.source.replace(repair.after,repair.before)===K.original_source);
 add("uncons correction only binding metadata, no observed native failure",repair.native_actions===0&&repair.observed_compiler_failure===false&&exact(K.audit,repair.audit_unchanged));
 const po=JSON.parse(K.original_plan_text);
 add("preseal repair leaves imports/provider rows/graph literal",eq(po.providers,P.providers)&&eq(po.graph,P.graph));
 const names=["actual_one_two_eight_sixteen_three_impossible","actual_two_four_seventeen_twelve_seven_impossible","actual_four_nine_fifteen_five_sixteen_impossible"],heads=[[1,2,8,16,3],[2,4,17,12,7],[4,9,15,5,16]];
 add("exact public3 zero predicates core",eq([...S.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),names)&&!/^def\s/m.test(S));
 const examples=A.split(/^example\s*$/m).slice(1);
 add("core full3 audit uses three complete examples",examples.length===3&&!(A.match(/#check\b/g)||[]).length);
 for(let i=0;i<names.length;i++){
  const expected="(t L : Nat) (d : Nat → Nat) (room : 6≤L) (can : Canonical (orbit 196 t) d L) (head : wordPrefix (columnSum d L) 5=["+heads[i].join(",")+"]) : False";
  add("core full header "+names[i],norm(decl(S,names[i]))===norm("theorem "+names[i]+" "+expected));
  add("core complete audit type and application "+names[i],norm(examples[i].slice(0,examples[i].indexOf(":=")))===norm(expected)&&norm(examples[i].slice(examples[i].indexOf(":=")+2).split("#print")[0])===norm("Direct196Overflow.BFourNineFifteenFiveSixteenImpossible."+names[i]+" t L d room can head"));
 }

 add("core source imports exact",eq(imports(S),P.targets[0].imports));
 add("core audit import target only",eq(imports(A),[P.targets[0].module]));
 add("core three axiom requests exact",eq([...S.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),P.targets[0].theorem_endpoints)&&eq([...A.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),P.targets[0].theorem_endpoints));
 add("all136 full source bodies supplied",Object.keys(K.provider_sources).length===136&&eq(Object.keys(K.provider_sources).sort(),Object.keys(P.providers).sort()));
 for(const[m,row]of Object.entries(P.providers)){
  add("core literal original provider "+m,eq(row,OP.providers[m]));
  add("provider full UTF8 source identity "+m,exact(K.provider_sources[m],row.source));
  add("provider actual imports match row and graph "+m,eq(imports(K.provider_sources[m]),row.imports)&&eq(P.graph[m],row.imports));
 }
 for(const d of K.api_declarations){
  add("whole accepted API slice "+d.name,K.provider_sources[d.module].slice(d.start,d.end)===d.text&&exact(d.text,d.declaration_pin));
  add("API original supplier source pin "+d.name,exact(K.provider_sources[d.module],d.source)&&P.providers[d.module].source.git_blob===d.source.git_blob);
 }
 const aliases={accepted49155Ten:["ng_cell","ng_old_inverse","ng_zero_zero_nine_bit"],accepted49155Nine:["five_fifteen_source_boundary","two_four_seventeen_growing_impossible"]};
 for(const[macro,names]of Object.entries(aliases)){
  const used=[...new Set([...S.matchAll(new RegExp(macro+"\\[(\\w+)\\]","g"))].map(m=>m[1]))].sort();
  add("private alias exact called set "+macro,eq(used,names.slice().sort()));
  for(const n of names)add("accepted private declaration exists "+n,K.api_declarations.some(d=>d.name===n&&d.private===true));
 }
 const bt=String.fromCharCode(96);
 add("private Ten defining module and namespace",K.source.includes("let supplier := "+bt+"P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&K.source.includes("let space := "+bt+"Direct196Overflow.BTenEighteenZeroNineReturn"));
 add("private Nine defining module and namespace",K.source.includes("let supplier := "+bt+"P196.Actual196TwoFourteenPZeroAOneNineNineEleven")&&K.source.includes("let space := "+bt+"Actual196TwoFourteenPZeroAOne"));
 add("both private aliases use official mkPrivateNameCore", (K.source.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===2);
 add("public uncons selective open only Slice namespace",K.source.includes("open Actual196FourteenSourceNineReturnSlice\n  (overflow_uncons growing_prefix_frame image_four actual_width_four_positive)")&&K.source.includes("open Actual196BSecondNongrowingRootOneGrowingRestriction\n  (growing_source_balance)"));
 add("consumer139 accepted literal parent rows",Object.keys(CP.providers).length===139&&eq(Object.keys(CP.providers).sort(),Object.keys(PP.providers).sort()));
 for(const[m,row]of Object.entries(CP.providers))add("consumer complete retained accepted row "+m,eq(row,PP.providers[m]));
 for(const[m,row]of Object.entries(PP.pending_providers))add("consumer retained old pending row "+m,eq(row,CP.pending_providers[m]));
 for(const row of PP.targets)add("former target remains same pending row "+row.module,eq(row,CP.pending_providers[row.module]));
 add("consumer11 pending exact set no promotion",Object.keys(CP.pending_providers).length===11&&Object.entries(CP.pending_providers).every(([m,r])=>r.status==="SOURCE_ONLY_UNCOMPILED"&&!CP.providers[m]));
 add("combined target core row identical",eq(CP.targets[0],P.targets[0]));
 for(const[role,G,a,p,t,n,e]of [["core",P,136,0,1,137,208],["combined",CP,139,11,2,152,233]]){
  const rows={...G.providers,...G.pending_providers,...Object.fromEntries(G.targets.map(x=>[x.module,x]))},mods=Object.keys(rows),pos=new Map(G.topological_order.map((x,i)=>[x,i]));
  add(role+" exact declared graph counts",G.accepted_provider_count===a&&G.pending_provider_count===p&&G.target_count===t&&G.node_count===n&&G.project_import_edges===e);
  add(role+" graph exact complete node keys",mods.length===n&&eq(Object.keys(G.graph).sort(),mods.slice().sort())&&G.topological_order.length===n&&pos.size===n&&mods.every(m=>pos.has(m)));
  let edges=0,ordered=true;for(const[m,r]of Object.entries(rows)){add(role+" node exact import row "+m,eq(G.graph[m],r.imports));for(const d of r.imports){if(d.startsWith("P196.")){edges++;ordered&&=pos.has(d)&&pos.get(d)<pos.get(m);}else ordered&&=["Lean","Std"].includes(d);}}
  add(role+" exact project edges and topological closure",edges===e&&ordered);
  const reached=new Set();function visit(m){if(reached.has(m))return;reached.add(m);for(const d of G.graph[m]||[])if(d.startsWith("P196."))visit(d);}for(const row of G.targets)visit(row.module);
  add(role+" minimal union of targets",reached.size===n&&mods.every(m=>reached.has(m)));
  add(role+" zero native rebuild replay acquisition metadata",G.native_actions===0&&G.accepted_provider_rebuilds===0&&G.accepted_provider_replays===0&&G.object_acquisitions===0);
 }

 const child=CP.targets[1],childEp=child.theorem_endpoints[0],predEp=child.definition_endpoints[0];
 add("consumer direct source/audit pins in combined plan",exact(C.source.body,child.source)&&exact(C.audit.body,child.audit));
 add("consumer actual imports and audit target",eq(imports(T),child.imports)&&eq(imports(TA),[child.module]));
 add("consumer one theorem one predicate",eq([...T.matchAll(/^theorem\s+(\w+)/gm)].map(m=>m[1]),["actual_sixteen_eight_four_zero_four_cases"])&&eq([...T.matchAll(/^def\s+(\w+)/gm)].map(m=>m[1]),["FourCaseLowBranchAt"]));
 const childHeader="theorem actual_sixteen_eight_four_zero_four_cases (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,8,4,0]) : FourCaseLowBranchAt t n d";
 add("consumer complete public type no extra entrance guard",norm(decl(T,"actual_sixteen_eight_four_zero_four_cases"))===norm(childHeader));
 add("consumer full public audit type",norm(TA).includes(norm("#check (@"+childEp+" : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,8,4,0] → "+predEp+" t n d)")));
 add("consumer full predicate signature",norm(TA).includes(norm("#check (@"+predEp+" : Nat → Nat → (Nat → Nat) → Prop)"))&&(TA.match(/#check\b/g)||[]).length===2);
 const pb=defBody(C.parent_source.body,"FiveCaseLowBranchAt"),cb=defBody(C.source.body,"FourCaseLowBranchAt");
 add("complete frozen parent definition",pb===C.parent_definition.trimEnd()&&cb===C.definition.trimEnd());
 const expectedBody=pb.replace("RestrictedLowBranchSeventhAt t n d ∧","FiveCaseLowBranchAt t n d ∧")+" ∧\n      b+h≤1";
 add("entire parent expanded witness body literal with only new conjunct and bound",cb===expectedBody);
 add("entire old predicate explicitly retained",norm(cb).startsWith(norm("FiveCaseLowBranchAt t n d ∧ ∃ (u v w : Nat → Nat) (R J b h : Nat),")));
 add("entire expanded predicate audit equality rfl",norm(TA).includes(norm("example (t n : Nat) (d : Nat → Nat) : "+predEp+" t n d = ("+cb+") := rfl"))&&(TA.match(/\bexample\b/g)||[]).length===1);
 add("consumer source/audit all theorem+predicate axiom endpoints",eq([...T.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[childEp,predEp])&&eq([...TA.matchAll(/^#print axioms\s+(\S+)/gm)].map(m=>m[1]),[childEp,predEp]));
 const nt=norm(T),obStart=nt.indexOf("obtain⟨_old,"),obEnd=nt.indexOf("⟩:=parent",obStart),exStart=nt.indexOf("exact⟨parentKeep,"),exEnd=nt.indexOf("⟩",exStart);
 const fields=nt.slice(obStart+"obtain⟨".length,obEnd).split(","),constructed=nt.slice(exStart+"exact⟨".length,exEnd).split(",");
 add("one parent selection before preservation", (nt.match(/actual_sixteen_eight_four_zero_five_casestndcanhead/g)||[]).length===1&&nt.includes("haveparentKeep:=parent"));
 add("same complete witness constructor retains each old field exactly once",fields[0]==="_old"&&eq(constructed,["parentKeep",...fields.slice(1),"upperBit"]));
 add("exact old witness time widths maps ports and cut entries retained",fields.includes("canX")&&fields.includes("mapsX")&&fields.includes("cutX5")&&fields.includes("roomJ")&&fields.includes("priorBit")&&fields.includes("lowerBit"));
 add("core exclusion consumes same X at same t-7 J",nt.includes(norm("actual_four_nine_fifteen_five_sixteen_impossible (t-7) J x (by omega) canX bad")));
 add("prior width8 supplies core ownwidth6",norm(cb).includes(norm("8≤J"))&&norm(decl(S,names[2])).includes(norm("(room : 6≤L)")));
 add("new bit bound uses b/h bits and earlier coupled sum",nt.includes("haveb1:b=1:=byomega")&&nt.includes("haveh1:h=1:=byomega")&&nt.includes("havee0:e=0:=byomega")&&nt.includes(norm("simpa only [b1,e0,h1] using headX5")));
 add("no existential reselection in consumer",!/\b(Classical\.choose|Exists\.choose|previous_columns|actual_nongrowing_four_relation)\b/.test(T));
 const blocks={ngA:S.slice(S.indexOf("private theorem two_four_seventeen_twelve_seven_nongrowing_source"),S.indexOf("theorem actual_two_four_seventeen_twelve_seven_impossible")),ngB:S.slice(S.indexOf("private theorem four_nine_fifteen_five_sixteen_nongrowing_source"),S.indexOf("theorem actual_four_nine_fifteen_five_sixteen_impossible"))};
 const profiles={ngA:{out:[2,4,17,12,7],source:[1,2,8,16,3],low:[0,0,0,1,0],far:[0,0,1,0,0]},ngB:{out:[4,9,15,5,16],source:[2,4,17,12,7],low:[0,0,1,1,0],far:[0,1,1,0,1]}};
 for(const[k,pr]of Object.entries(profiles)){
  const b=norm(blocks[k]);let lo=0,hi=0;
  for(let i=0;i<5;i++){
   add(k+" physical cell "+i,b.includes(norm("accepted49155Ten[ng_cell] q L "+i+" "+lo+" "+hi+" "+pr.out[i]+" ad"))&&b.includes(norm("change q "+i+"="+pr.source[i]+" at h"+i)));
   if(i<4)add(k+" outgoing physical carry indices "+i,b.includes(norm("change carry q (L-"+(i+1)+")="+pr.far[i]+" at f"+(i+1)))&&b.includes(norm("change carry q "+(i+1)+"="+pr.low[i]+" at l"+(i+1))));
   if(pr.out[i]!==9)add(k+" old inverse admissible domain "+i,pr.out[i]>=1&&pr.out[i]<=17&&pr.out[i]!==9&&lo<2&&b.includes(norm("(q "+i+") "+lo+" "+hi+" "+pr.out[i]+" (carry q "+(i+1)+") (carry q (L-"+(i+1)+")) cell"+i)));
   lo=pr.low[i];hi=pr.far[i];
  }
 }
 add("exceptional9 API destructures source low far",norm(blocks.ngB).includes(norm("obtain ⟨h1,l2,f2⟩ := accepted49155Ten[ng_zero_zero_nine_bit] (q 1) (carry q 2) (carry q (L-2)) 1 (by decide) cell1")));

 add("128163 own positive clock is derived",norm(S).includes(norm("have positive := actual_width_four_positive t L d (by omega) can"))&&norm(S).includes(norm("actual_head_one_growing_predecessor t L d positive (by omega) can first")));
 add("128163 growing own source width is K+1=L",norm(S).includes(norm("have width : K+1=L := by simpa [nextWidth,one] using next"))&&norm(S).includes(norm("growing_prefix_frame 1 [2,8,16,3] q K ad (by change 5≤K; omega) one image5")));
 add("all three image5 maps use same fourth index", (norm(S).match(/rw\[image4,maps4\(byomega\),fifth\]/g)||[]).length===3);
 add("2417127 uses accepted arbitrary fourth G exclusion at12",norm(S).includes(norm("(accepted49155Nine[two_four_seventeen_growing_impossible] 12)")));
 add("2417127 same actual NG transfer",norm(S).includes(norm("actual_nongrowing_four_relation t L 2 4 17 12 d (by omega) can head4 mode"))&&norm(S).includes(norm("actual_one_two_eight_sixteen_three_impossible (t-1) K x (by omega) canX source5")));
 add("4915516 predecessor selected once", (norm(S).match(/ZeroGapASecondActual.previous_columnstLdpositivecan/g)||[]).length===1);
 add("4915516 NG uses its same selected row",norm(S).includes(norm("have width : K=L := by simpa [nextWidth,zero] using next"))&&norm(S).includes(norm("actual_two_four_seventeen_twelve_seven_impossible (t-1) K x (by omega) canX source5")));
 add("4915516 G frame has required five columns",norm(S).includes(norm("have sourceRoom : 5≤K := by omega"))&&norm(S).includes(norm("growing_prefix_frame 4 [9,15,5,16] q K ad sourceRoom one image5")));
 add("first G balances preserve incoming normalization order",norm(S).includes(norm("growing_source_balance 1 1 1 a z w"))&&norm(S).includes(norm("growing_source_balance 1 7 z b w r"))&&norm(S).includes(norm("rw [low1,low2,source2] at hv3"))&&norm(S).includes(norm("rw [low1,low2] at hv4")));
 add("sixteen scalar retains actual reverse carry and last emission",norm(decl(S,"sixteen_three_cell_impossible")).includes(norm("(reverse : SevenColumn.carry a r=z) (sixteen : 16=lowDigit a p+lowDigit (7+9*p) z) (small : lowDigit a r≤3) : False"))&&norm(S).includes(norm("exact sixteen_three_cell_impossible w r u c hw hr hu hc hy4 hv3 small")));
 add("G49155 boundary reuses exact accepted interface",norm(S).includes(norm("accepted49155Nine[five_fifteen_source_boundary] z b w hz hb hw hy2 hv2")));
 add("G49155 carries normalized before fifth comparison",norm(S).includes(norm("rw [low1,low2,source2,rone] at hv3"))&&norm(S).includes(norm("change 5=c%10 at hv3"))&&norm(S).includes(norm("change (c+u)/10=1 at hy4"))&&norm(S).includes(norm("rw [low1,low2,source3] at hv4")));
 add("G4915516 impossible fifth bound uses both u bits",norm(S).includes(norm("change 16=(d+1)%10+(15+u)%10 at hv4"))&&norm(S).includes(norm("rcases (show u=0 ∨ u=1 by omega) with rfl | rfl <;> decide"))&&norm(S).includes(norm("have leftBound := Nat.mod_lt (d+1) (by decide : 0<10)")));
 const runScalar=new Function(I.scalar_checker_source.replace("export function runScalarReview","function runScalarReview")+";return runScalarReview;")();
 const sc=runScalar();
 add("independent NG4915516 original-equation unique row",eq(sc.ng4915516,[{source:[2,4,17,12,7],low:[0,0,1,1,0],far:[0,1,1,0,1]}]));
 add("independent NG2417127 original-equation unique row",eq(sc.ng2417127,[{source:[1,2,8,16,3],low:[0,0,0,1,0],far:[0,0,1,0,0]}]));
 add("independent G128163 no local profiles",sc.g128163.length===0);
 add("independent G4915516 no local profiles",sc.g4915516.length===0);
 add("independent G49155 both terminal branches retained",eq(sc.g49155,[{source:[13,5,9,15],low:[1,0,0,1],far:[0,1,1,0]},{source:[13,5,9,15],low:[1,0,0,1],far:[0,1,1,1]}]));
 add("scalar16 complete152 domain and five legal penultimate states",sc.domains.scalar16_assignments===152&&sc.scalar16.length===5&&sc.scalar16_counterexamples.length===0);
 add("neutral nine penultimate state retained",sc.scalar16.some(x=>x.a===9&&x.p===0&&x.z===0&&x.r===0&&x.reverse_digit===9));
 add("all reverse digits too large for next emission3",sc.scalar16.every(x=>[8,9].includes(x.reverse_digit)&&x.contradicts_small));
 add("fifth upper bound15 over all38 d,u pairs",sc.fifths.length===38&&sc.fifths.every(x=>x.y<=15)&&eq(sc.possible_fifths,[5,6,7,8,9,10,11,12,13,14,15]));
 add("only101 removed from exact previous five cases",sc.removed.length===1&&eq([sc.removed[0].b,sc.removed[0].e,sc.removed[0].h],[1,0,1])&&eq(sc.removed[0].prefix,[4,9,15,5,16]));
 add("four remaining correlated assignments",eq(sc.remaining.map(x=>[x.b,x.e,x.h]),[[0,1,0],[0,1,1],[1,0,0],[1,1,0]]));
 add("four remaining full prefixes",eq(sc.remaining.map(x=>x.prefix),[[4,14,14,11,1],[4,14,14,11,5],[4,9,15,5,11],[4,14,14,15,11]]));
 add("full native/replay/object boundaries",I.native_actions===0&&I.accepted_replays===0&&I.provider_object_reads===0&&K.native_actions===0&&C.native_actions===0);
 return{schema:"p196.4915516-four-cases.independent-checks.v1",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,witness_fields:fields,constructor_fields:constructed,scalar_result:sc,native_actions:0,accepted_provider_replays:0,object_reads:0,global_graph_evaluations:0};
}
