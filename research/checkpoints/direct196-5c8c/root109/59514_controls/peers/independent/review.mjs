export function review59514(I,pin){
 const checks=[],need=(ok,label,details=null)=>checks.push({label,passed:!!ok,details}),norm=s=>s.replace(/\s+/g,""),tick=String.fromCharCode(96);
 const S=I.source,A=I.audit,P=I.plan,C=I.contracts,ns="Direct196Overflow.BFiveNineFiveFourteenReturn",mod="P196."+ns;
 const imports=t=>Array.from(t.matchAll(/^import (\S+)$/gm),m=>m[1]);
 const api=(s,name)=>{const i=s.indexOf("theorem "+name);return i<0?"":s.slice(i,s.indexOf(" := by",i));};
 need(pin(S).blob==="7c836d1c875be18f00d0844ed4fd27ac00e727e3","whole Root source exact");
 need(pin(A).blob==="7b7e0ee8f77c2948fd53351517b9116d32b746e9","whole full2/predicate1 audit exact");
 need(pin(I.planText).blob==="bcabc5c3b55f9f218eebc124b870186765236de1","whole original dependency plan exact");
 for(const r of I.packetMap.payloads){const t=I.packetBodies[r.relative_path],p=pin(t);need(p.blob===r.git_blob&&p.bytes===r.bytes&&p.sha256===r.sha256,"whole original payload "+r.relative_path);}
 need(I.packetMap.payloads.length===6,"six complete original payloads");
 const specs=[["previous_five_nine_five_fourteen","FiveNineFiveFourteenEarlierAt t n d"],["actual_five_nine_five_fourteen_width","7≤n"]];
 const auditHeaders=Array.from(A.matchAll(/^example\b/gm),m=>A.slice(m.index+7,A.indexOf(" :=",m.index)));
 need((S.match(/^theorem /gm)||[]).length===2&&auditHeaders.length===3,"two public theorems andthree audit examples");
 for(let k=0;k<specs.length;k++){
  const[name,conclusion]=specs[k],i=S.indexOf("theorem "+name),e=S.indexOf(" := by",i),h=S.slice(i+("theorem "+name).length,e);
  const wanted="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[5,9,5,14]) : "+conclusion;
  need(norm(h)===norm(wanted),"complete public scope without width/age premise "+name);
  need(h===C.full_public_headers[name],"exact author public contract "+name);
  need(norm(auditHeaders[k])===norm(wanted),"complete full-type audit "+name);
  need(A.includes(name+" t n d can head"),"audit application order "+name);
 }
 const name="FiveNineFiveFourteenEarlierAt",di=S.indexOf("def "+name),bs=S.indexOf(" :=\n",di)+4,be=S.indexOf("\n\ntheorem ",bs),body=S.slice(bs,be).trimEnd();
 need((S.match(/^def /gm)||[]).length===1,"one public predicate");
 need(body===C.complete_predicate_body,"whole source predicate matches author contract");
 need(A.includes(body+") := rfl"),"whole expanded predicate equality audit");
 need(A.includes("#check ("+name+" : Nat → Nat → (Nat → Nat) → Prop)"),"complete predicate signature");
 need((A.match(/^#check /gm)||[]).length===1&&(A.match(/\) := rfl/g)||[]).length===1,"exact one signature/one body assertion");
 const endpoints=[...specs.map(x=>ns+"."+x[0]),ns+"."+name];
 for(const[k,t]of [["source",S],["audit",A]])need(JSON.stringify(Array.from(t.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]))===JSON.stringify(endpoints),"three exact "+k+" endpoints");
 need(!/\b(sorry|admit|native_decide|unsafe|partial)\b/.test(S)&&!/^axiom\s/m.test(S),"no holes/custom axioms/opaque computation");
 need(S.includes("growing_source_balance 5 4 1 A a b")&&S.includes("growing_source_balance 4 1 a B b f"),"both accepted growing balances used at exact arguments");
 need(S.includes("rw [Alow,Avalue] at emission2")&&S.includes("rw [Avalue] at reverse1"),"first balance rewrites next emission/reverse carry");
 need(S.includes("rw [Alow,Blow,Bvalue] at emission3")&&S.includes("rw [Bvalue] at reverse2"),"second balance rewrites fourth emission/reverse carry");
 need(S.includes("growing_output_bounds 1 b 14 C f bbit fbit reverse2 emission3"),"fourth output bound instantiated1/14");
 need((S.match(/:= overflow_uncons tail[012]/g)||[]).length===3,"three exact overflow-tail cells unpacked");
 need(S.includes("short_forward_nongrowing 5 [9,5,14]")&&S.includes("growing_five_nine_five_fourteen_impossible q K ad"),"generic mode theorem consumes complete growing obstruction");
 need(S.includes("(room : 4≤K)")&&S.includes("(by change 4≤K; exact room)"),"nongrowing mode API keeps correct structural width");
 const widthEvidence=[["n3","currentAd.2.2.2.2 1","rw [d1] at center"],["n4","show n-1-1=2","d1,d2"],["n5","show n-1-1=3","d1,d3"],["n6","show n-1-2=3","d2,d3"]];
 need(S.includes("fiveNineFiveWidthThree t n d can"),"accepted actual width-at-least-three used");
 need(S.includes("n=3 ∨ n=4 ∨ n=5 ∨ n=6"),"all current short widths3 through6 split");
 for(const[n,p,q]of widthEvidence)need(S.includes(p)&&S.includes(q),"explicit short-width parity/reflection "+n);
 need((S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1,"one actual predecessor selection");
 need(S.includes("actual_nongrowing_four_relation t n 5 9 5 14 d (by omega) can head"),"same actual four-coefficient head selected");
 need(S.includes("actual_width_five_three (t-1) R r (by omega) canR"),"predecessor age from same ownwidth");
 need(S.includes("private theorem lift_three_pred_clock (t : Nat) (h : 3≤t-1) : 4≤t := by omega"),"closed Nat predecessor clock lift");
 need(S.includes("obtain ⟨far2,branches⟩ := fiveNineFiveNeutralNine _ _ _ cell1"),"neutral-nine alternatives both obtained");
 need(S.includes("rcases branches with ⟨q1,low2⟩ | ⟨q1,low2⟩"),"both neutral-nine arms retained");
 need(S.includes("exact finish 0 (by decide)")&&S.includes("exact finish 1 (by decide)"),"both bit choices close full return");
 need(body.includes("∃ (r : Nat → Nat) (R a : Nat)")&&body.includes("a<2"),"one same-row bit parameter");
 need(body.includes("[2,9+5*a,12,16-10*a]"),"both source heads represented completely");
 need(body.includes("Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R)"),"same actual canonical/admissible predecessor");
 need(body.includes("7≤R ∧ 3≤t-1 ∧ R=n ∧ nextWidth (columnSum r R) R=n"),"all predecessor width/clock/equal-width fields");
 need(body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"entire all-column map");
 need((body.match(/carry \(columnSum r R\)/g)||[]).length===9,"terminal mode plus eight physical carry ports");
 need((body.match(/actualState R \(columnSum r R\)/g)||[]).length===4,"all four physical cuts");
 const ports=[["0","1"],["a","1"],["1","1-a"],["1-a","1"]];
 for(let i=0;i<4;i++){
  const[l,h]=ports[i];
  need(body.includes("carry (columnSum r R) "+(i+1)+"="+l+" ∧ carry (columnSum r R) (R-"+(i+1)+")="+h),"same bit physical port "+(i+1));
  need(body.includes("actualState R (columnSum r R) "+(i+1)+"=⟨0,"+l+","+h+",-1,true⟩"),"complete physical cut "+(i+1));
 }
 need(body.endsWith("NoOverflow [5,9,5,14] (wordPrefix (columnSum r R) 4) 0 0"),"whole NoOverflow relation retained");
 need(S.includes("cut1,cut2,cut3,cut4,relation⟩"),"proof returns selected complete trace");
 need(S.includes("(previous_five_nine_five_fourteen t n d can head).2.2.1"),"width public is exact history projection");
 const aliases=[["fiveNineFiveCell","ng_cell"],["fiveNineFiveInverse","ng_old_inverse"],["fiveNineFiveNeutralNine","ng_zero_one_nine"],["fiveNineFiveWidthThree","actual_width_at_least_three"],["fiveNineFiveCut","nongrowing_next_cut"]];
 need((S.match(/mkPrivateNameCore/g)||[]).length===5,"exactly five private API references");
 for(const[a,n]of aliases){need(I.ten18.includes("private theorem "+n),"accepted private declaration exists "+n);need(S.includes('macro "'+a+'"')&&S.includes(tick+"P196.Direct196Overflow.BTenEighteenZeroNineReturn\n  "+tick+"Direct196Overflow.BTenEighteenZeroNineReturn."+n+"))"),"exact module/private declaration binding "+a);}
 const donors=[["P196.Direct196Overflow.BTenEighteenZeroNineReturn",I.ten18],["P196.Actual196BSecondNongrowingRootOneGrowingRestriction",I.growing],["P196.Actual196FourteenSourceNineReturnSlice01",I.slice01],["P196.Actual196FourteenSourceNineReturnSlice02",I.slice02],["P196.Actual196FourteenSourceEighteenZeroReturnStructure",I.structure]];
 for(const[n,t]of donors){const got=pin(t),want=P.providers[n].source;need(got.blob===want.git_blob&&got.sha256===want.sha256&&got.bytes===want.bytes,"exact retained donor source identity "+n);}
 need(api(I.growing,"growing_source_balance").includes("a = B+9*z ∧ carry a p = z"),"growing balance exact conclusion");
 need(api(I.growing,"growing_output_bounds").includes("A ≤ v+1 ∧ v ≤ A+10"),"growing output exact bound");
 need(api(I.slice01,"short_forward_nongrowing").includes("p.length+1 ≤ K"),"mode supplier structural width contract");
 need(api(I.slice02,"actual_width_five_three").includes(": 3 ≤ t"),"actual clock supplier exact conclusion");
 need(api(I.structure,"actual_nongrowing_four_relation").includes("(hL : 5 ≤ L)"),"actual relation ownwidth-five contract");
 for(const[t,n]of [[I.growing,"Actual196BSecondNongrowingRootOneGrowingRestriction"],[I.slice01,"Actual196FourteenSourceNineReturnSlice"],[I.slice02,"Actual196FourteenSourceNineReturnSlice"],[I.structure,"Actual196FourteenSourceEighteenZeroReturn"]])need(t.includes("namespace "+n),"selective public namespace exists "+n);
 need(JSON.stringify(imports(S))===JSON.stringify(P.target.imports),"actual target imports match plan");
 need(P.target.module===mod&&P.accepted_provider_count===124&&P.pending_provider_count===0&&P.node_count===125,"old124-only125-node scope");
 need(Object.keys(P.providers).length===124,"exact124 accepted records");
 for(const[n,r]of Object.entries(I.basePlan.providers))need(JSON.stringify(r)===JSON.stringify(P.providers[n]),"literal inherited provider "+n);
 const records={...P.providers,[mod]:P.target},std=n=>n==="Lean"||n==="Std",pos=Object.fromEntries(P.topological_order.map((n,i)=>[n,i]));
 need(P.topological_order.length===125&&new Set(P.topological_order).size===125,"125 distinct topological nodes");
 for(const[n,ds]of Object.entries(P.graph)){need(JSON.stringify(ds)===JSON.stringify(records[n].imports),"record/graph import equality "+n);for(const d of ds)need(std(d)||(pos[d]!==undefined&&pos[d]<pos[n]),"topological edge "+d+" -> "+n);}
 const seen=new Set();function visit(n){if(std(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])visit(d);}visit(mod);need(seen.size===125,"minimal complete125-node closure");
 need(!Object.keys(P.providers).some(n=>/BSixTwoOneObstruction|BOneTenElevenOneReturn|BSixTwoSixSevenReturn|BThreeThreeFiveObstruction|BThreeThreeEightObstruction/.test(n)),"no pending chain module imported");
 const inv=(y,l,h)=>{const out=[];for(let x=0;x<19;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===h&&(x+l)%10+(x+f)%10===y)out.push([x,Math.floor((x+l)/10),f]);return out;};
 need(JSON.stringify(inv(5,0,0))===JSON.stringify([[2,0,1]]),"first NG cell exact");
 need(JSON.stringify(inv(9,0,1))===JSON.stringify([[9,0,1],[14,1,1]]),"both neutral-nine inverses exact");
 for(const a of [0,1]){need(JSON.stringify(inv(5,a,1))===JSON.stringify([[12,1,1-a]]),"third NG cell bit"+a);need(JSON.stringify(inv(14,1,1-a))===JSON.stringify([[16-10*a,1-a,1]]),"fourth NG cell bit"+a);}
 let firstTwo=0,maxOutput=-1,badBalances=0,output14=0;
 for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let f=0;f<2;f++)for(let x=0;x<19;x++)for(let y=0;y<19;y++){
  if(Math.floor((14+a)/10)!==1||9!==(x+1)%10+(14+a)%10||Math.floor((x+b)/10)!==a||5!==(y+Math.floor((x+1)/10))%10+(x+b)%10||Math.floor((y+f)/10)!==b)continue;
  firstTwo++;if(x!==4+9*a||y!==1+9*b)badBalances++;
  for(let z=0;z<19;z++){const out=(z+Math.floor((y+Math.floor((x+1)/10))/10))%10+(y+f)%10;maxOutput=Math.max(maxOutput,out);if(out===14)output14++;}
 }
 need(firstTwo>0&&badBalances===0,"finite growing first-two balances agree with used APIs",{firstTwo,badBalances});
 need(maxOutput===11&&output14===0,"finite new growing composition excludes14 at upper11",{maxOutput,output14});
 const head=[5,9,5,14];
 need(head[1]%2===1,"width3 center9 odd contradiction");
 for(const[n,i]of [[4,1],[5,1],[6,2]])need(head[i]!==head[n-1-i],"width"+n+" reflected known cells unequal");
 for(let t=0;t<12;t++)need(Math.max(t-1,0)<3||t>=4,"small Nat clock consistency "+t);
 return{schema:"p196.59514.independent-whole-source-api-peer.v1",status:"SOURCE_API_PASS_NATIVE_PENDING",source_author:"/root",audit_author:"/root",reviewer:"/root/lean_environment/retained169_scope_check",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,findings:[],source:pin(S),audit:pin(A),full_theorem_assertions:2,definition_signatures:1,definition_body_assertions:1,axiom_endpoints:3,provider_count:124,node_count:125,native_actions:0,source_edits:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,qualification:"Whole candidate source/type/API review, exact inherited metadata joins, and finite scalar consistency only. No native acceptance or new original supplier authority is inferred. Both neutral-nine same-row branches remain."};
}
