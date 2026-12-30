function review(I,pin){
const checks=[],ck=(id,ok,detail)=>checks.push({id,passed:!!ok,...(detail===undefined?{}:{detail})});
const canon=x=>x===null||typeof x!=="object"?JSON.stringify(x):Array.isArray(x)?"["+x.map(canon).join(",")+"]":"{"+Object.keys(x).sort().map(k=>JSON.stringify(k)+":"+canon(x[k])).join(",")+"}";
const eq=(a,b)=>canon(a)===canon(b),norm=p=>({bytes:p.bytes,sha256:p.sha256,blob:p.git_blob||p.blob}),compact=x=>x.replace(/\s+/g,""),imp=x=>[...x.matchAll(/^import\s+(\S+)\s*$/gm)].map(x=>x[1]),s=k=>I.files[k].content,j=k=>JSON.parse(s(k));
const packet=j("path_map.json"),P=j("dependency_plan.json"),B=j("base_plan.json"),A=j("complete_inputs.json"),source=s("source.lean.txt"),audit=s("audit.lean.txt"),target=P.target.module,ns=target.replace(/^P196\./,"");
for(const[k,p]of Object.entries(I.files))ck("input/"+k,eq(pin(p.content),norm(p)));
ck("source/exact-complete-inputs",A.source===source&&A.audit===audit&&A.plan_text===s("dependency_plan.json")&&A.base_plan_text===s("base_plan.json"));
ck("source/pins",eq(pin(source),norm(P.target.source))&&eq(pin(audit),norm(P.target.audit)));
ck("status/source-only",P.target.object===null&&P.target.status==="SOURCE_ONLY_UNCOMPILED"&&P.native_actions===0&&packet.native_actions===0&&packet.no_high_branch_exclusion===true);
ck("source/imports",eq(imp(source),P.target.imports)&&eq(imp(audit),[target]));
ck("source/no-holes",!/\b(?:sorry|admit|axiom|native_decide|unsafe|implemented_by|trustLevel)\b/.test(source));
ck("source/options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 2000000"));
ck("source/namespace",eq([...source.matchAll(/^namespace (.+)$/gm)].map(x=>x[1]),[ns])&&source.endsWith("end "+ns+"\n"));
ck("source/public-counts",eq([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),["previous_sixteen_seventeen_thirteen_nine"])&&eq([...source.matchAll(/^def (\w+)/gm)].map(x=>x[1]),["SixteenSeventeenThirteenNineEarlierAt"]));
ck("source/private-counts",eq([...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["first_source","second_source","next_far_value","four_four_eight_seven_room"]));
const qualify=x=>x.startsWith("Direct196Overflow.")?x:ns+"."+x,prints=x=>[...x.matchAll(/^#print axioms (\S+)$/gm)].map(x=>qualify(x[1]));
ck("audit/complete-prints",eq(prints(source),P.target.axiom_endpoints)&&eq(prints(audit),P.target.axiom_endpoints)&&P.target.axiom_endpoints.length===2);
const hdr=source.match(/^theorem previous_sixteen_seventeen_thirteen_nine([\s\S]*?) := by/m)[1];
const expected="(t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[16,17,13,9]) : SixteenSeventeenThirteenNineEarlierAt t n d";
ck("api/no-extra-entry-premise",compact(hdr)===compact(expected));
ck("audit/full-theorem-type",compact(audit).includes(compact("#check (@"+ns+".previous_sixteen_seventeen_thirteen_nine : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[16,17,13,9] → "+ns+".SixteenSeventeenThirteenNineEarlierAt t n d)")));
ck("audit/full-predicate-signature",compact(audit).includes(compact("#check (@"+ns+".SixteenSeventeenThirteenNineEarlierAt : Nat → Nat → (Nat → Nat) → Prop)")));
const body=source.match(/^def SixteenSeventeenThirteenNineEarlierAt[^\n]*:=\n([\s\S]*?)\n\ntheorem /m)[1],ab=audit.match(/SixteenSeventeenThirteenNineEarlierAt t n d =\n  \(([\s\S]*?)\) := rfl/m)[1];
ck("audit/whole-expanded-body",compact(body)===compact(ab)&&(audit.match(/^example\b/gm)||[]).length===1&&(audit.match(/^#check\b/gm)||[]).length===2);
ck("predicate/shared-binders",(body.match(/∃/g)||[]).length===1&&body.includes("∃ (r s : Nat → Nat),")&&!/\b(?:R|S|K)\b/.test(body));
const required=["Canonical (orbit 196 t) d n","wordPrefix (columnSum d n) 4=[16,17,13,9] ∧ 9≤n ∧ 5≤t","Canonical (orbit 196 (t-1)) r n","Canonical (orbit 196 (t-2)) s n","Admissible n (columnSum r n)","Admissible n (columnSum s n)","3≤t-1 ∧ nextWidth (columnSum r n) n=n","3≤t-2 ∧ nextWidth (columnSum s n) n=n","(∀ i,i<n → nextColumns (columnSum r n) n i=columnSum d n i)","(∀ i,i<n → nextColumns (columnSum s n) n i=columnSum r n i)","carry (columnSum r n) n=0","carry (columnSum s n) n=0","wordPrefix (columnSum r n) 4=[8,8,16,14]","wordPrefix (columnSum s n) 4=[4,4,8,7]","NoOverflow [16,17,13,9] (wordPrefix (columnSum r n) 4) 0 0","NoOverflow [8,8,16,14] (wordPrefix (columnSum s n) 4) 0 0","columnSum r n 4≤9","columnSum s n 4≤9","columnSum r n 4=2*columnSum s n 4","columnSum d n 4=4*columnSum s n 4+2","(columnSum s n 4=0 ∨ columnSum s n 4=2 ∨ columnSum s n 4=4)"];
for(const x of required)ck("predicate/"+x,compact(body).includes(compact(x)));
function decl(text,name){const m=new RegExp("^(?:private )?(?:theorem|def) "+name+"\\b","m").exec(text);if(!m)return null;const rest=text.slice(m.index),n=/\n(?:(?:private )?(?:theorem|def|lemma)|namespace|end|#print)\b/.exec(rest.slice(1));return rest.slice(0,n?n.index+2:rest.length);}
const sup=A.suppliers;for(const[m,x]of Object.entries(sup)){ck("supplier/source/"+m,eq(pin(x.source),norm(x.record.source)));ck("supplier/whole-record/"+m,eq(x.record,P.providers[m]));ck("supplier/imports/"+m,eq(imp(x.source),P.providers[m].imports));}
const ten=sup["P196.Direct196Overflow.BTenEighteenZeroNineReturn"].source,high=sup["P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction"].source,bal=sup["P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthBalances"].source,uniq=sup["P196.Actual196BSecondNongrowingRootOneNongrowingUniqueness"].source,rel=sup["P196.Actual196FourteenSourceEighteenZeroReturnStructure"].source,sl1=sup["P196.Actual196FourteenSourceNineReturnSlice01"].source,sl2=sup["P196.Actual196FourteenSourceNineReturnSlice02"].source,base=sup["P196.Foundations.LychrelDigitSums"].source;
const apis=[
["NgCell",ten,"x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1 ∧ a = (x + lo) / 10 ∧ hi = (x + b) / 10 ∧ y + 10 * (a + hi) = 2 * x + lo + b"],
["ng_cell",ten,"(p : Nat → Nat) (L i lo hi y : Nat) (ha : Admissible L p) (hfit : i < L) (hng : carry p L = 0) (hl : carry p i = lo) (hh : carry p (L-i) = hi) (hy : nextColumns p L i = y) : NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1)))"],
["nongrowing_next_cut",ten,"(q : Nat → Nat) (K i lo hi : Nat) (zero : carry q K=0) (low : carry q (i+1)=lo) (high : carry q (K-(i+1))=hi) : actualState K q (i+1)=⟨0,lo,hi,-1,true⟩"],
["actual_room_five_of_three",ten,"(t n a b c : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[a,b,c]) (outer : a≠c) (middle : b≠c) : 5≤n"],
["five_family_head_sixteen_mode",high,"(v w x : Nat) (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (_hK : 4 ≤ K) (hp : wordPrefix (nextColumns q K) 4 = [16,v,w,x]) : DecimalDigits.carry q K = 0"],
["five_family_eight_eight_high_growing_impossible",bal,"(v w : Nat) (hv : 11 ≤ v) (s : List Nat) (h : OverflowTail [8,v,w] s 17 1 1) : False"],
["nongrowing_inverse_unique",uniq,"(v a x y z : Nat) (hv : 1 ≤ v) (hV : v ≤ 17) (hne : v ≠ 9) (ha : a < 19) (hx : x < 2) (hz : z < 2) (hc : carry a z = y) (he : v = lowDigit a x + lowDigit a z) : a = 10*y+(v-x)/2 ∧ z = (v-x)%2 ∧ carry a x = y"],
["actual_nongrowing_four_relation",rel,"∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧ nextWidth (columnSum e K) K = L ∧ (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧ DecimalDigits.carry (columnSum e K) K = 0 ∧ NoOverflow [u,v,w,x] (wordPrefix (columnSum e K) 4) 0 0"],
["actual_width_five_three",sl2,"(t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hd : Canonical (orbit 196 t) d L) : 3 ≤ t"],
["folded_carry_transition",base,"carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"],
["Admissible",base,"0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧ (∀ i, i < L → q i = q (L - 1 - i)) ∧ (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"]];
for(const[n,txt,expected]of apis){const d=decl(txt,n);ck("api/contract/"+n,!!d&&compact(d).includes(compact(expected)));}
ck("api/second-mode-scope",compact(decl(sl1,"short_forward_nongrowing")).includes(compact("(hdead : ∀ s, OverflowTail p s (v+9) 1 1 → False)"))&&source.includes("(five_family_eight_eight_high_growing_impossible 16 14 (by decide))"));
ck("api/official-private-names",["P196.Direct196Overflow.BTenEighteenZeroNineReturn","Direct196Overflow.BTenEighteenZeroNineReturn","P196.Actual196TwoFourteenOuterOneZeroFiveFamilySixteenHighFourthObstruction","Actual196TwoFourteenOuterOneZero"].every(x=>source.includes(String.fromCharCode(96)+x))&&(source.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===2);
for(const m of source.matchAll(/accepted1617139(Ten|High)\[([A-Za-z0-9_]+)\]/g))ck("api/private-use/"+m[1]+"/"+m[2],decl(m[1]==="Ten"?ten:high,m[2])!==null);

const div=(x,b)=>Math.floor((x+b)/10),digit=(x,b)=>(x+b)%10;
function noOverflow(y){let states=[{source:[],low:[0],high:[0]}],layers=[];for(let i=0;i<y.length;i++){const next=[];for(const p of states)for(let x=0;x<19;x++)for(let z=0;z<2;z++){const lo=p.low[i],hi=p.high[i];if(div(x,z)!==hi||digit(x,lo)+digit(x,z)!==y[i])continue;next.push({source:p.source.concat(x),low:p.low.concat(div(x,lo)),high:p.high.concat(z)});}layers.push({index:i,output:y[i],rows:next});states=next;}return{output:y,layers,rows:states};}
const one=noOverflow([16,17,13,9]),two=noOverflow([8,8,16,14]),wantR={source:[8,8,16,14],low:[0,0,0,1,1],high:[0,0,1,1,0]},wantS={source:[4,4,8,7],low:[0,0,0,0,0],high:[0,0,0,0,0]};
ck("scalar/complete-first-inverse",eq(one.rows,[wantR]));ck("scalar/complete-second-inverse",eq(two.rows,[wantS]));
for(const[tag,q,y]of [["R",wantR,[16,17,13,9]],["S",wantS,[8,8,16,14]]])for(let i=0;i<4;i++){
 ck("scalar/complete-balance/"+tag+"/"+i,y[i]+10*(q.low[i+1]+q.high[i])===2*q.source[i]+q.low[i]+q.high[i+1]);
 const m=source.match(new RegExp("have far"+tag+(i+1)+" := next_far_value \\(columnSum "+tag.toLowerCase()+" n\\) n ([0-9 ]+)\\n"));
 ck("source/full-physical-call/"+tag+"/"+i,!!m&&eq(m[1].trim().split(/\s+/).map(Number),[i,q.low[i],q.high[i],y[i],q.source[i],q.low[i+1],q.high[i+1]]));
 const r=tag.toLowerCase(),state="actualState n (columnSum "+r+" n) "+(i+1)+"=⟨0,"+q.low[i+1]+","+q.high[i+1]+",-1,true⟩";
 ck("predicate/physical-state/"+tag+"/"+i,compact(body).includes(compact(state)));
 ck("predicate/physical-carries/"+tag+"/"+i,compact(body).includes(compact("carry (columnSum "+r+" n) "+(i+1)+"="+q.low[i+1]))&&compact(body).includes(compact("carry (columnSum "+r+" n) (n-"+(i+1)+")="+q.high[i+1])));
}
const invCalls=[...source.matchAll(/nongrowing_inverse_unique (\d+) a\d (\d+) (\d+) z\d/g)].map(m=>m.slice(1).map(Number));
ck("inverse/non-nine-guards",eq(invCalls,[[16,0,0],[17,0,0],[13,0,1],[8,0,0],[8,0,0],[16,0,0],[14,0,0]])&&invCalls.every(([v])=>1<=v&&v<=17&&v!==9));
ck("inverse/neutral-nine-direct",source.includes("simp only [SevenColumn.carry,SevenColumn.lowDigit] at hy3 hv3")&&source.includes("have a3value : a3=14"));
const widths=[{n:5,kind:"reflection",i:1,j:3,left:4,right:7},{n:6,kind:"reflection",i:2,j:3,left:8,right:7},{n:7,kind:"odd-center",i:3,j:3,value:7},{n:8,kind:"carry-collision",i:4,j:4,low:1,far:0}];
for(const x of widths)ck("width/"+x.n,x.kind==="reflection"?x.j===x.n-1-x.i&&x.left!==x.right:x.kind==="odd-center"?x.j===x.n-1-x.i&&x.value%2===1:x.j===x.n-4&&x.low!==x.far);
ck("width/same-source-room",source.includes("four_four_eight_seven_room (columnSum s n) n adS room headS")&&source.includes("change carry (columnSum r n) (n-4)=0 at clash"));
ck("time/same-actual-pair",source.includes("actual_nongrowing_four_relation t n 16 17 13 9 d room can head mode")&&source.includes("actual_nongrowing_four_relation (t-1) n 8 8 16 14 r room canR headR modeR")&&source.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using canS"));
ck("time/derived-only",source.includes("actual_width_five_three (t-1) n r room canR")&&source.includes("actual_width_five_three (t-2) n s room canS'")&&compact(hdr)===compact(expected));
const zeroCells=[];for(let x=0;x<=18;x++)for(let b=0;b<=1;b++)if(div(x,b)===0)zeroCells.push({x,b});
ck("fifth/reverse-zero-bound",zeroCells.every(x=>x.x<=9));
for(const r of ["r","s"])ck("fifth/exact-reverse-equation/"+r,compact(source).includes(compact("change carry (columnSum "+r+" n) (n-4)= (columnSum "+r+" n 4+carry (columnSum "+r+" n) (n-1-4))/10 at reverse")));
const corners=[];for(let S=0;S<=18;S++)for(let R=0;R<=18;R++)for(let D=0;D<=18;D++){if(S%2||R%2||D%2)continue;if(div(S,0)!==0||div(R,1)!==0)continue;if(R!==digit(S,0)+digit(S,0)||D!==digit(R,1)+digit(R,1))continue;corners.push([S,R,D]);}
ck("corner/exact-three",eq(corners,[[0,0,2],[2,4,10],[4,8,18]]));
ck("corner/same-maps",source.includes("(columnSum r n 4) adS (by omega) zeroS lowS4 farS4 (mapsS 4 (by omega))")&&source.includes("(columnSum d n 4) adR (by omega) zeroR lowR4 farR4 (mapsR 4 (by omega))"));
ck("corner/explicit-normalizations",source.includes("change columnSum r n 4+10*(carry (columnSum s n) 5+0)=")&&source.includes("change columnSum d n 4+10*(carry (columnSum r n) 5+0)=")&&source.includes("have evenS := adS.2.2.2.2 4"));
ck("constructor/same-r-s",source.includes("exact ⟨can,head,room9,by omega,r,s,")&&source.includes("⟨canR,adR,clockR,nextR,mapsR,zeroR,headR,noR,")&&source.includes("⟨canS',adS,clockS,nextS,mapsS,zeroS,headS,noS,"));
ck("constructor/eight-cuts",(source.match(/accepted1617139Ten\[nongrowing_next_cut\]/g)||[]).length===8);
ck("plan/151-accepted",Object.keys(P.providers).length===151&&P.provider_count===151&&P.accepted_provider_count===151&&P.pending_provider_count===0);
for(const[m,p]of Object.entries(P.providers)){ck("plan/literal-row/"+m,eq(p,B.providers[m]));ck("plan/accepted-pins/"+m,!!p.source&&!!p.object&&p.object.bytes>0);ck("plan/imports/"+m,eq(P.graph[m],p.imports));ck("plan/binding/"+m,eq(P.provider_bindings[m],B.provider_bindings[m]));}
ck("plan/authority-tables",eq(P.authority_tables,B.authority_tables)&&eq(P.duplicate_execution_correction,B.duplicate_execution_correction)&&P.duplicate_execution_correction.mathematical_credit===0);
ck("plan/historical-qualifiers",P.qualifications.slice(0,7).every((x,i)=>x===B.qualifications[i])&&P.qualifications.some(x=>x.includes("Thirteen older additions"))&&P.qualifications.some(x=>x.includes("no fourth-gate upgrade")));
ck("plan/no-pending-target-import",!(B.target.module in P.providers)&&!P.graph[target].includes(B.target.module)&&eq(P.graph[target],P.target.imports));
const order=P.topological_order,pos=Object.fromEntries(order.map((n,i)=>[n,i]));ck("graph/topology",order.length===152&&new Set(order).size===152&&order.at(-1)===target);
let edges=0;for(const[n,ds]of Object.entries(P.graph))for(const d of ds){if(d.startsWith("P196.")){edges++;ck("graph/edge/"+n+"->"+d,pos[d]<pos[n]);}else ck("graph/root/"+n+"->"+d,d==="Lean"||d==="Std");}
const reached=new Set(),roots=new Set(),active=new Set();let missing=false,cycle=false;function visit(n){if(n==="Lean"||n==="Std"){roots.add(n);return;}if(active.has(n)){cycle=true;return;}if(reached.has(n))return;if(!P.graph[n]){missing=true;return;}active.add(n);reached.add(n);for(const d of P.graph[n])visit(d);active.delete(n);}visit(target);
ck("graph/complete-minimal-closure",!missing&&!cycle&&reached.size===152&&eq([...reached].sort(),Object.keys(P.graph).sort())&&eq([...roots].sort(),["Lean","Std"]));
ck("graph/235-edges",edges===235&&P.project_import_edges===235&&P.p196_graph_nodes===152);
ck("plan/no-provider-native",P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0&&P.object_acquisitions===0);
ck("author/no-independent-credit",j("author_result.json").passed===18&&j("author_result.json").failed===0&&j("author_result.json").independent===false);
ck("author/no-phantom-actions",j("orchestration_record.json").pre_dispatch_events.length===3&&j("orchestration_record.json").native_actions===0);
return{schema:"p196.high1617139.independent-whole-source-checks.v1",passed:checks.filter(x=>x.passed).length,failed:checks.filter(x=>!x.passed).length,checks,computed:{first_ng:one,second_ng:two,width_obstructions:widths,center_triples:corners,reverse_zero_cells:zeroCells},graph:{accepted:151,pending:0,nodes:152,project_edges:235},native_actions:0,accepted_provider_replays:0,source_mutations:0};
}
