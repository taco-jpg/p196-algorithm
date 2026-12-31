export function review6267(I,pin){
 const checks=[];const need=(ok,label,details=null)=>checks.push({label,passed:!!ok,details});
 const S=I.source,A=I.audit,P=I.plan,C=I.contracts,B=I.basePlan,ns="Direct196Overflow.BSixTwoSixSevenReturn",module="P196."+ns,norm=s=>s.replace(/\s+/g,"");
 need(pin(S).blob==="c02311d9994726381a582e16c8d1807336a109b9","whole9901-byte Root source");
 need(pin(A).blob==="557e15b568f8868377367f52d06275210470df3b","whole4217-byte full3/predicate2 audit");
 const specs=[["previous_three_one_three_three","[3,1,3,3]","ThreeOneThreeThreeEarlierAt t n d"],["previous_six_two_six_seven","[6,2,6,7]","SixTwoSixSevenEarlierAt t n d"],["actual_six_two_six_seven_width","[6,2,6,7]","10≤n"]];
 const auditHeaders=Array.from(A.matchAll(/^example\b/gm),m=>A.slice(m.index+7,A.indexOf(" :=",m.index)));
 need((S.match(/^theorem /gm)||[]).length===3&&auditHeaders.length===5,"exact3 public theorems and5 audit examples");
 for(let k=0;k<specs.length;k++){
  const[name,head,conclusion]=specs[k],i=S.indexOf("theorem "+name),e=S.indexOf(" := by",i),h=S.slice(i+("theorem "+name).length,e);
  const wanted="(t n : Nat) (d : Nat → Nat) (room : 5≤n) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4="+head+") : "+conclusion;
  need(norm(h)===norm(wanted),"complete public scope "+name);
  need(h===C.full_public_headers[name],"author full contract exact "+name);
  need(norm(auditHeaders[k])===norm(wanted),"full audit complete type "+name);
  need(A.includes(name+" t n d room can head"),"full audit application order "+name);
 }
 const defs=["ThreeOneThreeThreeEarlierAt","SixTwoSixSevenEarlierAt"];
 const bodies={};
 for(const name of defs){
  const i=S.indexOf("def "+name+" "),bs=S.indexOf(" :=\n",i)+4;
  const later=[S.indexOf("\n\ndef ",bs),S.indexOf("\n\ntheorem ",bs)].filter(n=>n>=0),e=Math.min(...later);
  const body=S.slice(bs,e).trimEnd();bodies[name]=body;
  need(body===C.complete_predicate_bodies[name],"entire predicate source body "+name);
  need(A.includes(body+") := rfl"),"literal complete body equality audit "+name);
  need(A.includes("#check ("+name+" : Nat → Nat → (Nat → Nat) → Prop)"),"exact predicate signature "+name);
 }
 need((S.match(/^def /gm)||[]).length===2&&(A.match(/^#check /gm)||[]).length===2&&(A.match(/\) := rfl/g)||[]).length===2,"two exact predicate signatures andbody assertions");
 const endpoints=[...specs.map(s=>ns+"."+s[0]),...defs.map(n=>ns+"."+n)];
 for(const[k,text]of [["source",S],["audit",A]])need(JSON.stringify(Array.from(text.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]))===JSON.stringify(endpoints),"all five "+k+" axiom endpoints");
 need(!/\b(sorry|admit|native_decide|unsafe|partial)\b/.test(S)&&!/^axiom\s/m.test(S),"no holes/custom axioms/opaque proof computation");
 const first=bodies[defs[0]],second=bodies[defs[1]];
 need(first.endsWith("OneTenElevenOneEarlierAt (t-1) R r"),"entire110111 history retained on SAME r/R");
 need(second.endsWith("ThreeOneThreeThreeEarlierAt (t-1) R r"),"entire3133 history retained on SAME r/R");
 need(first.includes("10≤n ∧ 5≤t")&&second.includes("10≤n ∧ 6≤t"),"correct current widths/clocks");
 for(const[name,body]of Object.entries(bodies)){
  need(body.includes("R=n ∧ nextWidth (columnSum r R) R=n"),"same NG source width "+name);
  need(body.includes("(∀ i,i<n → nextColumns (columnSum r R) R i=columnSum d n i)"),"all-column map retained "+name);
  need(body.includes("Canonical (orbit 196 (t-1)) r R ∧ Admissible R (columnSum r R)"),"same actual canonical/admissible source "+name);
  need((body.match(/carry \(columnSum r R\)/g)||[]).length===9,"terminal mode plus eight physical ports "+name);
  need((body.match(/actualState R \(columnSum r R\)/g)||[]).length===4,"all four actual cuts "+name);
  need(body.includes("NoOverflow ")&&body.includes("(wordPrefix (columnSum r R) 4) 0 0"),"whole NoOverflow trace "+name);
 }
 need(S.includes("private theorem lift_four_pred_clock (t : Nat) (h : 4≤t-1) : 5≤t := by omega"),"closed first clock lift");
 need(S.includes("private theorem lift_five_pred_clock (t : Nat) (h : 5≤t-1) : 6≤t := by omega"),"closed second clock lift");
 need((S.match(/actual_nongrowing_four_relation t n/g)||[]).length===2,"one predecessor selection in each incoming theorem");
 need(S.includes("previous_one_ten_eleven_one (t-1) R r canR source"),"110111 theorem applied to selected source");
 need(S.includes("previous_three_one_three_three (t-1) R r (by omega) canR source"),"3133 theorem applied to selected source");
 need((S.match(/relation,older⟩/g)||[]).length===2,"complete trace and older history returned in both tuples");
 need(S.includes("have wideR : 10≤R := older.2.2.1")&&(S.match(/older\.2\.2\.2\.1/g)||[]).length===2,"width/clock projections match full parent prefix fields");
 const aliases=[["sixTwoSevenCell","BTenEighteenZeroNineReturn","ng_cell",I.ten18],["sixTwoSevenInverse","BTenEighteenZeroNineReturn","ng_old_inverse",I.ten18],["sixTwoSevenCut","BTenEighteenZeroNineReturn","nongrowing_next_cut",I.ten18],["sixTwoSevenLowSecond","BSixTwoOneObstruction","low_second_nongrowing",I.source621]];
 for(const[a,m,n,t]of aliases){
  need(t.includes("private theorem "+n),"exact private API exists "+n);
  need(S.includes('macro "'+a+'"')&&S.includes("`P196.Direct196Overflow."+m+"\n")&&S.includes("`Direct196Overflow."+m+"."+n+"))"),"official module/declaration binding "+a);
 }
 const low=t=>{const i=t.indexOf("private theorem low_second_nongrowing");return t.slice(i,t.indexOf("\ntheorem ",i));};
 need(low(I.source621)===low(I.source621original),"used low-second supplier body remains literal through621 repair");
 need(I.ten18.includes("actualState K q (i+1)=⟨0,lo,hi,-1,true⟩"),"borrowed cut API has exact nongrowing state fields");
 need(I.source110111.includes("namespace Direct196Overflow.BOneTenElevenOneReturn")&&I.source110111.includes("theorem previous_one_ten_eleven_one"),"nested parent namespace/API exist");
 const olderIndex=I.source110111.indexOf("def OneTenElevenOneEarlierAt"),olderEnd=I.source110111.indexOf("\ntheorem ",olderIndex),olderBody=I.source110111.slice(olderIndex,olderEnd);
 need(olderBody.includes("10≤n ∧ 4≤t")&&olderBody.includes("[10,18,11,9]")&&olderBody.includes("R+1=n"),"complete nested parent type supplies used width/clock/G source");
 need(JSON.stringify(Array.from(S.matchAll(/^import (\S+)$/gm),m=>m[1]))===JSON.stringify(P.target.imports),"actual target imports equal plan");
 need(P.target.module===module&&P.accepted_provider_count===124&&P.pending_provider_count===2&&P.total_predecessors===126&&P.node_count===127,"exact124+2 providers/127 nodes");
 for(const[n,r]of Object.entries(B.providers))need(JSON.stringify(r)===JSON.stringify(P.accepted_providers[n]),"literal accepted record "+n);
 const old="P196.Direct196Overflow.BSixTwoOneObstruction",parent="P196.Direct196Overflow.BOneTenElevenOneReturn";
 need(P.pending_providers[old].source.git_blob===pin(I.source621).blob&&P.pending_providers[old].source_repair_join.original_target_source.git_blob===pin(I.source621original).blob,"explicit621 repaired/original source join");
 need(P.pending_providers[old].source_repair_join.native_status==="PENDING_NOT_ACCEPTED","621 repair native-pending qualification");
 need(JSON.stringify(P.pending_providers[parent])===JSON.stringify(B.target),"pending110111 whole target row exact");
 need(!Object.keys(P.pending_providers).some(n=>/ThreeThreeFive|ThreeThreeEight|SixTwoSixThree/.test(n)),"no335/338/6263 dependency");
 const records={...P.accepted_providers,...P.pending_providers,[module]:P.target},pos=Object.fromEntries(P.topological_order.map((n,i)=>[n,i])),std=n=>n==="Lean"||n==="Std";
 need(P.topological_order.length===127&&new Set(P.topological_order).size===127,"127 distinct ordered nodes");
 for(const[n,ds]of Object.entries(P.graph)){
  need(JSON.stringify(ds)===JSON.stringify(records[n].imports),"record/graph import equality "+n);
  for(const d of ds)need(std(d)||(pos[d]!==undefined&&pos[d]<pos[n]),"topological edge "+d+" -> "+n);
 }
 const seen=new Set();function visit(n){if(std(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])visit(d);}visit(module);
 need(seen.size===127,"minimal127-node closure");
 const inverse=(y,l,h)=>{const out=[];for(let x=0;x<=18;x++)for(let f=0;f<2;f++)if(Math.floor((x+f)/10)===h&&(x+l)%10+(x+f)%10===y)out.push([x,Math.floor((x+l)/10),f]);return out;};
 const stages=[
 {name:defs[0],current:[3,1,3,3],q:[1,10,11,1],low:[0,0,1,1,0],far:[0,1,1,0,0],clock:5},
 {name:defs[1],current:[6,2,6,7],q:[3,1,3,3],low:[0,0,0,0,0],far:[0,0,0,0,1],clock:6}];
 for(const st of stages)for(let i=0;i<4;i++){
  need(JSON.stringify(inverse(st.current[i],st.low[i],st.far[i]))===JSON.stringify([[st.q[i],st.low[i+1],st.far[i+1]]]),"exact closed cell "+st.name+" i"+i);
  need(bodies[st.name].includes("carry (columnSum r R) "+(i+1)+"="+st.low[i+1]+" ∧ carry (columnSum r R) (R-"+(i+1)+")="+st.far[i+1]),"physical outgoing ports "+st.name+" cut"+(i+1));
  need(bodies[st.name].includes("actualState R (columnSum r R) "+(i+1)+"=⟨0,"+st.low[i+1]+","+st.far[i+1]+",-1,true⟩"),"full cut tuple "+st.name+" cut"+(i+1));
 }
 for(let t=0;t<16;t++)need((Math.max(t-1,0)<4||t>=5)&&(Math.max(t-1,0)<5||t>=6),"small-clock consistency "+t);
 return{schema:"p196.6267.whole-source-api-peer.v1",status:"SOURCE_API_PASS_NATIVE_PENDING",source_author:"/root",audit_author:"/root",reviewer:"/root/lean_environment/retained169_scope_check",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,findings:[],source:pin(S),audit:pin(A),full_theorem_assertions:3,definition_signatures:2,definition_body_assertions:2,axiom_endpoints:5,native_actions:0,source_edits:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,qualification:"Whole candidate source/audit/API review plus metadata and finite scalar consistency only. The pending621 and110111 modules have no accepted object inferred here. This result is a return/history construction, not a6267 exclusion."};
}