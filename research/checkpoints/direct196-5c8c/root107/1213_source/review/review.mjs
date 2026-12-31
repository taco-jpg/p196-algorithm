export function review1213(I,pin){
 const checks=[];const need=(ok,label,details=null)=>checks.push({label,passed:!!ok,details});
 const S=I.source,A=I.audit,P=I.plan,B=I.parentPlan,D=I.addendum;
 const module="P196.Direct196Overflow.BTwelveThirteenThreeFamilyObstruction";
 const ns="Direct196Overflow.BTwelveThirteenThreeFamilyObstruction";
 const endpoint=ns+".actual_twelve_thirteen_three_family_impossible";
 need(pin(S).blob==="5f74f7e4086109c0e0fc205c5b86984266ecc82c","entire Root4301-byte source unchanged");
 need(pin(A).blob==="e65f8d925090d4af6870ddbb9778f0913bcf0b60","entire authored full1 audit identity");
 need((S.match(/^theorem /gm)||[]).length===1,"one public endpoint");
 need((S.match(/^def /gm)||[]).length===0,"no predicate declarations");
 need((S.match(/^private theorem /gm)||[]).length===0,"no supplier proof bodies copied");
 need((S.match(/^macro /gm)||[]).length===4,"four official private aliases");
 need(!/\b(sorry|admit|native_decide|unsafe|partial)\b/.test(S),"no holes or opaque proof computation");
 const head="(t n j : Nat) (d : Nat → Nat) (jbit : j<2) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 3=[12,13,3+9*j]) : False";
 const si=S.indexOf("theorem actual_twelve_thirteen_three_family_impossible"),se=S.indexOf(" := by",si),norm=s=>s.replace(/\s+/g,"");
 need(norm(S.slice(si+"theorem actual_twelve_thirteen_three_family_impossible".length,se))===norm(head),"complete public type has only bit/Canonical/head3");
 const ai=A.indexOf("example "),ae=A.indexOf(" :=",ai);
 need(norm(A.slice(ai+"example ".length,ae))===norm(head),"full audit has the exact public type");
 need(A.includes("t n j d jbit can head"),"full audit passes every parameter in exact order");
 need((A.match(/^example /gm)||[]).length===1&&(A.match(/^#check /gm)||[]).length===0,"full1 audit/no predicate signature checks");
 for(const[k,s]of [["source",S],["audit",A]])need(JSON.stringify(Array.from(s.matchAll(/^#print axioms (\S+)$/gm),m=>m[1]))===JSON.stringify([endpoint]),"single exact "+k+" axiom endpoint");
 const aliases=[["twelveThirteenCell","ng_cell"],["twelveThirteenInverse","ng_old_inverse"],["twelveThirteenWidthThree","actual_width_at_least_three"],["twelveThirteenPrefixFour","prefix_three_four"]];
 need(pin(I.ten18).blob==="2ef975fe4901cfb07027919377b52c6011d4bfca","accepted whole BT18 source identity");
 for(const[a,n]of aliases){
  need(I.ten18.includes("private theorem "+n),"exact old private declaration "+n);
  need(S.includes('macro "'+a+'"')&&S.includes("`P196.Direct196Overflow.BTenEighteenZeroNineReturn\n")&&S.includes("`Direct196Overflow.BTenEighteenZeroNineReturn."+n+"))"),"official exact private-name alias "+a);
 }
 need(S.includes("have room3 := twelveThirteenWidthThree t n d can"),"own-width lower bound uses the correct width-three API");
 need(!S.includes("actual_room_five_of_three"),"outer=third12 corner is not fed to incompatible width-five helper");
 need(S.includes("show n=3 ∨ n=4")&&S.includes("currentAd.2.2.2.2 1")&&S.includes("rw [d1] at center"),"width-three odd middle13 branch present");
 need(S.includes("currentAd.2.2.2.1 1")&&S.includes("rw [show n-1-1=2 by omega,d1,d2] at reflected"),"width-four reflection branch present");
 need((S.match(/actual_nongrowing_four_relation t n/g)||[]).length===1,"one actual nongrowing predecessor selected");
 need(S.includes("(mode_twelve_four 13 (3+9*j) (columnSum d n 3))"),"fixed12 nongrowing mode retains physical arbitrary fourth");
 need(S.includes("have roomR : 5≤R := by omega"),"same-width source fit retained");
 for(const i of [0,1,2])need(S.includes("((maps "+i+" (by omega)).trans d"+i+")"),"physical SAME-row emission at column"+i);
 need(S.includes("cell1 := twelveThirteenCell q R 1 0 0 13"),"second cell has exact low0/far0");
 need(S.includes("cell2 := twelveThirteenCell q R 2 0 1 (3+9*j)"),"third cell has exact low0/far1");
 need(S.includes("show j=0 ∨ j=1")&&S.includes("with j0 | j1"),"both bit branches retained");
 for(const[donor,name,src,git]of [
  ["BThreeThreeFiveObstruction","actual_six_six_eleven_impossible",I.source335,"92d5a2360e4a6c0c98270ff6ddb201256ad236eb"],
  ["BThreeThreeEightObstruction","actual_six_six_sixteen_impossible",I.source338,"807748c9cdc64e86c6e63e0382f8f2a2a609f3e9"]
 ]){
  need(pin(src).blob===git,"whole pending source identity "+donor);
  const i=src.indexOf("theorem "+name),e=src.indexOf(" := by",i);
  need(i>=0&&e>i,"pending public supplier exists "+name);
  const h=src.slice(i,e);
  need(h.includes("(t n : Nat) (d : Nat → Nat)")&&h.includes("(can : Canonical (orbit 196 t) d n)")&&!/\(room|\(clock|\(fourth/.test(h),"complete supplier public contract adds no width/age/fourth "+name);
  need(S.includes(donor+"."+name+" (t-1) R r canR source"),"same canonical witness passed to "+name);
 }
 need(P.target.module===module,"plan target module");
 need(JSON.stringify(Array.from(S.matchAll(/^import (\S+)$/gm),m=>m[1]))===JSON.stringify(P.target.imports),"actual target imports match plan");
 need(P.accepted_provider_count===124&&P.pending_provider_count===3&&P.total_predecessors===127&&P.node_count===128,"exact124+3=127 providers/128 nodes");
 need(Object.keys(P.accepted_providers).length===124&&Object.keys(P.pending_providers).length===3,"actual provider dictionary counts");
 for(const[n,r]of Object.entries(B.accepted_providers))need(JSON.stringify(P.accepted_providers[n])===JSON.stringify(r),"literal old accepted record "+n);
 for(const[n,r]of Object.entries(B.pending_providers))need(JSON.stringify(P.frozen_inherited_pending_providers[n])===JSON.stringify(r),"unchanged frozen pending ancestor "+n);
 need(JSON.stringify(P.frozen_inherited_pending_providers[B.target.module])===JSON.stringify(B.target),"exact frozen338 target appended");
 const changed="P196.Direct196Overflow.BSixTwoOneObstruction",old=P.frozen_inherited_pending_providers[changed],selected=P.pending_providers[changed];
 need(JSON.stringify(D.original_frozen_pending_row)===JSON.stringify(old)&&JSON.stringify(D.selected_pending_row)===JSON.stringify(selected),"explicit repair addendum joins both complete621 rows");
 const noSource=r=>{const c={...r};delete c.source;return c;};
 need(JSON.stringify(noSource(old))===JSON.stringify(noSource(selected)),"only621 source record changed");
 need(old.source.git_blob==="c3c669cf0e0784cdb4a8ef49f1d8a680bfd3658d"&&selected.source.git_blob==="8f6a0ea611aa8f4640d0ba7a6fb641520bc100db","original and repaired621 pins retained");
 need(D.native_acceptance===null&&D.accepted_object===null,"no accepted621 object or receipt imputed");
 for(const[n,r]of Object.entries(P.frozen_inherited_pending_providers))if(n!==changed)need(JSON.stringify(r)===JSON.stringify(P.pending_providers[n]),"other pending record literal "+n);
 const records={...P.accepted_providers,...P.pending_providers,[module]:P.target},pos=Object.fromEntries(P.topological_order.map((n,i)=>[n,i])),std=n=>n==="Lean"||n==="Std";
 need(P.topological_order.length===128&&new Set(P.topological_order).size===128&&Object.keys(P.graph).length===128,"128 distinct topological nodes");
 for(const[n,ds]of Object.entries(P.graph)){
  need(JSON.stringify(ds)===JSON.stringify(records[n].imports),"record/import graph equality "+n);
  for(const d of ds)need(std(d)||(pos[d]!==undefined&&pos[d]<pos[n]),"valid topological edge "+d+" -> "+n);
 }
 const seen=new Set();function visit(n){if(std(n)||seen.has(n))return;seen.add(n);for(const d of P.graph[n]||[])visit(d);}visit(module);
 need(seen.size===128,"minimal128-node closure");
 need(P.native_actions===0&&P.accepted_provider_rebuilds===0&&P.accepted_provider_replays===0,"no native/rebuild/replay actions");
 const solve=(y,l,h)=>{const out=[];for(let x=0;x<=18;x++)for(let b=0;b<2;b++)if(Math.floor((x+b)/10)===h&&(x+l)%10+(x+b)%10===y)out.push([x,Math.floor((x+l)/10),b]);return out;};
 const cells=[[12,0,0,[[6,0,0]]],[13,0,0,[[6,0,1]]],[3,0,1,[[11,1,1]]],[12,0,1,[[16,1,0]]]];
 for(const[y,l,h,want]of cells)need(JSON.stringify(solve(y,l,h))===JSON.stringify(want),"closed inverse consistency "+[y,l,h],{solutions:solve(y,l,h)});
 for(const j of [0,1]){
  need(3+9*j!==13,"width-four reflected coefficients unequal j"+j);
  need(1<=3+9*j&&3+9*j<=17&&3+9*j!==9,"ordinary inverse exact admissible output j"+j);
  need(10+Math.floor((3+9*j)/2)===11+5*j,"third source coefficient j"+j);
 }
 need(13%2===1,"width-three middle13 is odd");
 return {schema:"p196.1213family.source-api-peer.v1",status:"SOURCE_API_PASS_NATIVE_PENDING",source_author:"/root",source_reviewer:"/root/lean_environment/retained169_scope_check",audit_author:"/root/lean_environment/retained169_scope_check",plan_author:"/root/lean_environment/retained169_scope_check",checks,check_count:checks.length,failure_count:checks.filter(x=>!x.passed).length,findings:[],source:pin(S),audit:pin(A),qualification:"Distinct whole consumer-source/API review. The reviewer authored the pending338 supplier and the new full1 audit/plan; those roles are disclosed. No independent audit authorship or re-review of complete supplier proofs is claimed. All three new supplier modules remain native-pending. Static checks and finite scalar consistency are not Lean acceptance.",native_actions:0,accepted_provider_rebuilds:0,accepted_provider_replays:0,source_edits:0};
}