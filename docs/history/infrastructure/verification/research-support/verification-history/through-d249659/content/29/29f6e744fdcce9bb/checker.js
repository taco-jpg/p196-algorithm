
function compact(s){return s.replace(/\s+/g,"");}
function header(body,name){const a=body.indexOf("theorem "+name),b=body.indexOf(" := by",a);if(a<0||b<0)throw Error("missing declaration "+name);return body.slice(a,b);}
function argumentsOf(h){let i=h.indexOf("("),out=[];while(i<h.length&&h[i]==="("){const a=i++;let d=1;while(i<h.length&&d){if(h[i]==="(")d++;else if(h[i]===")")d--;i++;}if(d)throw Error("unbalanced argument");const s=h.slice(a+1,i-1),c=s.indexOf(":");if(c<0)throw Error("untyped binder");for(const name of s.slice(0,c).trim().split(/\s+/))out.push({name,type:s.slice(c+1).trim()});while(i<h.length&&/\s/.test(h[i]))i++;}return out;}
function terms(s){const out=[];let i=0;while(i<s.length){while(i<s.length&&/\s/.test(s[i]))i++;if(i===s.length)break;const a=i;if(s[i]==="("){let d=0;do{if(s[i]==="(")d++;else if(s[i]===")")d--;i++;}while(i<s.length&&d);if(d)throw Error("unbalanced call");}else while(i<s.length&&!/\s/.test(s[i]))i++;out.push(s.slice(a,i));}return out;}
function imports(s){return Array.from(s.matchAll(/^import (.+)$/gm),m=>m[1]);}
function theoremNames(s){return Array.from(s.matchAll(/^theorem ([A-Za-z0-9_]+)/gm),m=>m[1]);}
function haveBlock(s,name){const a=s.indexOf("  have "+name);if(a<0)throw Error("missing have "+name);const b=s.indexOf("\n  have ",a+2),c=s.indexOf("\n  exact ",a+2);let end=Math.min(b<0?s.length:b,c<0?s.length:c);return s.slice(a,end);}
function splitType(h){const k=h.lastIndexOf(" :\n");if(k<0)throw Error("missing result separator");return {parameters:h.slice(h.indexOf("\n")+1,k),claim:h.slice(k+3)};}
function arithmetic(s){const tok=s.match(/[A-Za-z_][A-Za-z_0-9]*|[0-9]+|[()+\/%=≤≠-]/g)||[];if(tok.join("")!==s.replace(/\s+/g,""))throw Error("unhandled arithmetic "+s);let i=0;function atom(){if(tok[i]==="("){i++;const t=expr(0);if(tok[i++]!==")")throw Error("closing parenthesis");return t;}const t=tok[i++];if(t===undefined)throw Error("missing arithmetic atom");return /^[0-9]+$/.test(t)?Number(t):t;}const prec={"=":1,"≤":1,"≠":1,"+":2,"-":2,"/":3,"%":3};function expr(min){let a=atom();while(prec[tok[i]]>=min){const o=tok[i++],b=expr(prec[o]+1);a=[o,a,b];}return a;}const r=expr(0);if(i!==tok.length)throw Error("extra arithmetic tokens");return r;}
function arNorm(x){if(!Array.isArray(x))return x;const[o,ra,rb]=x,a=arNorm(ra),b=arNorm(rb);if(o==="+"&&b===0)return a;if(o==="+"&&a===0)return b;if(typeof a==="number"&&typeof b==="number"){if(o==="+")return a+b;if(o==="-")return Math.max(0,a-b);if(o==="/")return b===0?0:Math.floor(a/b);if(o==="%")return b===0?a:a%b;}return[o,a,b];}
function aequal(a,b){return JSON.stringify(arNorm(arithmetic(a)))===JSON.stringify(arNorm(arithmetic(b)));}


function checkThreeFourteenSource(I,H){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})}),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const file=n=>I.files[n].text,pin=n=>I.files[n].pin,ref=n=>I.reference[n].text;
 for(const[n,f]of Object.entries(I.files))check("whole current input "+n,same(H.pin(f.text),f.pin));
 for(const[n,f]of Object.entries(I.reference))check("whole original reference "+n,same(H.pin(f.text),f.pin));
 const sc="BCase100U0ThreeFourteenBridgeScalar",ph="BCase100U0ThreeFourteenBridgePhysical";
 const S=file(sc+".lean"),T=file(ph+".lean"),C=JSON.parse(file("contracts.json")),P=JSON.parse(file("dependency_plan.json")),B=JSON.parse(ref("original124_plan.json"));
 const D=JSON.parse(file("physical_pattern_adaptation.json")),R=JSON.parse(file("local_results.json"));
 const bodies={scalar:S,physical:T};
 for(const c of C.contracts){
  const body=bodies[c.module.endsWith("Scalar")?"scalar":"physical"],name=c.endpoint.split(".").pop(),h=header(body,name),args=argumentsOf(h),ty=splitType(h),base=c.module.split(".").pop();
  check("complete declaration "+base,h===c.header&&same(args,c.arguments)&&args.length===c.argument_count);
  check("unique typed binders "+base,new Set(args.map(x=>x.name)).size===args.length);
  check("single public theorem and no predicate "+base,same(theoremNames(body),[name])&&!/^(?:private )?def /m.test(body));
  check("no holes/custom axioms/native shortcut "+base,!/\b(sorry|admit|native_decide|by_contra)\b/.test(body)&&!/^axiom /m.test(body));
  check("strict source options "+base,body.includes("set_option autoImplicit false")&&body.includes("set_option Elab.async false"));
  const audit="import "+c.module+"\n"+(base===ph?"open DecimalDigits FoldedDecimal\n":"")+"set_option autoImplicit false\nset_option Elab.async false\n\nexample\n"+ty.parameters+" :\n"+ty.claim+" :=\n  "+c.endpoint+"\n    "+args.map(x=>x.name).join(" ")+"\n";
  check("literal whole full typed audit "+base,audit===file(base+".full1.audit.lean"));
  check("separate imported query "+base,file(base+".imported.lean")==="import "+c.module+"\n#print axioms "+c.endpoint+"\n");
  check("source axiom query "+base,body.split("#print axioms "+name).length===2);
  check("contract source/audit/imported identities "+base,same(c.source,pin(base+".lean"))&&same(c.audit,pin(base+".full1.audit.lean"))&&same(c.imported_audit,pin(base+".imported.lean")));
 }
 const cs=C.contracts[0],cp=C.contracts[1],sa=cs.arguments,pa=cp.arguments;
 check("exact scalar63 and physical29",sa.length===63&&pa.length===29);
 const orig=argumentsOf(header(ref("ThreeFivePhysical.lean"),"physical_three_five_forces_x_fifteen_low_seventh"));
 check("all original physical binder names/order literal",same(pa.map(x=>x.name),orig.map(x=>x.name)));
 for(let i=0;i<orig.length;i++)check("original physical hypothesis "+pa[i].name,compact(pa[i].type)===compact(orig[i].type.replace("w 6=5","w 6=14")));
 const apply=(s,ops)=>{for(const o of ops){if(o.kind==="replace_once"&&s.split(o.old).length!==2)throw Error("Nonunique pattern operation");if(!s.includes(o.old))throw Error("Absent pattern operation");s=o.kind==="replace_all"?s.replaceAll(o.old,o.new):s.replace(o.old,o.new);}return s;};
 check("exact physical forward pattern derivation",apply(ref("ThreeFivePhysical.lean"),D.operations)===T);
 check("exact physical inverse preserves original",apply(T,[...D.operations].reverse().map(o=>({...o,old:o.new,new:o.old})))===ref("ThreeFivePhysical.lean"));
 check("pattern and selected pins exact",same(D.original,I.reference["ThreeFivePhysical.lean"].pin)&&same(D.selected,pin(ph+".lean")));
 check("literal124 provider rows",Object.keys(P.providers).length===124&&same(P.providers,B.providers));
 check("minimal126 graph and194 project edges",P.node_count===126&&P.project_import_edges===194&&Object.keys(P.graph).length===126);
 check("one pending scalar and one physical target",same(Object.keys(P.pending_providers),[cs.module])&&P.targets.length===1&&P.targets[0].module===cp.module);
 const nodes={...P.providers,...P.pending_providers,[cp.module]:P.targets[0]};
 for(const[m,row]of Object.entries(nodes)){
  check("source graph imports "+m,same(P.graph[m],row.imports));
  if(m===cs.module||m===cp.module){
   const c=m===cs.module?cs:cp,b=m===cs.module?S:T;
   check("new source and complete audit pins "+m,same(row.source,c.source)&&same(row.audit,c.audit)&&same(row.imported_audit,c.imported_audit));
   check("new source imports and status "+m,same(row.imports,imports(b))&&row.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===undefined);
  }
 }
 const order=P.topological_order,rank=Object.fromEntries(order.map((m,i)=>[m,i]));
 check("complete exact topology",order.length===126&&new Set(order).size===126&&same([...order].sort(),Object.keys(nodes).sort()));
 let ec=0;
 for(const[m,im]of Object.entries(P.graph))for(const d of im){if(d.startsWith("P196.")){ec++;check("project topological edge "+m+" -> "+d,rank[d]<rank[m]);}else check("standard root "+m+" -> "+d,P.standard_roots.includes(d));}
 check("project edge recount194",ec===194);
 const visited=new Set();function walk(m){if(visited.has(m))return;visited.add(m);for(const d of P.graph[m]??[])if(d.startsWith("P196."))walk(d);}walk(cp.module);
 check("every project node is in target closure",visited.size===126&&Object.keys(nodes).every(m=>visited.has(m)));
 for(const[m,n]of [["P196.Direct196Overflow.BTenEighteenZeroNineReturn","BTenEighteenZeroNineReturn.lean"],["P196.Foundations.LychrelDigitSums","LychrelDigitSums.lean"]])check("complete exact used accepted source "+m,["bytes","sha256","git_blob"].every(k=>P.providers[m].source[k]===I.reference[n].pin[k]));
 const privateType=header(ref("BTenEighteenZeroNineReturn.lean"),"growing_emission");
 check("accepted private emission full required guards",compact(privateType).includes(compact("(ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1)")));
 check("private alias exact defining module",T.includes("let supplier := \`P196.Direct196Overflow.BTenEighteenZeroNineReturn")&&T.includes("let name := \`Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission")&&T.includes("Lean.mkPrivateNameCore supplier name"));
 const st=Object.fromEntries(sa.map(x=>[x.name,x.type])),pt=Object.fromEntries(pa.map(x=>[x.name,x.type]));
 check("same W sixth alternatives and seventh14",compact(st.sCase)==="s=3∨s=12"&&compact(st.tCase)==="t=14"&&compact(pt.wSixth)==="w5=3∨w5=12"&&compact(pt.wSeventh)==="w6=14");
 check("public room remains8 with all5 admissibility premises",compact(pt.room)==="8≤W"&&pa.filter(x=>x.type.startsWith("Admissible")).length===5);
 const maps={mw:"∀ i,i<W+1 → nextColumns w W i=z i",mz:"∀ i,i<W+1 → nextColumns z (W+1) i=y i",my:"∀ i,i<W+1 → nextColumns y (W+1) i=d i",md:"∀ i,i<W+2 → nextColumns d (W+1) i=x i"};
 for(const[n,t]of Object.entries(maps))check("SAME public map "+n,compact(pt[n])===compact(t));
 const originalPorts={wFifth:"w 4=1",dFifth:"d 4=5",wLow5:"carry w 5=0",zLow5:"carry z 5=1",yLow5:"carry y 5=0",dLow5:"carry d 5=0",xFar5:"carry x (W+2-5)=1"};
 for(const[n,t]of Object.entries(originalPorts))check("original selected caller port "+n,compact(pt[n])===compact(t));


 for(const[row,ad,ks,delta]of [["w","aw",[6,7],0],["z","az",[6,7,8],1],["y","ay",[6,7,8],1],["d","ad",[6,7,8],1],["x","ax",[6,7],2]]){
  const L=delta?"W+"+delta:"W";
  for(const k of ks){
   const expected="have "+row+"f"+k+"bit : carry "+row+" ("+L+"-"+k+")≤1 := carry_bounded "+row+" ("+L+") "+ad+".2.2.1 ("+L+"-"+k+") (by omega)";
   check("actual reflected carry bound "+row+k,compact(haveBlock(T,row+"f"+k+"bit"))===compact(expected));
   check("reflected index fits room8 "+row+k,8+delta-k>=0);
  }
 }
 for(const[row,ad,indices,delta]of [["w","aw",[5,6],0],["z","az",[6,7],1],["y","ay",[6,7],1],["d","ad",[5,6,7],1],["x","ax",[6],2]]){
  const L=delta?"W+"+delta:"W";
  for(const i of indices){
   const name=row+"Far"+i,expected="have "+name+" : carry "+row+" ("+L+"-"+i+")=("+row+" "+i+"+carry "+row+" ("+L+"-"+(i+1)+"))/10 := by have h := (folded_carry_transition "+row+" ("+L+") "+i+" (by omega) "+ad+".2.2.2.1).2 simpa only [Nat.sub_sub,Nat.reduceAdd] using h";
   check("same-row complete reverse equation "+name,compact(haveBlock(T,name))===compact(expected));
   check("reverse cell original source room "+name,8+delta-i>0);
  }
 }
 check("original selected X reverse-fifth normalization",compact(haveBlock(T,"xPort"))===compact("have xPort : (x 5+carry x (W+2-6))/10=1 := by have h := (folded_carry_transition x (W+2) 5 (by omega) ax.2.2.2.1).2 simpa only [Nat.sub_sub,Nat.reduceAdd,xFar5] using h.symm"));
 const ordinary={
 wLow6:"carry w 6=w 5/10",
 zLow6:"carry z 6=(z 5+1)/10",
 zLow7:"carry z 7=(z 6+(z 5+1)/10)/10",
 yLow6:"carry y 6=y 5/10",
 yLow7:"carry y 7=(y 6+y 5/10)/10",
 dLow6:"carry d 6=d 5/10",
 dLow7:"carry d 7=(d 6+d 5/10)/10"
 };
 for(const[n,t]of Object.entries(ordinary))check("ordinary recurrence exact "+n,compact(haveBlock(T,n)).startsWith(compact("have "+n+" : "+t+" := by change ")));
 check("genuine W eighth cell retained",compact(haveBlock(T,"wz8"))===compact("have wz8 := "+ph.replace(/Physical$/, "")+"GrowingEmission w W 7 aw (by decide) (by omega) gw rw [mw 7 (by omega)] at wz8"));
 check("W eighth projection uses original far7 and seventh14",compact(haveBlock(T,"secondLower"))===compact("have secondLower : 4≤(w 6+carry w (W-7))%10 := by rw [wSeventh] omega")&&compact(haveBlock(T,"zLower"))===compact("have zLower : 4≤z 7 := by omega"));
 for(const[row,next,ad,mode,map]of [["z","y","az","nz","mz"],["y","d","ay","ny","my"]])for(let i=5;i<=7;i++){
  const n=row+next+(i+1),extra=row==="y"&&i===5?",Nat.add_zero":"";
  const expected="have "+n+" := folded_emission_no_overflow "+row+" (W+1) "+i+" (by omega) "+ad+".2.2.2.1 "+mode+" simp only [Nat.sub_sub,Nat.reduceAdd] at "+n+" rw ["+map+" "+i+" (by omega),"+row+"Low"+i+extra+"] at "+n;
  check("NG emission source map and normalization "+n,compact(haveBlock(T,n))===compact(expected));
 }
 for(const[row,next,ad,mode,map,delta]of [["w","z","aw","gw","mw",0],["d","x","ad","gd","md",1]])for(const i of[6,7]){
  const n=row+next+(i+1),L=delta?"(W+1)":"W",extra=row==="w"&&i===7?"":","+row+"Low"+i;
  const expected="have "+n+" := "+ph.replace(/Physical$/, "")+"GrowingEmission "+row+" "+L+" "+i+" "+ad+" (by decide) (by omega) "+mode+" rw ["+map+" "+i+" (by omega)"+extra+"] at "+n;
  check("G emission same source at seventh/eighth "+n,compact(haveBlock(T,n))===compact(expected));
  check("G source index positive and inside room8 "+n,i>0&&8+delta-i>0);
 }
 for(const[row,next,ad,mode,map,delta,fifth]of [["w","z","aw","gw","mw",0,1],["d","x","ad","gd","md",1,5]]){
  const n=row+next+"6",L=delta?"W+1":"W",callL=delta?"(W+1)":"W";
  const expected="have "+n+" : "+next+" 5="+row+" 5%10+("+fifth+"+("+row+" 5+carry "+row+" ("+L+"-6))/10)%10 := by have cell := "+ph.replace(/Physical$/, "")+"GrowingEmission "+row+" "+callL+" 5 "+ad+" (by decide) (by omega) "+mode+" simpa only ["+map+" 5 (by omega),"+row+"Low5,Nat.add_zero,"+row+"Fifth,"+row+"Far5] using cell";
  check("G sixth uses original fifth and reverse port "+n,compact(haveBlock(T,n))===compact(expected));
 }
 const binding={s:"(w 5)",t:"(w 6)",zs:"(z 5)",zt:"(z 6)",zv:"(z 7)",ys:"(y 5)",yt:"(y 6)",yv:"(y 7)",ds:"(d 5)",dt:"(d 6)",dv:"(d 7)",xs:"(x 5)",xt:"(x 6)",xv:"(x 7)",sCase:"wSixth",tCase:"wSeventh",
 fw:"wFar6",wz6:"wz6",wz7:"wz7",zLower:"zLower",zy6:"zy6",zy7:"zy7",zy8:"zy8",yd6:"yd6",yd7:"yd7",yd8:"yd8",dx6:"dx6",dx7:"dx7",dx8:"dx8",fz6:"zFar6",fz7:"zFar7",fy6:"yFar6",fy7:"yFar7",fd6:"dFar6",fd7:"dFar7",fx6:"xFar6",xPort:"xPort"};
 for(const[row,ks,delta]of [["w",[6,7],0],["z",[6,7,8],1],["y",[6,7,8],1],["d",[6,7,8],1],["x",[6,7],2]])for(const k of ks){const L=delta?"W+"+delta:"W";binding[row+"f"+k]="(carry "+row+" ("+L+"-"+k+"))";binding["b"+row+k]=row+"f"+k+"bit";}
 const marker="exact _root_."+cs.endpoint,start=T.indexOf(marker)+marker.length;
 const call=terms(T.slice(start,T.indexOf("\n#print",start)));
 check("single complete scalar63 call",T.split(marker).length===2&&call.length===63&&Object.keys(binding).length===63);
 for(let i=0;i<sa.length;i++)check("exact scalar parameter binding "+sa[i].name,compact(call[i]??"")===compact(binding[sa[i].name]??""));
 const claimScalar=splitType(cs.header).claim;
 const translated=claimScalar.replace(/\b(xs|xt|xv)\b/g,n=>({xs:"x 5",xt:"x 6",xv:"x 7"})[n]);
 check("complete physical conclusion is exact scalar result",compact(translated)===compact(splitType(cp.header).claim));
 check("only new pair imports",same(imports(S),["Lean"])&&same(imports(T),["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn",cs.module]));
 check("no final caller or future exclusions imported",!/\bCanonical\b|\borbit\b/.test(cp.header)&&!/\bFalse\b/.test(cp.header));
 function evalExpr(node,r){if(typeof node==="number")return node;if(typeof node==="string"){if(!Object.hasOwn(r,node))throw Error("Missing value "+node);return r[node];}const[o,l,rr]=node,a=evalExpr(l,r),b=evalExpr(rr,r);switch(o){case"+":return a+b;case"-":return Math.max(0,a-b);case"/":return b===0?0:Math.floor(a/b);case"%":return b===0?a:a%b;case"=":return a===b;case"≤":return a<=b;case"≠":return a!==b;default:throw Error("Unknown arithmetic op");}}
 const numeric=sa.filter(x=>x.type==="Nat").map(x=>x.name);
 check("saved local rows contain all27 numeric arguments",numeric.length===27&&R.rows.every(r=>same(Object.keys(r).sort(),[...numeric].sort())&&Object.values(r).every(x=>Number.isSafeInteger(x)&&x>=0)));
 for(const arg of sa.filter(x=>x.type!=="Nat"&&x.name!=="sCase")){
  const ast=arithmetic(arg.type);check("every saved row satisfies literal Lean hypothesis "+arg.name,R.rows.every(r=>evalExpr(ast,r)));
 }
 check("every saved row satisfies literal disjunctive W sixth guard",R.rows.every(r=>r.s===3||r.s===12));
 check("saved new arithmetic result actual9/0",R.passed===9&&R.failed===0&&R.attempted===1024&&R.retained===992&&R.rejected===32&&R.rows.length===992);
 const intermediate=[
 ["W far6 forced1",r=>r.wf6===1],
 ["Z sixth4 and seventh8",r=>r.zs===4&&r.zt===8],
 ["Z far6 zero",r=>r.zf6===0],
 ["Y sixth9 and seventh16plusfar",r=>r.ys===9&&r.yt===16+r.zf7],
 ["Y far6 one",r=>r.yf6===1],
 ["D sixth9",r=>r.ds===9],
 ["D seventh exact correlated form",r=>r.dt===12+2*r.zf7+r.yf7],
 ["D far6 one",r=>r.df6===1],
 ["X sixth15 and exact seventh form",r=>r.xs===15&&r.xt===2+2*r.zf7+r.yf7],
 ["X eighth at least seventh",r=>r.xv>=r.xt],
 ["seventh2 forces SAME Z eighth4",r=>r.xt!==2||r.zv===4],
 ["seventh2 all exact eighth choices",r=>r.xt!==2||[2,3,11,12].includes(r.xv)]
 ];
 for(const[n,p]of intermediate)check("new proof arithmetic invariant "+n,R.rows.every(p));
 check("source explicitly retains both special Y branches",S.includes("rcases yEighth with eight | nine")&&S.includes("have dEighth : dv=17 ∨ dv=18")&&S.includes("have dEighth : dv=9"));
 check("unbounded scalar Z eighth is not truncated to physical18",st.zv==="Nat"&&compact(st.fz7)==="zf7=(zv+zf8)/10"&&compact(st.bz7)==="zf7≤1"&&file("local_check.js").includes("zv<=19"));
 check("no native or provider replay",P.native_actions===0&&P.accepted_provider_replays===0);
 return {schema:"p196.u0-three-fourteen.author-source-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_UNCOMPILED":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,source_argument_counts:{scalar:63,physical:29},graph:{accepted_inherited:124,pending_scalar:1,physical_target:1,nodes:126,project_edges:194},new_local_check:{passed:R.passed,failed:R.failed,attempted:R.attempted,retained:R.retained,rejected:R.rejected},qualification:I.scope,native_actions:0,accepted_provider_replays:0,object_reads:0};
}
return checkThreeFourteenSource;
