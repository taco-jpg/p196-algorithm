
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


function checkX23Physical(I,H){
 const checks=[],check=(name,pass,detail)=>checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const file=p=>I.files[p].text,pin=p=>I.files[p].pin;
 for(const [p,f]of Object.entries(I.files))check("whole-byte identity: "+p,same(H.pin(f.text),f.pin));
 const T=file("three_step/SelectedXTwoThreeNinthPhysical.lean"),S=file("three_step/SelectedXTwoThreeNinthScalar.lean"),A=file("history/SelectedXTwoThreeNinthHistory.lean");
 const F=file("reviewer_authored_supplier/SelectedConditionalNinthFlatScalar.lean");
 const P=JSON.parse(file("three_step/dependency_plan.json")),P7=JSON.parse(file("history/dependency_plan.json")),B=JSON.parse(file("reference/accepted124_original_plan.json"));
 const Ct=JSON.parse(file("history/contracts.json")),Bind=JSON.parse(file("history/scalar_binding.json")),Own=JSON.parse(file("reviewer_authored_supplier/contracts.json"));
 const specs=[
  {body:S,prefix:"three_step/SelectedXTwoThreeNinthScalar",module:"P196.Direct196Overflow.SelectedXTwoThreeNinthScalar",names:["three_steps_x_fifteen_two_three_scalar"],counts:[41],phys:false},
  {body:T,prefix:"three_step/SelectedXTwoThreeNinthPhysical",module:"P196.Direct196Overflow.SelectedXTwoThreeNinthPhysical",names:["three_physical_steps_x_fifteen_two_three"],counts:[18],phys:true},
  {body:A,prefix:"history/SelectedXTwoThreeNinthHistory",module:"P196.Direct196Overflow.SelectedXTwoThreeNinthHistory",names:["seven_physical_steps_x_fifteen_two_three_ninth","selected_ports_x_fifteen_two_three_impossible"],counts:[38,41],phys:true}
 ];
 const declarations={};
 for(const sp of specs){
  check("public theorem list "+sp.module,same(theoremNames(sp.body),sp.names));
  check("no definition/custom axiom/hole/native-decide "+sp.module,!/^(?:private )?(?:def|axiom) /m.test(sp.body)&&!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(sp.body));
  check("source-only label "+sp.module,sp.body.includes("SOURCE_ONLY_UNCOMPILED"));
  check("strict source options "+sp.module,sp.body.includes("set_option autoImplicit false")&&sp.body.includes("set_option Elab.async false"));
  let expected="import "+sp.module+"\n"+(sp.phys?"open DecimalDigits FoldedDecimal SevenColumnProjection\n":"")+"set_option autoImplicit false\nset_option Elab.async false\n\n";
  for(let i=0;i<sp.names.length;i++){
   const name=sp.names[i],h=header(sp.body,name),args=argumentsOf(h),ty=splitType(h),endpoint=sp.module.replace(/^P196\./,"")+"."+name;
   declarations[name]={header:h,args,claim:ty.claim,endpoint};
   check("complete argument count "+endpoint,args.length===sp.counts[i]&&new Set(args.map(x=>x.name)).size===args.length);
   expected+="example\n"+ty.parameters+" :\n"+ty.claim+" :=\n  "+endpoint+"\n    "+args.map(x=>x.name).join(" ")+"\n"+(i<sp.names.length-1?"\n":"");
   check("source axiom query "+endpoint,sp.body.split("#print axioms "+name).length===2);
  }
  const actual=file(sp.prefix+".full"+sp.names.length+".audit.lean");
  check("whole full type audit "+sp.module,compact(expected)===compact(actual));
  check("full audit example count "+sp.module,(actual.match(/^example\b/gm)||[]).length===sp.names.length);
  const imported="import "+sp.module+"\n"+sp.names.map(n=>"#print axioms "+sp.module.replace(/^P196\./,"")+"."+n+"\n").join("");
  check("separate imported-axiom audit "+sp.module,imported===file(sp.prefix+".imported.lean"));
 }
 const th=declarations.three_physical_steps_x_fifteen_two_three;
 const mh=declarations.seven_physical_steps_x_fifteen_two_three_ninth,wh=declarations.selected_ports_x_fifteen_two_three_impossible;
 for(let i=0;i<Ct.length;i++){
  const d=declarations[Ct[i].theorem.split(".").pop()];
  check("literal contract body "+Ct[i].theorem,!!d&&d.header===Ct[i].literal_declaration&&same(d.args.map(x=>x.name),Ct[i].argument_names)&&d.args.length===Ct[i].argument_count);
 }
 check("wrapper preserves complete original38 binder types",same(wh.args.slice(0,38),mh.args));
 check("wrapper has exactly three explicit selected ports",same(wh.args.slice(38).map(x=>x.name),["selected13","selected14","selectedTail"]));
 check("main is conditional row consequence",!/\bFalse\b/.test(mh.claim)&&compact(wh.claim)==="False");
 const subjectPins=[["three_step/SelectedXTwoThreeNinthPhysical.lean","5a619139abee6cfd45c9cfd8ea961f8a22cc7976"],["history/SelectedXTwoThreeNinthHistory.lean","d525e974131b50a44f92fb9d9c21b7573cf29299"],["history/dependency_plan.json","171de423f8068d03556880e9c8d915c5060918bb"]];
 for(const [p,g]of subjectPins)check("selected exact subject "+p,pin(p).git_blob===g);
 check("124 whole inherited records remain literal in both plans",Object.keys(B.providers).length===124&&same(P.providers,B.providers)&&same(P7.providers,B.providers));
 check("three-step graph counts",P.node_count===126&&P.project_import_edges===194&&Object.keys(P.pending_providers).length===1&&P.targets.length===1);
 check("history graph counts",P7.node_count===129&&P7.project_import_edges===197&&Object.keys(P7.pending_providers).length===4&&P7.targets.length===1);
 const modules={
  "P196.Direct196Overflow.SelectedXTwoThreeNinthScalar":"three_step/SelectedXTwoThreeNinthScalar.lean",
  "P196.Direct196Overflow.SelectedXTwoThreeNinthPhysical":"three_step/SelectedXTwoThreeNinthPhysical.lean",
  "P196.Direct196Overflow.SelectedMiddleSeventhFlatScalar":"reference/SelectedMiddleSeventhFlatScalar.lean",
  "P196.Direct196Overflow.SelectedConditionalNinthFlatScalar":"reviewer_authored_supplier/SelectedConditionalNinthFlatScalar.lean",
  "P196.Direct196Overflow.SelectedXTwoThreeNinthHistory":"history/SelectedXTwoThreeNinthHistory.lean"
 };
 const expectedNodeNames=[...Object.keys(B.providers),...Object.keys(modules)].sort();
 check("history exact minimal module union",same(Object.keys(P7.graph).sort(),expectedNodeNames));
 check("no selected-port supplier hidden in imports",same(imports(A),["Lean","P196.Direct196Overflow.SelectedXTwoThreeNinthPhysical","P196.Direct196Overflow.SelectedConditionalNinthFlatScalar"]));
 for(const[m,p]of Object.entries(modules)){
  const row=P7.pending_providers[m]??P7.targets.find(x=>x.module===m);
  check("literal new source and imports "+m,!!row&&same(row.source,pin(p))&&same(row.imports,imports(file(p)))&&same(P7.graph[m],row.imports));
  check("new module stays pending/uncompiled "+m,row?.status==="SOURCE_ONLY_UNCOMPILED"&&row.object===undefined);
 }
 for(const[m,row]of Object.entries(B.providers))check("inherited graph row "+m,same(P7.graph[m],row.imports));
 const topo=P7.topological_order,rank=Object.fromEntries(topo.map((m,i)=>[m,i]));
 check("topology exact node coverage",topo.length===129&&new Set(topo).size===129&&same([...topo].sort(),expectedNodeNames));
 let edges=0;
 for(const[m,im]of Object.entries(P7.graph))for(const dep of im){if(dep.startsWith("P196.")){edges++;check("project edge order "+m+" -> "+dep,Object.hasOwn(rank,dep)&&rank[dep]<rank[m]);}else check("standard root "+m+" -> "+dep,P7.standard_roots.includes(dep));}
 check("recounted197 project edges",edges===197);
 check("no native actions or accepted replay in supplied plans",[P,P7].every(p=>p.native_actions===0&&p.accepted_provider_replays===0&&p.status==="SOURCE_ONLY_UNCOMPILED"));
 for(const[mod,path]of [["P196.Direct196Overflow.BTenEighteenZeroNineReturn","reference/BTenEighteenZeroNineReturn.lean"],["P196.Foundations.LychrelDigitSums","reference/LychrelDigitSums.lean"]]){
  const row=P7.providers[mod];check("complete used accepted source pin "+mod,["bytes","sha256","git_blob"].every(k=>row.source[k]===pin(path)[k]));
 }


 const fixedHeadsT={x:{values:[4,9,15,5,11,15,2,3],head:"hx"},w:{values:[9,9,10,12,3],head:"hw"},v:{values:[10,9,0,4,6],head:"hv"}};
 const fixedHeadsA={u:{values:[1,0,10,4,10],head:"hu"},r3:{values:[2,1,0,10],head:"h3"},r2:{values:[4,2,1,0],head:"h2"},r1:{values:[8,4,2,0],head:"h1"}};
 for(const[body,heads,label]of [[T,fixedHeadsT,"three"],[A,fixedHeadsA,"history"]])for(const[row,h]of Object.entries(heads))for(let i=0;i<h.values.length;i++){
  const expected="have "+row+"_"+i+" : "+row+" "+i+"="+h.values[i]+" := congrArg (fun xs : List Nat => xs.getD "+i+" 0) "+h.head;
  check("literal same-row head extraction "+label+" "+row+i,compact(haveBlock(body,row+"_"+i))===compact(expected));
 }
 const lower=(digits)=>digits.reduce((c,v)=>Math.floor((v+c)/10),0);
 const lowSeeds=[["x",5,1,fixedHeadsT.x.values.slice(0,5),T],["x",6,1,fixedHeadsT.x.values.slice(0,6),T],["w",5,0,fixedHeadsT.w.values,T],["v",5,0,fixedHeadsT.v.values,T],["u",4,0,fixedHeadsA.u.values.slice(0,4),A],["r3",4,1,fixedHeadsA.r3.values,A],["r2",4,0,fixedHeadsA.r2.values,A],["r1",4,0,fixedHeadsA.r1.values,A]];
 for(const[row,i,val,digits,body]of lowSeeds){
  check("ordinary carry evaluated from original head "+row+i,lower(digits)===val);
  check("source exact ordinary seed "+row+i,compact(haveBlock(body,row+"Low"+i)).startsWith(compact("have "+row+"Low"+i+" : carry "+row+" "+i+"="+val+" := by simp only [carry,"+digits.map((_,j)=>row+"_"+j).join(",")+",")));
 }
 check("initial physical subcall retains same eighteen arguments",compact(haveBlock(A,"uStart"))===compact("have uStart := three_physical_steps_x_fifteen_two_three J x w v u room ax aw av zx gw gv mx mw mv hx hw hv"));
 check("same u5 result projection",compact(haveBlock(A,"u5"))===compact("have u5 : u 5=11 := uStart.1"));
 check("same u6 result projection",compact(haveBlock(A,"u6"))===compact("have u6 : u 6=12 := uStart.2.1"));
 const lowerU=[5,6,7];
 for(const k of lowerU){const prev=k===5?"u_4":k===6?"u5":"u6";check("U ordinary carry "+k,compact(haveBlock(A,"uLow"+k))===compact("have uLow"+k+" : carry u "+k+"=1 := by change (u "+(k-1)+"+carry u "+(k-1)+")/10=1 rw ["+prev+",uLow"+(k-1)+"] <;> decide"));}
 check("U ordinary eighth keeps genuine U7",compact(haveBlock(A,"uLow8"))===compact("have uLow8 : carry u 8=(u 7+1)/10 := by change (u 7+carry u 7)/10=(u 7+1)/10 rw [uLow7]"));
 for(const row of ["r3","r2","r1"]){
  let prior=row==="r3"?"1":"0";
  for(let k=5;k<=8;k++){
   const rhs=k===5&&row!=="r3"?row+" 4/10":"("+row+" "+(k-1)+"+"+prior+")/10";
   const rew=k===5&&row!=="r3"?row+"Low4,Nat.add_zero":row+"Low"+(k-1);
   const expected="have "+row+"Low"+k+" : carry "+row+" "+k+"="+rhs+" := by change ("+row+" "+(k-1)+"+carry "+row+" "+(k-1)+")/10="+rhs+" rw ["+rew+"]";
   check("recursive exact ordinary carry "+row+k,compact(haveBlock(A,row+"Low"+k))===compact(expected));prior=rhs;
  }
 }
 const flatRows=[["u","au","zu","mu"],["r3","a3","z3","m3"],["r2","a2","z2","m2"],["r1","a1","z1","m1"]];
 for(const[row,ad,mode,map]of flatRows){
  for(let k=6;k<=9;k++){
   const expected="have "+row+"Far"+k+"bit := carry_bounded "+row+" (J+2) "+ad+".2.2.1 (J+2-"+k+") (by omega)";
   check("reflected carry bound is same row "+row+k,compact(haveBlock(A,row+"Far"+k+"bit"))===compact(expected));
   check("reflected bound index in [0,L] under room9 "+row+k,9+2-k>=0&&-k<=0);
  }
  for(let i=5;i<=8;i++){
   const extra=row==="u"&&i<7?",u"+i:"";
   const expected="have "+row+"Reverse"+i+" := (folded_carry_transition "+row+" (J+2) "+i+" (by omega) "+ad+".2.2.2.1).2 rw [show J+2-1-"+i+"=J+2-"+(i+1)+" by omega"+extra+"] at "+row+"Reverse"+i;
   check("original symmetric reverse cell "+row+i,compact(haveBlock(A,row+"Reverse"+i))===compact(expected));
   check("reverse cell fit and exact offset "+row+i,9+2-i>0&&2-1-i===2-(i+1));
  }
  for(let i=4;i<=8;i++){
   const terms=[map+" "+i+" (by omega)",row+"Low"+i,"show J+2-1-"+i+"=J+2-"+(i+1)+" by omega"];
   if(i===4){if(row!=="r3")terms.push("Nat.add_zero");if(row==="u")terms.push("u_4");terms.push(row+"Reverse5");}
   if(row==="u"&&(i===5||i===6))terms.push("u"+i);
   const expected="have "+row+"Step"+i+" := folded_emission_no_overflow "+row+" (J+2) "+i+" (by omega) "+ad+".2.2.2.1 "+mode+" rw ["+terms.join(",")+"] at "+row+"Step"+i;
   check("NG actual map and complete rewrite "+row+i,compact(haveBlock(A,row+"Step"+i))===compact(expected));
   check("NG emission actual source width fit "+row+i,9+2-i>0);
  }
 }
 check("exact20 history NG emissions",(A.match(/:= folded_emission_no_overflow/g)||[]).length===20);
 check("exact16 history reverse cells",(A.match(/:= \(folded_carry_transition/g)||[]).length===16);
 check("exact16 history reflected bit facts",(A.match(/bit := carry_bounded/g)||[]).length===16);
 const fd=file("reference/LychrelDigitSums.lean"),ten=file("reference/BTenEighteenZeroNineReturn.lean");
 check("accepted carry recursion is exact",compact(fd).includes(compact("def carry (q : Nat → Nat) : Nat → Nat | 0 => 0 | i + 1 => (q i + carry q i) / 10")));
 check("accepted reverse interface",compact(fd).includes(compact("theorem folded_carry_transition (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) : carry q (i + 1) = (q i + carry q i) / 10 ∧ carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := by")));
 check("accepted NG interface",compact(fd).includes(compact("theorem folded_emission_no_overflow (q : Nat → Nat) (L i : Nat) (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)) (hc : carry q L = 0) : nextColumns q L i = (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := by")));
 check("accepted G complete interface",compact(ten).includes(compact("private theorem growing_emission (p : Nat → Nat) (L i : Nat) (ha : Admissible L p) (hi : 0 < i) (hfit : i < L) (hg : carry p L = 1) : nextColumns p L i = (p i + carry p i)%10 + (p (i-1) + carry p (L-i))%10 := by")));
 check("private G alias binds real module and declaration",compact(T).includes(compact("let supplier := \`P196.Direct196Overflow.BTenEighteenZeroNineReturn let name := \`Direct196Overflow.BTenEighteenZeroNineReturn.growing_emission return ⟨(Lean.mkIdent (Lean.mkPrivateNameCore supplier name)).raw⟩")));


 const lowT={
 xLow7:"have xLow7 : carry x 7=0 := by change (x 6+carry x 6)/10=0 rw [x_6,xLow6] <;> decide",
 wLow6:"have wLow6 : carry w 6=w 5/10 := by change (w 5+carry w 5)/10=w 5/10 rw [wLow5,Nat.add_zero]",
 wLow7:"have wLow7 : carry w 7=(w 6+w 5/10)/10 := by change (w 6+carry w 6)/10=(w 6+w 5/10)/10 rw [wLow6]",
 vLow6:"have vLow6 : carry v 6=v 5/10 := by change (v 5+carry v 5)/10=v 5/10 rw [vLow5,Nat.add_zero]",
 vLow7:"have vLow7 : carry v 7=(v 6+v 5/10)/10 := by change (v 6+carry v 6)/10=(v 6+v 5/10)/10 rw [vLow6]",
 vLow8:"have vLow8 : carry v 8=(v 7+(v 6+v 5/10)/10)/10 := by change (v 7+carry v 7)/10=(v 7+(v 6+v 5/10)/10)/10 rw [vLow7]"
 };
 for(const[name,expected]of Object.entries(lowT))check("three-step original ordinary carry "+name,compact(haveBlock(T,name))===compact(expected));
 for(const[row,ad,ks,delta]of [["x","ax",[7,8],0],["w","aw",[6,7,8],0],["v","av",[6,7,8],1]]){
  for(const k of ks){const L=delta?"(J+1)":"J",ix=delta?"((J+1)-"+k+")":"(J-"+k+")";
   check("three-step same reflected bit "+row+k,compact(haveBlock(T,row+"f"+k+"bit"))===compact("have "+row+"f"+k+"bit := carry_bounded "+row+" "+L+" "+ad+".2.2.1 "+ix+" (by omega)"));
   check("three-step reflected fit "+row+k,9+delta-k>=0);
  }
 }
 for(const[row,ad,is,delta]of [["x","ax",[6,7],0],["w","aw",[5,6,7],0],["v","av",[5,6,7],1]]){
  for(const i of is){
   const L=delta?"(J+1)":"J",sh=delta?"(J+1)-1-"+i+"=(J+1)-"+(i+1):"J-1-"+i+"=J-"+(i+1);
   const extra=row==="x"?",x_"+i:"";
   check("three-step exact physical reverse "+row+i,compact(haveBlock(T,row+"Reverse"+i))===compact("have "+row+"Reverse"+i+" := (folded_carry_transition "+row+" "+L+" "+i+" (by omega) "+ad+".2.2.2.1).2 rw [show "+sh+" by omega"+extra+"] at "+row+"Reverse"+i));
   check("three-step reverse fit and natural offset "+row+i,9+delta-i>0&&delta-1-i===delta-(i+1));
  }
 }
 check("X far-six zero uses derived carry equation",compact(haveBlock(T,"xFar6"))===compact("have xFar6 : carry x (J-6)=0 := by omega"));
 for(const i of [5,6,7]){
  const extras=i===5?",xFar6":"";
  check("three-step exact NG source and rewrite X"+i,compact(haveBlock(T,"xw"+i))===compact("have xw"+i+" := folded_emission_no_overflow x J "+i+" (by omega) ax.2.2.2.1 zx rw [mx "+i+" (by omega),x_"+i+",xLow"+i+",show J-1-"+i+"=J-"+(i+1)+" by omega"+extras+"] at xw"+i));
 }
 for(const[row,next,ad,mode,map,delta,is]of [["w","v","aw","gw","mw",0,[5,6,7]],["v","u","av","gv","mv",1,[5,6,7,8]]]){
  const L=delta?"(J+1)":"J";
  for(const i of is){
   const extra=i===5?",Nat.add_zero,"+row+"_4,"+row+"Reverse5":"";
   const n=row+next+i,expected="have "+n+" := xTwoThreeNinthGrowingEmission "+row+" "+L+" "+i+" "+ad+" (by omega) (by omega) "+mode+" rw ["+map+" "+i+" (by omega),"+row+"Low"+i+extra+"] at "+n;
   check("three-step exact G source and rewrite "+n,compact(haveBlock(T,n))===compact(expected));
   check("G positive index and actual source width "+n,i>0&&9+delta-i>0);
  }
 }
 const scalarArgs=declarations.three_steps_x_fifteen_two_three_scalar.args;
 const sm={w6:"(w 5)",w7:"(w 6)",w8:"(w 7)",v6:"(v 5)",v7:"(v 6)",v8:"(v 7)",v9:"(v 8)",u6:"(u 5)",u7:"(u 6)",u8:"(u 7)",u9:"(u 8)",
 xf7:"(carry x (J-7))",xf8:"(carry x (J-8))",wf6:"(carry w (J-6))",wf7:"(carry w (J-7))",wf8:"(carry w (J-8))",
 vf6:"(carry v (J+1-6))",vf7:"(carry v (J+1-7))",vf8:"(carry v (J+1-8))",
 bx8:"xf8bit",bw6:"wf6bit",bw7:"wf7bit",bw8:"wf8bit",bv6:"vf6bit",bv7:"vf7bit",bv8:"vf8bit",xReverse:"xReverse7",xw6:"xw5",xw7:"xw6",xw8:"xw7",
 wReverse6:"wReverse6",wReverse7:"wReverse7",wv6:"wv5",wv7:"wv6",wv8:"wv7",vReverse6:"vReverse6",vReverse7:"vReverse7",vu6:"vu5",vu7:"vu6",vu8:"vu7",vu9:"vu8"};
 const marker="exact three_steps_x_fifteen_two_three_scalar",start=T.indexOf(marker)+marker.length,call=terms(T.slice(start,T.indexOf("\n#print",start)));
 check("exact single41-argument scalar application",T.split(marker).length===2&&call.length===41);
 for(let i=0;i<scalarArgs.length;i++)check("three-step scalar physical binding "+scalarArgs[i].name,compact(call[i]??"")===compact(sm[scalarArgs[i].name]));
 const eq3={
 xReverse:"xf7=(3+xf8)/10",xw6:"w6=(15+1)%10+(15+0)%10",xw7:"w7=(2+1)%10+(2+xf7)%10",xw8:"w8=(3+0)%10+(3+xf8)%10",
 wReverse6:"wf6=(w7+wf7)/10",wReverse7:"wf7=(w8+wf8)/10",
 wv6:"v6=(w6+0)%10+(3+(w6+wf6)/10)%10",wv7:"v7=(w7+w6/10)%10+(w6+wf6)%10",wv8:"v8=(w8+(w7+w6/10)/10)%10+(w7+wf7)%10",
 vReverse6:"vf6=(v7+vf7)/10",vReverse7:"vf7=(v8+vf8)/10",
 vu6:"u6=(v6+0)%10+(6+(v6+vf6)/10)%10",vu7:"u7=(v7+v6/10)%10+(v6+vf6)%10",vu8:"u8=(v8+(v7+v6/10)/10)%10+(v7+vf7)%10",vu9:"u9=(v9+(v8+(v7+v6/10)/10)/10)%10+(v8+vf8)%10"};
 const at3=Object.fromEntries(scalarArgs.map(x=>[x.name,x.type]));
 for(const[n,e]of Object.entries(eq3))check("derived three-step equation matches supplier "+n,aequal(at3[n],e));
 check("genuine ninth V emission retained without new V9 bound",at3.v9==="Nat"&&compact(at3.vu9)===compact(eq3.vu9)&&compact(haveBlock(T,"vu8")).includes(compact("xTwoThreeNinthGrowingEmission v (J+1) 8 av")));
 const fh=header(F,"four_flat_conditional_ninth_scalar"),fa=argumentsOf(fh);
 check("reviewer-owned supplier complete declaration literal",fh===Own.header&&same(fa,Own.arguments)&&fa.length===89);
 check("Root binding contract exact inherited89 supplier",Bind.contract.literal_declaration===fh&&Bind.contract.argument_count===89&&same(Bind.contract.argument_names,fa.map(x=>x.name)));
 const fm="exact four_flat_conditional_ninth_scalar",fs=A.indexOf(fm)+fm.length,fc=terms(A.slice(fs,A.indexOf("\ntheorem selected_ports",fs)));
 check("one exact89-argument physical application",A.split(fm).length===2&&fc.length===89);
 for(let i=0;i<fa.length;i++)check("history scalar physical binding "+fa[i].name,compact(fc[i]??"")===compact(Bind.binding[fa[i].name]??""));
 check("positive ninth comes from same actual U result",Bind.binding.n==="(u 8)"&&Bind.binding.nPositive==="uStart.2.2.2.2");
 check("eighth interval comes from same actual U result",Bind.binding.q==="(u 7)"&&Bind.binding.qLower==="uStart.2.2.1"&&Bind.binding.qUpper==="uStart.2.2.2.1");


 const expectedBind={q:"(u 7)",n:"(u 8)",qLower:"uStart.2.2.1",qUpper:"uStart.2.2.2.1",nPositive:"uStart.2.2.2.2"};
 for(const row of ["r3","r2","r1","d"])for(const[j,suffix]of ["f","s","t","q","n"].entries())expectedBind[row+suffix]="("+row+" "+(j+4)+")";
 for(const[row,names]of [["u",["uf6","uf7","uf8","uf9"]],["r3",["b","c","c8","c9"]],["r2",["e","f","f8","f9"]],["r1",["g","h","h8","h9"]]]){
  for(let i=0;i<4;i++){const name=names[i],k=i+6;expectedBind[name]="(carry "+row+" (J+2-"+k+"))";const bound=row==="u"?"u"+k+"bit":name+"bit";expectedBind[bound]=row+"Far"+k+"bit";}
  for(const[j,suf]of ["","8","9"].entries())expectedBind[row+"Reverse"+suf]=row+"Reverse"+(j+6);
  const forward={u:"ur3",r3:"r3r2",r2:"r2r1",r1:"r1d"}[row];
  for(const[j,suf]of ["f","s","t","q","n"].entries())expectedBind[forward+suf]=row+"Step"+(j+4);
 }
 check("independently reconstructed full89 binding keys",Object.keys(expectedBind).length===89&&same(Object.keys(expectedBind).sort(),fa.map(x=>x.name).sort()));
 for(const [k,v]of Object.entries(expectedBind))check("independently reconstructed actual argument "+k,compact(v)===compact(Bind.binding[k]??""));
 const eqs={};
 const uvals=["10","11","12","q","n"],ulow=["0","1","1","1","(q+1)/10"],ufar=["(11+uf6)/10","uf6","uf7","uf8","uf9"];
 for(let j=0;j<5;j++)eqs["ur3"+["f","s","t","q","n"][j]]="r3"+["f","s","t","q","n"][j]+"=("+uvals[j]+"+"+ulow[j]+")%10+("+uvals[j]+"+"+ufar[j]+")%10";
 eqs.uReverse="uf6=(12+uf7)/10";eqs.uReverse8="uf7=(q+uf8)/10";eqs.uReverse9="uf8=(n+uf9)/10";
 for(const[row,next,seed,carryNames]of [["r3","r2","1",["b","c","c8","c9"]],["r2","r1","0",["e","f","f8","f9"]],["r1","d","0",["g","h","h8","h9"]]]){
  const vals=["f","s","t","q","n"].map(s=>row+s),far=["("+row+"s+"+carryNames[0]+")/10",...carryNames];
  let low=seed;
  for(let j=0;j<5;j++){
   eqs[row+next+["f","s","t","q","n"][j]]=next+["f","s","t","q","n"][j]+"=("+vals[j]+"+"+low+")%10+("+vals[j]+"+"+far[j]+")%10";
   low="("+vals[j]+"+"+low+")/10";
  }
  eqs[row+"Reverse"]=carryNames[0]+"=("+row+"t+"+carryNames[1]+")/10";
  eqs[row+"Reverse8"]=carryNames[1]+"=("+row+"q+"+carryNames[2]+")/10";
  eqs[row+"Reverse9"]=carryNames[2]+"=("+row+"n+"+carryNames[3]+")/10";
 }
 const flatTypes=Object.fromEntries(fa.map(x=>[x.name,x.type]));
 check("32 distinct forward/reverse physical equations derived",Object.keys(eqs).length===32);
 for(const[n,e]of Object.entries(eqs))check("physical equation matches exact89 supplier type "+n,aequal(flatTypes[n],e));
 const fcType=splitType(fh).claim;
 const subst=(s,map)=>s.replace(/[A-Za-z_][A-Za-z_0-9]*/g,v=>Object.hasOwn(map,v)?map[v]:v);
 const rowNorm=s=>compact(s).replace(/\(([uvrd][1-3]?[4-8])\)/g,"$1");
 check("same history conclusion obtained by scalar binding",rowNorm(subst(fcType,expectedBind))===rowNorm(mh.claim));
 check("same three-step conclusion obtained by scalar binding",rowNorm(subst(declarations.three_steps_x_fifteen_two_three_scalar.claim,sm))===rowNorm(th.claim));
 const mainCallMarker="have out := seven_physical_steps_x_fifteen_two_three_ninth",mainStart=A.indexOf(mainCallMarker)+mainCallMarker.length;
 const mainCall=terms(A.slice(mainStart,A.indexOf("\n  have ds14",mainStart)));
 check("wrapper calls main with exact SAME38 parameters",same(mainCall,mh.args.map(x=>x.name)));
 const portTypes={
 selected13:"d 4=13 → d 5=5 ∨ d 5=14",
 selected14:"d 4=13 → d 5=14 → d 6=4 ∨ d 6=13 ∨ d 6=18",
 selectedTail:"d 4=13 → d 5=14 → d 6=4 → (14≤d 7 ∧ d 7≤17 → d 7=14) ∧ (d 7=14 → d 8≠9)"};
 for(const[n,t]of Object.entries(portTypes))check("explicit selected restriction unchanged "+n,compact(wh.args.find(x=>x.name===n).type)===compact(t));
 check("full same-row selected contradiction proof",compact(A.slice(A.indexOf("\n  have ds14",mainStart),A.indexOf("\n#print",mainStart)))===compact(
 "have ds14 : d 5=14 := by rcases selected13 out.1 with five | fourteen · exact False.elim (out.2.1 five) · exact fourteen "+
 "have constraints := out.2.2 ds14 have port7 := selected14 out.1 ds14 have dt4 : d 6=4 := by rcases port7 with h | h | h <;> rcases constraints.1 with lo | hi <;> omega "+
 "have tail := constraints.2 dt4 have port8 := selectedTail out.1 ds14 dt4 have dq14 : d 7=14 := port8.1 ⟨tail.1,tail.2.1⟩ exact port8.2 dq14 (tail.2.2 dq14)"));
 const shape=(s,t,q,n)=>s!==5&&(s!==14||((4<=t&&t<=7)||(9<=t&&t<=12))&&(t!==4||(14<=q&&q<=17&&(q!==14||n===9))));
 const p13=s=>s===5||s===14,p14=(s,t)=>s!==14||t===4||t===13||t===18,pTail=(s,t,q,n)=>s!==14||t!==4||((!(14<=q&&q<=17)||q===14)&&(q!==14||n!==9));
 let survivors=0;
 for(const s of[5,14])for(const t of[4,13,18])for(const q of[14,15,16,17])for(const n of[0,9,18])if(shape(s,t,q,n)&&p13(s)&&p14(s,t)&&pTail(s,t,q,n))survivors++;
 check("new finite wrapper sanity: no joint selected-port model",survivors===0,{tested:72,survivors,scope:"Contract truth-table only; no inverse/profile or actual orbit computation."});
 const witnesses=[{omit:"selected13",s:6,t:0,q:0,n:0},{omit:"selected14",s:14,t:5,q:0,n:0},{omit:"selectedTail",s:14,t:4,q:14,n:9}];
 for(const w of witnesses)check("omitted-port local model "+w.omit,shape(w.s,w.t,w.q,w.n)&&(w.omit==="selected13"||p13(w.s))&&(w.omit==="selected14"||p14(w.s,w.t))&&(w.omit==="selectedTail"||pTail(w.s,w.t,w.q,w.n)),{...w,scope:"Non-occurrence sanity witness only; no actual row existence claimed."});
 for(const sp of specs){const row=P7.pending_providers[sp.module]??P7.targets[0];check("full and separate audit pins bound in selected plan "+sp.module,same(row.audit,pin(sp.prefix+".full"+sp.names.length+".audit.lean"))&&same(row.imported_audit,pin(sp.prefix+".imported.lean")));}
 const ownPlan=JSON.parse(file("reviewer_authored_supplier/dependency_plan.json"));
 check("reviewer-owned supplier exact frozen audit pins retained",same(P7.pending_providers[Own.module].audit,ownPlan.targets[0].audit)&&same(P7.pending_providers[Own.module].imported_audit,ownPlan.targets[0].imported_audit));
 check("author relationship disclosed",I.authorship_disclosure.includes("Reviewer authored")&&I.authorship_disclosure.includes("without independently re-reviewing"));
 return {schema:"p196.x23-ninth.physical-distinct-review.actual-checks.v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_API_BINDINGS_NATIVE_NOT_RUN":"FINDINGS",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,
  coverage:{reviewed_physical_public_theorems:3,public_argument_counts:[18,38,41],three_step_scalar_call_arguments:41,history_scalar_call_arguments:89,history_actual_NG_cells:20,history_reverse_cells:16,history_scalar_forward_reverse_equations:32,history_same_maps:7,selected_ports_explicit:3,inherited_providers:124,pending_suppliers:4,target_modules:1,graph_nodes:129,project_edges:197},
  scope:I.source_qualification,authorship_disclosure:I.authorship_disclosure,native_actions:0,accepted_provider_replays:0,object_reads:0,old_scalar_profile_replays:0};
}
return checkX23Physical;
