function runReview(I, pinText) {
  const checks=[];
  function test(id, ok, details) { checks.push({id,passed:!!ok,...(details===undefined?{}:{details})}); }
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const norm=s=>s.replace(/\s+/g,"");
  const sorted=a=>[...a].sort();
  function uncomment(s) {
    let out="",depth=0,line=false,quoted=false,esc=false;
    for(let i=0;i<s.length;i++) {
      const a=s[i],b=s[i+1];
      if(line){if(a==="\n"){line=false;out+="\n";}else out+=" ";continue;}
      if(depth){if(a==="/"&&b==="-"){depth++;out+="  ";i++;}else if(a==="-"&&b==="/"){depth--;out+="  ";i++;}else out+=a==="\n"?"\n":" ";continue;}
      if(quoted){out+=a;if(esc)esc=false;else if(a==="\\")esc=true;else if(a==='"')quoted=false;continue;}
      if(a==='"'){quoted=true;out+=a;continue;}
      if(a==="/"&&b==="-"){depth=1;out+="  ";i++;continue;}
      if(a==="-"&&b==="-"){line=true;out+="  ";i++;continue;}
      out+=a;
    }
    return out;
  }
  const imports=s=>[...uncomment(s).matchAll(/^\s*import[ \t]+([^\n]+)/gm)].flatMap(x=>x[1].trim().split(/\s+/));
  const F=I.files,source=F["BFiveOneFifteenFourteenReturn.lean"],audit=F["BFiveOneFifteenFourteenReturn.full1.audit.lean"];
  const P=JSON.parse(F["dependency_plan.json"]),O=I.origin_plan,S=I.snapshot.provider_sources;
  const target="P196.Direct196Overflow.BFiveOneFifteenFourteenReturn",space="Direct196Overflow.BFiveOneFifteenFourteenReturn";
  const pred="FiveOneFifteenFourteenEarlierAt",theorem="previous_five_one_fifteen_fourteen";
  for(const row of I.source_packet.files) {
    const text=F[row.relative_path],actual=pinText(text);
    for(const k of ["bytes","sha256","git_blob"])test("packet:"+row.relative_path+":"+k,actual[k]===row[k]);
  }
  const providers=Object.keys(P.providers),all=[...providers,target],actualGraph={};
  test("accepted-provider-count",providers.length===124&&P.accepted_provider_count===124);
  test("pending-provider-count",Object.keys(P.pending_providers).length===0&&P.pending_provider_count===0);
  test("target-count",P.targets.length===1&&P.target_count===1&&P.targets[0].module===target);
  test("graph-node-count",Object.keys(P.graph).length===125&&P.node_count===125);
  test("literal-origin-pin",P.literal_origin_plan.git_blob==="9406a895abdd9090533b7f0a1762953d5bccc084");
  for(const mod of providers) {
    const row=P.providers[mod],body=S[mod];
    test("provider-whole-row:"+mod,eq(row,O.providers[mod]));
    test("provider-source-present:"+mod,typeof body==="string");
    if(typeof body!=="string")continue;
    const pin=pinText(body);
    for(const k of ["bytes","sha256","git_blob"])test("provider-source:"+mod+":"+k,pin[k]===row.source[k]);
    const im=imports(body);actualGraph[mod]=im;
    test("provider-imports:"+mod,eq(sorted(im),sorted(row.imports)));
    test("provider-graph:"+mod,eq(sorted(im),sorted(P.graph[mod])));
    test("provider-source-object-metadata:"+mod,Number.isInteger(row.object.bytes)&&row.object.bytes>0&&/^[0-9a-f]{64}$/.test(row.object.sha256)&&/^[0-9a-f]{40}$/.test(row.object.git_blob));
  }
  actualGraph[target]=imports(source);
  test("target-imports",eq(actualGraph[target],["Lean","P196.Direct196Overflow.BTenEighteenZeroNineReturn"]));
  test("target-graph",eq(actualGraph[target],P.graph[target]));
  test("target-source-pin",["bytes","sha256","git_blob"].every(k=>pinText(source)[k]===P.targets[0].source[k]));
  test("target-audit-pin",["bytes","sha256","git_blob"].every(k=>pinText(audit)[k]===P.targets[0].audit[k]));
  let edges=0;const roots=new Set();
  for(const [mod,imps] of Object.entries(actualGraph))for(const dep of imps) {
    if(dep.startsWith("P196.")){edges++;test("edge-present:"+mod+"->"+dep,all.includes(dep));}
    else roots.add(dep);
  }
  test("exact-project-edge-count",edges===193&&P.project_import_edges===193,{actual:edges});
  test("exact-standard-roots",eq(sorted([...roots]),["Lean","Std"])&&eq(P.standard_runtime_roots,["Lean","Std"]));
  const reachable=new Set(),active=new Set();let cycle=false;
  function visit(mod){if(active.has(mod)){cycle=true;return;}if(reachable.has(mod))return;active.add(mod);reachable.add(mod);for(const x of actualGraph[mod]||[])if(x.startsWith("P196."))visit(x);active.delete(mod);}
  visit(target);test("minimal-reachable-closure",!cycle&&eq(sorted([...reachable]),sorted(all)),{reachable:reachable.size,cycle});
  const order=P.topological_order,index=Object.fromEntries(order.map((m,i)=>[m,i]));
  test("topological-exact-nodes",eq(sorted(order),sorted(all)));
  for(const [mod,imps] of Object.entries(actualGraph))test("topological:"+mod,imps.filter(x=>x.startsWith("P196.")).every(x=>index[x]<index[mod]));
  const api=JSON.parse(F["accepted_api_bindings.json"]);
  test("used-api-count",api.length===25);
  for(const a of api) {
    const body=S[a.module],pin=pinText(body);
    test("api-source-identity:"+a.name,["bytes","sha256","git_blob"].every(k=>pin[k]===a.source_pin[k]));
    test("api-complete-literal-declaration:"+a.name,body.includes(a.declaration));
  }
  const macroRows=[...source.matchAll(/macro "([^"]+)" n:ident "\]" : term => do\n  let supplier := `([^\n]+)\n  let space := `([^\n]+)\n  return [^\n]+/g)];
  test("three-official-private-name-macros",macroRows.length===3&&(source.match(/Lean\.mkPrivateNameCore supplier \(space \+\+ n\.getId\)/g)||[]).length===3);
  const macroFindings=[];
  for(const m of macroRows) {
    const macro=m[1],module=m[2],ns=m[3],body=S[module],namespaces=[...body.matchAll(/^namespace\s+(\S+)/gm)].map(x=>x[1]);
    const namespaceOK=namespaces.includes(ns);
    test("private-macro-namespace:"+macro,namespaceOK,{module,constructed_namespace:ns,actual_namespaces:namespaces});
    if(!namespaceOK)macroFindings.push({macro,module,constructed_namespace:ns,actual_namespaces:namespaces});
    const uses=[...source.matchAll(new RegExp(macro.replace(/[.*+?^${}()|[\]\\]/g,"\\$&")+"([A-Za-z0-9_]+)\\]","g"))].map(x=>x[1]);
    test("private-macro-used:"+macro,uses.length>0);
    for(const name of new Set(uses))test("private-macro-defining-declaration:"+macro+name,new RegExp("^private (?:theorem|def) "+name+"\\b","m").test(body));
  }
  const clean=uncomment(source);
  test("no-admitted-or-extra-axiom-code",!/\b(?:sorry|admit|axiom|unsafe|opaque|native_decide)\b/.test(clean));
  test("explicit-source-options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 1500000"));
  test("exact-public-declaration-set",eq([...clean.matchAll(/^(?:theorem|def)\s+(\w+)/gm)].map(x=>x[1]),[pred,theorem]));
  const fields=[],terms=[];
  function fld(a,b){fields.push(a);terms.push(b);}
  for(const [row,time,width] of [["u","1","n"],["v","2","n"],["w","3","W"]]){
    const label=row.toUpperCase();fld("Canonical (orbit 196 (t-"+time+")) "+row+" "+width,label==="U"?"canU":"can"+label+"Fixed");
    fld("Admissible "+width+" (columnSum "+row+" "+width+")","ad"+label);
  }
  fld("11≤W","roomW11");fld("3≤t-3","clockW");fld("W+1=n","widthW");
  function ng(row,image,head,low,far){
    const U=row.toUpperCase(),q="(columnSum "+row+" n)";
    fld("nextWidth "+q+" n=n","next"+U);
    fld("(∀ i,i<n → nextColumns "+q+" n i=columnSum "+image+" n i)","map"+U);
    fld("carry "+q+" n=0","zero"+U);
    fld("NoOverflow ["+(row==="u"?"5,1,15,14":"2,10,17,6")+"] (wordPrefix "+q+" 4) 0 0","no"+U);
    fld("wordPrefix "+q+" 4=["+head.join(",")+"]","source"+U);
    for(let i=1;i<=4;i++){fld("carry "+q+" "+i+"="+low[i-1],"low"+i+U);fld("carry "+q+" (n-"+i+")="+far[i-1],"far"+i+U);}
    for(let i=1;i<=4;i++)fld("actualState n "+q+" "+i+"=⟨0,"+low[i-1]+","+far[i-1]+",-1,true⟩","cut"+i+U);
  }
  ng("u","d",[2,10,17,6],[0,1,1,0],[1,1,0,1]);ng("v","u",[1,5,8,13],[0,0,0,1],[0,0,1,0]);
  const qw="(columnSum w W)";
  fld("nextWidth "+qw+" W=n","nextW");fld("(∀ i,i<n → nextColumns "+qw+" W i=columnSum v n i)","mapW");
  fld("carry "+qw+" W=1","oneW");fld("OverflowTail [5,8,13] (segment "+qw+" 1 3) 10 1 1","tail");
  for(const x of ["a","b","c","f"])fld(x+"<2",x+"bit");
  fld("(c=0 → b=0 ∧ f=0)","coupled");fld("wordPrefix "+qw+" 4=[10,4+9*a,4+9*b,9+9*c]","sourceW");
  const lows=["1","a","b","c"],fars=["a","b","c","f"],delays=["a","((4+9*a+b)%10)","((4+9*b+c)%10)","((9+9*c+f)%10)"];
  for(let i=1;i<=4;i++){fld("carry "+qw+" "+i+"="+lows[i-1],"low"+i+"W");fld("carry "+qw+" (W-"+i+")="+fars[i-1],"far"+i+"W");}
  fld("SevenColumn.carry (9+9*c) f=c","backW");
  for(let i=1;i<=4;i++)fld("actualState W "+qw+" "+i+"=⟨1,"+lows[i-1]+","+fars[i-1]+",Int.ofNat "+delays[i-1]+",true⟩","cut"+i+"W");
  const expectedBody="Canonical (orbit 196 t) d n ∧ wordPrefix (columnSum d n) 4=[5,1,15,14] ∧ 12≤n ∧ 6≤t ∧ ∃ (u v w : Nat → Nat) (W a b c f : Nat), "+fields.join(" ∧ ");
  const defStart=source.indexOf("def "+pred),theoremStart=source.indexOf("\ntheorem "+theorem),def=source.slice(defStart,theoremStart).trim();
  const actualBody=def.slice(def.indexOf(":=")+2).trim();
  test("complete-predicate-body-independent-expansion",norm(actualBody)===norm(expectedBody),{conjuncts_after_witnesses:fields.length});
  test("predicate-type-exact",norm(def.slice(0,def.indexOf(":=")))===norm("def "+pred+" (t n : Nat) (d : Nat → Nat) : Prop"));
  const header=source.slice(theoremStart+1,source.indexOf(":= by",theoremStart)).trim();
  const expectedHeader="theorem "+theorem+" (t n : Nat) (d : Nat → Nat) (can : Canonical (orbit 196 t) d n) (head : wordPrefix (columnSum d n) 4=[5,1,15,14]) : "+pred+" t n d";
  test("complete-theorem-header-no-extra-assumptions",norm(header)===norm(expectedHeader));
  const finalConstructor=source.slice(source.lastIndexOf("  exact ⟨can,head,"),source.indexOf("\nend "+space)).trim();
  test("same-witness-final-constructor-order",norm(finalConstructor)===norm("exact ⟨can,head,by omega,by omega,u,v,w,W,a,b,c,f,"+terms.join(",")+"⟩"));
  const expectedCheck="#check (_root_."+space+"."+theorem+" : ∀ (t n : Nat) (d : Nat → Nat), Canonical (orbit 196 t) d n → wordPrefix (columnSum d n) 4=[5,1,15,14] → _root_."+space+"."+pred+" t n d)";
  const expectedPred="#check (_root_."+space+"."+pred+" : Nat → Nat → (Nat → Nat) → Prop)";
  test("complete-audit-theorem-type",norm(audit).includes(norm(expectedCheck)));
  test("complete-audit-predicate-type",norm(audit).includes(norm(expectedPred)));
  test("complete-audit-body-rfl",norm(audit).includes(norm("example (t n : Nat) (d : Nat → Nat) : _root_."+space+"."+pred+" t n d = ("+expectedBody+") := rfl")));
  test("audit-check-and-example-count",(audit.match(/^#check /gm)||[]).length===2&&(audit.match(/^example /gm)||[]).length===1);
  for(const [label,body] of [["source",source],["audit",audit]])test(label+"-axiom-endpoints",eq(sorted([...body.matchAll(/^#print axioms (\S+)/gm)].map(x=>x[1])),sorted([space+"."+pred,space+"."+theorem])));
  const contract=JSON.parse(F["PUBLIC_CONTRACT.json"]);
  test("author-contract-full-header-matches",norm(contract.theorem_header)===norm(expectedHeader));
  test("author-contract-full-body-matches",norm(contract.predicate_body)===norm(expectedBody));
  const cc=(x,k)=>Math.floor((x+k)/10),digit=(x,k)=>(x+k)%10;
  function incoming(y,mode) {
    const rows=[];
    function walk(j,xs,lows,fars,lo,hi,prev){
      if(j===y.length){rows.push({source:xs,low:lows,far:fars});return;}
      for(let x=j===0?1:0;x<=18;x++)for(let far=0;far<2;far++){
        if(cc(x,far)!==hi)continue;
        const emitted=mode?(j===0?digit(x,lo)+1:digit(x,lo)+digit(prev,hi)):digit(x,lo)+digit(x,far);
        if(emitted!==y[j])continue;
        walk(j+1,[...xs,x],[...lows,cc(x,lo)],[...fars,far],cc(x,lo),far,x);
      }
    }
    walk(0,[],[],[],0,mode,null);return rows;
  }
  const scalar=[[5,1,15,14],[2,10,17,6],[1,5,8,13]].map(head=>({head,nongrowing:incoming(head,0),growing:incoming(head,1)}));
  test("first-complete-NG-ports",eq(scalar[0].nongrowing,[{source:[2,10,17,6],low:[0,1,1,0],far:[1,1,0,1]}])&&scalar[0].growing.length===0);
  test("second-complete-NG-ports",eq(scalar[1].nongrowing,[{source:[1,5,8,13],low:[0,0,0,1],far:[0,0,1,0]}])&&scalar[1].growing.length===0);
  const expectedGrowing=[];
  for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++)for(let f=0;f<2;f++)if(c!==0||(b===0&&f===0))expectedGrowing.push({source:[10,4+9*a,4+9*b,9+9*c],low:[1,a,b,c],far:[a,b,c,f]});
  test("third-exact-ten-growing-profiles",scalar[2].nongrowing.length===0&&eq(scalar[2].growing,expectedGrowing),{profiles:scalar[2].growing.length});
  test("neutral-nine-both-outer-bit-options-retained",scalar[2].growing.filter(r=>r.source[3]===9).length===2&&scalar[2].growing.filter(r=>r.source[3]===18).length===8);
  const carry=q=>{const C=[0];for(let i=0;i<q.length;i++)C.push(cc(q[i],C[i]));return C;};
  const step=q=>{const C=carry(q),D=q.map((x,i)=>digit(x,C[i]));if(C[q.length])D.push(C[q.length]);return D.map((x,i)=>x+D[D.length-1-i]);};
  const admiss=q=>q.length>0&&q[0]>0&&q.every((x,i)=>Number.isInteger(x)&&x>=0&&x<=18&&x===q[q.length-1-i]&&(i!==q.length-1-i||x%2===0));
  const starts=(q,pre)=>pre.every((x,i)=>q[i]===x);
  const widths=[];
  for(let W=4;W<=11;W++) {
    let filled=0,firstMap=0,twoMaps=0,threeMaps=0;const survivors=[];
    for(let a=0;a<2;a++)for(let b=0;b<2;b++)for(let c=0;c<2;c++) {
      const q=Array(W).fill(null),pre=[10,4+9*a,4+9*b,9+9*c];let bad=false;
      for(let i=0;i<4;i++)for(const j of [i,W-1-i]){if(q[j]!==null&&q[j]!==pre[i])bad=true;q[j]=pre[i];}
      if(bad)continue;const free=[];for(let i=0;i<Math.ceil(W/2);i++)if(q[i]===null)free.push(i);
      function go(k) {
        if(k<free.length){const i=free[k],j=W-1-i;for(let v=0;v<=18;v++){if(i===j&&v%2)continue;q[i]=q[j]=v;go(k+1);}return;}
        if(!admiss(q))return;filled++;const C=carry(q);if(C[W]!==1)return;
        const v=step(q);if(!starts(v,[1,5,8,13]))return;firstMap++;
        const CV=carry(v),u=step(v);if(CV[v.length]!==0||!starts(u,[2,10,17,6]))return;twoMaps++;
        const CU=carry(u),d=step(u);if(CU[u.length]!==0||!starts(d,[5,1,15,14]))return;threeMaps++;
        survivors.push({q:[...q],v,u,d,a,b,c,f:C[W-4],carryQ:C,carryV:CV,carryU:CU});
      }
      go(0);
    }
    widths.push({W,current_width:W+1,admissible_candidates:filled,firstMap,twoMaps,threeMaps,survivors});
    test("complete-local-width-"+W,W<11?threeMaps===0:threeMaps===52,{filled,firstMap,twoMaps,threeMaps});
  }
  const example=JSON.parse(F["FAILED_APPROACHES.json"]).width12_rows;
  for(let i=0;i<example.length;i++)test("surviving-example-admissible-"+i,admiss(example[i]));
  for(let i=0;i<example.length-1;i++)test("surviving-example-map-"+i,eq(step(example[i]),example[i+1]));
  test("width12-not-a-global-contradiction",widths[7].survivors.some(x=>eq(x.q,example[0])&&eq(x.v,example[1])&&eq(x.u,example[2])&&eq(x.d,example[3])));
  const middleCases=[];
  for(let E=0;E<=18;E++)for(let c=0;c<2;c++)for(let f=0;f<2;f++){
    if(c===0&&f!==0)continue;const e=cc(E,c),Y=digit(E,c)+digit(9+9*c,f),Z=2*digit(E,e);
    if(e<=1&&f===cc(E,e)&&Y<=9){middleCases.push({E,c,f,e,Y,Z});test("width10-middle:"+[E,c,f].join(","),Y===9&&Z===0);}
  }
  test("width10-complete-middle-solutions",eq(middleCases,[{E:0,c:0,f:0,e:0,Y:9,Z:0},{E:0,c:1,f:0,e:0,Y:9,Z:0},{E:9,c:1,f:1,e:1,Y:9,Z:0}]));
  for(let r=0;r<10;r+=2)for(let c=0;c<2;c++)for(let f=0;f<2;f++)if(c||f===0)test("even-center-residue:"+[r,c,f].join(","),digit(r,c)+digit(9+9*c,f)>=9);
  const dedup=[];
  for(const mod of providers)if(/five_one_fifteen_fourteen|FiveOneFifteenFourteen|\[5,1,15,14\]|\[2,10,17,6\]|\[1,5,8,13\]/.test(norm(S[mod])))dedup.push(mod);
  test("bounded-accepted124-exact-scope-overlap",dedup.length===0,{scope:"Only the124 exact accepted sources; no global repository absence inferred.",hits:dedup});
  const failures=checks.filter(x=>!x.passed);
  return {
    schema:"p196-51514-distinct-whole-source-api-review-v1",
    status:failures.length?"FINDING_SOURCE_ONLY_NATIVE_NOT_READY":"PASS_SOURCE_ONLY_NATIVE_PENDING",
    source:pinText(source),audit:pinText(audit),plan:pinText(F["dependency_plan.json"]),
    counts:{passed:checks.length-failures.length,failed:failures.length,providers:124,nodes:125,project_edges:edges,full_theorems:1,predicate_bodies:1,endpoints:2},
    checks,findings:macroFindings,scalar_records:scalar,width_records:widths,middle_cases:middleCases,
    expected_full_predicate_body:expectedBody,
    native_actions:0,compiler_invocations:0,kernel_checker_invocations:0,object_reads:0,accepted_proof_replays:0,
    qualification:"Independent source/API/metadata and original-equation local arithmetic review. Finite local rows are not actual orbit instances; no Lean acceptance is inferred."
  };
}

if (typeof module !== 'undefined') module.exports = { runReview };
