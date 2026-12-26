{
  "schema": "p196.actual196-tag0-gap2.pure-data-helpers.v1",
  "execution": "NO_NATIVE_LEAN_KERNEL_AST_HELPER_OR_PROOF_INVOCATION",
  "programs": {
    "reproduce_gap_two": "function reproduceGapTwo(input) {\n const parse=(function(src) {\n  const start=src.indexOf(\"def level :\"), stop=src.indexOf(\"\\nprivate theorem\",start);\n  const body=src.slice(start,stop<0?undefined:stop), result=[];\n  const re=/\\|\\s*(\\d+)\\s*=>\\s*\\[/g;\n  let m;\n  while((m=re.exec(body))){\n    let p=re.lastIndex-1;\n    function ws(){while(/\\s/.test(body[p]||\"\"))p++;}\n    function atom(){\n      ws();const c=body[p++];\n      if(c===\"[\"||c===\"⟨\"){\n        const end=c===\"[\"?\"]\":\"⟩\",out=[];ws();\n        if(body[p]===end){p++;return out;}\n        for(;;){out.push(atom());ws();if(body[p]===end){p++;break;}if(body[p++]!==\",\")throw Error(\"literal separator\");}\n        return out;\n      }\n      if(/[0-9]/.test(c)){let n=c;while(/[0-9]/.test(body[p]||\"\"))n+=body[p++];return Number(n);}\n      throw Error(\"literal token \"+c);\n    }\n    result[Number(m[1])]=atom();re.lastIndex=p;\n  }\n  return result;\n});\n const step=(function(i,s,a,bits){\n  const [br,bx,by,bz,bw,bu,z4,z3,z2,z1]=bits;\n  const [rp,rl,rh,xp,xl,xh,yp,yl,yh,zl,zh,wp,wl,wh,up,ul,uh,l4,h4,l3,h3,l2,h2,l1,h1]=s;\n  if(rh!==Math.floor((rp+br)/10)||!(br===Math.floor(a/10)||br===Math.floor((a+1)/10)))return null;\n  const x=(a+rl)%10+(rp+br)%10;\n  if(x>18||xh!==Math.floor((x+bx)/10))return null;\n  const y=(x+xl)%10+(x+bx)%10;\n  if(y>18||yh!==Math.floor((y+by)/10))return null;\n  const z=(y+yl)%10+(y+by)%10;\n  if(z>18||zh!==Math.floor((z+bz)/10))return null;\n  const w=(z+zl)%10+(z+bz)%10;\n  if(w>18||(i===1&&!(x===2&&y===4&&z===9))||(i===2&&!(x===8&&y===17&&z===15)))return null;\n  if(wh!==Math.floor((wp+bw)/10)||!(bw===Math.floor(w/10)||bw===Math.floor((w+1)/10)))return null;\n  const u=(w+wl)%10+(wp+bw)%10;\n  if(u>18||uh!==Math.floor((up+bu)/10)||!(bu===Math.floor(u/10)||bu===Math.floor((u+1)/10)))return null;\n  const v4=(u+ul)%10+(up+bu)%10;\n  if(v4>18||h4!==Math.floor((v4+z4)/10))return null;\n  const v3=(v4+l4)%10+(v4+z4)%10;\n  if(h3!==Math.floor((v3+z3)/10))return null;\n  const v2=(v3+l3)%10+(v3+z3)%10;\n  if(h2!==Math.floor((v2+z2)/10))return null;\n  const v1=(v2+l2)%10+(v2+z2)%10;\n  if(h1!==Math.floor((v1+z1)/10))return null;\n  const output=(v1+l1)%10+(v1+z1)%10;\n  return {output,next:[a,Math.floor((a+rl)/10),br,0,Math.floor((x+xl)/10),bx,0,Math.floor((y+yl)/10),by,Math.floor((z+zl)/10),bz,w,Math.floor((w+wl)/10),bw,u,Math.floor((u+ul)/10),bu,Math.floor((v4+l4)/10),z4,Math.floor((v3+l3)/10),z3,Math.floor((v2+l2)/10),z2,Math.floor((v1+l1)/10),z1]};\n});\n const enumerate=(function(step,i,s,wanted){\n  const out=[];\n  for(let a=0;a<19;a++)for(let mask=0;mask<1024;mask++){\n    const bits=Array.from({length:10},(_,k)=>(mask>>k)&1),r=step(i,s,a,bits);\n    if(r&&(wanted===null||r.output===wanted))out.push({...r,input:a,bits});\n  }\n  return out;\n});\n const cells=(s=>[[s[0],s[1],s[2]],[0,s[4],s[5]],[0,s[7],s[8]],[0,s[9],s[10]],[s[11],s[12],s[13]],[s[14],s[15],s[16]],[0,s[17],s[18]],[0,s[19],s[20]],[0,s[21],s[22]],[0,s[23],s[24]]]);\n const flat=(s=>[...s[0],...s[1],...s[2],s[3][1],s[3][2],...s[4],...s[5],s[6][1],s[6][2],s[7][1],s[7][2],s[8][1],s[8][2],s[9][1],s[9][2]]);\n const follow=(function(specs,state,i,input){const out=[];function go(k,a,next,bits){if(k===specs.length){out.push({output:a,next,bits});return;}const r=specs[k],s=state[k];if(i<r.prefix.length&&r.prefix[i]!==a)return;for(const b of[0,1]){const p=r.grow===1?s[0]:a;if(s[2]!==Math.floor((p+b)/10))continue;if(!(r.grow===0||b===Math.floor(a/10)||b===Math.floor((a+1)/10)))continue;const y=(a+s[1])%10+(p+b)%10;if(y>18)continue;go(k+1,y,[...next,[r.grow===1?a:0,Math.floor((a+s[1])/10),b]],[...bits,b]);}}go(0,input,[],[]);return out;});\n const balance=(function(specs,cells,i,input){\n const out=[];\n function go(k,a,next,bits,columns){\n  if(k===specs.length){out.push({output:a,next,bits,columns});return;}\n  const spec=specs[k],cell=cells[k];\n  if(i<spec.prefix.length&&spec.prefix[i]!==a)return;\n  for(let b=0;b<2;b++)for(let low=0;low<2;low++){\n   if(spec.grow===1&&!(10*b<=a&&a<=10*b+9||10*b<=a+1&&a+1<=10*b+9))continue;\n   const delayed=spec.grow===1?cell[0]:a;\n   const lDigit=a+cell[1]-10*low,rDigit=delayed+b-10*cell[2];\n   if(lDigit<0||lDigit>9||rDigit<0||rDigit>9)continue;\n   const emitted=lDigit+rDigit;\n   go(k+1,emitted,[...next,[spec.grow===1?a:0,low,b]],[...bits,b],[...columns,a]);\n  }\n }\n go(0,input,[],[],[]);\n return out;\n});\n const levels=parse(input.ten_clock_source).map(x=>x.map(y=>y.flat(Infinity)));\n const canonical=a=>a.map(e=>JSON.stringify([e.input,e.bits,e.output,e.next])).sort();\n const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);\n const checks=[],frontiers=[levels[4]],transitions=[];\n for(let column=5;column<=6;column++){\n  const wanted=column===5?16:null,next=new Map(),edges=[];\n  for(let k=0;k<frontiers.at(-1).length;k++){\n   const state=frontiers.at(-1)[k],direct=enumerate(step,column,state,wanted),recursive=[],balanced=[];\n   for(let a=0;a<19;a++){\n    for(const e of follow(input.specs,cells(state),column,a))\n     if(wanted===null||e.output===wanted)recursive.push({...e,next:flat(e.next),input:a});\n    for(const e of balance(input.specs,cells(state),column,a))\n     if(wanted===null||e.output===wanted)balanced.push({...e,next:flat(e.next),input:a});\n   }\n   const match=same(canonical(direct),canonical(recursive))&&same(canonical(direct),canonical(balanced));\n   if(!match)throw Error(\"three-model mismatch\");\n   checks.push({column,frame:k,pass:match,direct_vectors:19*1024,edges:direct.length});\n   for(const e of direct){edges.push({...e,from:k});next.set(JSON.stringify(e.next),e.next);}\n  }\n  transitions.push({column,wanted,edges});frontiers.push([...next.values()]);\n }\n if(!same(frontiers.map(x=>x.length),[5,2,0]))throw Error(\"frontier shape\");\n return {checks,frontiers,transitions,input_count:7*19*1024,scope:\"Pure finite data only; no Lean or kernel execution.\"};\n}",
    "complete_author_audit": "function(){\n const F=k=>Function(\"return (\"+load(k)+\")\")(),P=F(\"Gate10GitTextPinFunction\"),E=F(\"M4Physical:ExtractFunction\");\n const checks=[],add=(name,pass,detail)=>{checks.push({name,pass:!!pass,...(detail===undefined?{}:{detail})});if(!pass)throw Error(name);};\n const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),pinEq=(a,b)=>a.blob===b.blob&&a.sha256===b.sha256&&a.bytes===b.bytes;\n const sources=load(\"Tag0Gap2:Sources\");\n for(const row of sources){\n  const x=load(row.key);add(\"new source pin \"+row.module,pinEq(P(x.raw),row.source));add(\"new source readback \"+row.module,x.readback===true);\n  add(\"source imports \"+row.module,same([...x.raw.matchAll(/^import (.+)$/gm)].map(m=>m[1]),row.imports));\n  add(\"source prints \"+row.module,same([...x.raw.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),row.prints));\n  add(\"strict source literal scan \"+row.module,!/\\b(sorry|admit|native_decide|unsafe)\\b|^\\s*axiom\\s/m.test(x.raw));\n  add(\"no malformed implication comma \"+row.module,!/∀[^\\n]*→[^\\n]*,\\s*$/m.test(x.raw));\n  add(\"options \"+row.module,[\"autoImplicit false\",\"Elab.async false\",\"maxRecDepth 100000\",\"maxHeartbeats 4000000\"].every(s=>x.raw.includes(\"set_option \"+s)));\n }\n const api=load(\"Tag0Gap2:APIObject\");\n for(const row of api.full_sources)add(\"full defining source pin \"+row.key,pinEq(P(row.raw),row.pin));\n for(const row of api.defining_apis){\n  add(\"API body pin \"+row.namespace+\".\"+row.name,pinEq(P(row.complete_body),row.span_pin));\n  add(\"API body exact substring \"+row.namespace+\".\"+row.name,load(row.defining_key).raw.includes(row.complete_body.trimEnd()));\n }\n for(const row of api.candidate_declarations){\n  const x=sources.find(s=>s.module===row.module);\n  add(\"complete candidate declaration \"+row.module+\".\"+row.name,pinEq(P(row.complete_body),row.span_pin)&&load(x.key).raw.includes(row.complete_body.trimEnd()));\n }\n const delta=JSON.parse(load(\"Tag0Gap2:TenAliasDelta\").raw),old=load(\"M4Combined:TenClock\").raw,current=load(\"Tag0Gap2:TenAliases\").raw,at=delta.original_character_offset;\n add(\"TenClock baseline identity\",pinEq(P(old),delta.baseline));add(\"TenClock current identity\",pinEq(P(current),delta.current));\n add(\"TenClock insertion forward\",old.slice(0,at)+delta.insertion+old.slice(at)===current);\n add(\"TenClock insertion reverse\",current.slice(0,at)+current.slice(at+delta.insertion.length)===old);\n add(\"TenClock added UTF8 bytes\",P(current).bytes-P(old).bytes===1346);\n for(const a of delta.public_aliases){\n  const span=E(current,a.name).text.trimEnd(),oldspan=E(old,a.exact_original_private_theorem).text,header=oldspan.slice(0,oldspan.indexOf(\" :=\")).trimEnd();\n  add(\"alias old header \"+a.name,header===a.original_header);\n  add(\"alias forwarding \"+a.name,span.includes(a.exact_original_private_theorem+\" \"+a.forwarding_arguments));\n }\n const copy=load(\"Tag0Gap2:ActualCopiedConstruction\"),newActual=load(\"Tag0Gap2:ActualSource\").raw;\n add(\"same ten-row construction exact reuse\",copy.old.replace(\"outer_one_forces_overflow_ten\",\"outer_one_overflow_ten\")===copy.current&&newActual.includes(copy.current));\n const hd=load(\"Tag0Gap2:ActualCopiedHeader\");\n add(\"full A0 witness header exact strengthening\",hd.old.replace(\"theorem actual_A0_tag_two_gap_one\",\"theorem actual_A0_gap_one_or_three\").replace(\"(j=0 ∨ (j=2 ∧ m=1)) ∧ m≤3\",\"(j=0 ∨ (j=2 ∧ m=1)) ∧ (m=1 ∨ m=3)\")===hd.current&&newActual.includes(hd.current));\n const parsed=F(\"Tag0Gap2:ParseLevelsFunction\")(current).map(x=>x.map(y=>y.flat(Infinity))),levels=load(\"Tag0Gap2:OriginalLevels\"),search=load(\"Tag0Gap2:InitialSearch\");\n add(\"exact old literal levels\",same(parsed,levels));add(\"starting five frames\",levels[4].length===5&&same(search.frontiers[0],levels[4]));\n add(\"two return frames\",search.frontiers[1].length===2);add(\"unrestricted continuation empty\",search.frontiers[2].length===0);\n for(const c of search.oldChecks)add(\"old prefix data compatibility \"+c.n,c.pass,c);\n for(const c of load(\"Tag0Gap2:CellOracle\").checks)add(\"Cell oracle \"+c.column+\"/\"+c.frame,c.pass,c);\n for(const c of load(\"Tag0Gap2:BalanceOracle\").checks)add(\"balance oracle \"+c.column+\"/\"+c.frame,c.pass,c);\n const frame=F(\"Tag0Gap2:FrameLiteralFunction\"),finite=load(\"Tag0Gap2:FiniteSource\").raw;\n for(let k=0;k<5;k++)add(\"return closed certificate \"+k,finite.includes(\"Certificate 5 16 (\"+frame(levels[4][k])+\") afterReturn := by\\n  decide +kernel\"));\n for(let k=0;k<2;k++){\n  add(\"free closed certificate \"+k,finite.includes(\"∀ wanted : Fin 19, Certificate 6 wanted.val (\"+frame(search.frontiers[1][k])+\") [] := by\\n  decide +kernel\"));\n  for(let wanted=0;wanted<19;wanted++)add(\"all-output stop context \"+k+\"/\"+wanted,search.allEdges[1].edges.filter(e=>e.from===k&&e.output===wanted).length===0);\n }\n add(\"seven certificates plus initial normalization\",(finite.match(/  decide \\+kernel/g)||[]).length===8);\n add(\"no post-return value assumption\",newActual.includes(\"let wanted : Fin 19 := ⟨p 6,by omega⟩\")&&newActual.includes(\"ten_physical_next wanted.val L 6\")&&!newActual.includes(\"(htail2\"));\n add(\"physical actual output bound\",newActual.includes(\"columnSum_bounded (output v1) L\")&&newActual.includes(\"h.nine.base.v1p 6\")&&newActual.includes(\"output_bounded v1 i\"));\n add(\"physical width boundary\",newActual.includes(\"(hL : 10 ≤ L)\")&&6<10-3);\n add(\"joined width boundary\",newActual.includes(\"(ht : 10 ≤ t) (hwide : 11 ≤ L)\")&&6<11-3);\n add(\"same canonical e9 predecessor\",newActual.includes(\"previous_columns (t-6-3) (L-2) e9 (by omega) he9\"));\n add(\"same canonical e10 width\",newActual.includes(\"have hKL : K = L-3\")&&newActual.includes(\"⟨rows,ha,hc,hr0,hcols⟩\"));\n add(\"actual unchanged lower time\",newActual.includes(\"(ht : 126 ≤ t)\"));add(\"actual gap2 width\",2*2+9-2>=11);\n add(\"actual proof branch exact tag\",newActual.includes(\"rcases htags with hz | htwo\")&&newActual.includes(\"· subst j\"));\n add(\"gap1 package not imported\",!sources.some(s=>s.imports.some(m=>m.includes(\"FirstReturn\"))));\n const closure=load(\"Tag0Gap2:Closure\"),map=load(\"Tag0Gap2:ModuleMap\"),baseline=load(\"M1Sixteen:ModuleMap\"),pos=new Map(closure.topological_order.map((m,i)=>[m,i]));\n for(const row of closure.records){\n  const special=row.module===\"P196.Actual196AZeroTenClockGapBound\"||sources.some(x=>x.module===row.module);\n  add(\"full dependency identity \"+row.module,special?pinEq(row.source,map[row.module].source):same(row,baseline[row.module]));\n }\n for(const [from,to] of closure.project_edges)add(\"topological edge \"+from+\" -> \"+to,pos.has(from)&&pos.has(to)&&pos.get(to)<pos.get(from)&&map[from].imports.includes(to));\n add(\"current closure counts\",same(closure.counts,{nodes:157,accepted_metadata:137,pending_source:20,project_edges:262,std_edges:6}));\n add(\"current EarlierClock body\",map[\"P196.Actual196AZeroEarlierClock\"].source.blob===\"25d5d5e79611d8c976c4ed6429c1de966c419e00\");\n add(\"current alias overlay body\",map[\"P196.Actual196AZeroTenClockGapBound\"].source.blob===\"281eac065ceefe769e5dc4fc87dde42fffe61ef6\");\n for(const key of [\"M1Sixteen:SmallReturnRootReview\",\"Tag0Gap2:Prerequisite1471\",\"Tag0Gap2:TenBaselineReview\",\"Tag0Gap2:TenAliasProvenance\",\"Tag0Gap2:TenAliasDelta\"]){\n  const x=load(key);add(\"reused authority exact \"+key,x?.readback===true&&pinEq(P(x.raw),x.pin));\n }\n for(const m of load(\"Tag0Gap2:ManualDispositions\"))add(\"manual \"+m.name,m.pass,m.disposition);\n const data=checks.length-load(\"Tag0Gap2:ManualDispositions\").length;\n const object={schema:\"p196.actual196-tag0-gap2.author-audit.v1\",status:\"AUTHOR_SOURCE_DATA_MATH_PASS_INDEPENDENT_AND_STRICT_PENDING\",harness_corrections:load(\"Tag0Gap2:AuditHarnessCorrections\"),counts:{total:checks.length,data,manual:load(\"Tag0Gap2:ManualDispositions\").length,full_source_bodies:8,exact_defining_apis:48,new_declarations:14,new_closed_certificate_theorems:7,wanted_frame_contexts:43,new_direct_candidate_vectors:7*19*1024,old_prefix_data_candidate_vectors:9*19*1024},checks,sources,search:load(\"Tag0Gap2:InitialSearch\"),cell_oracle:load(\"Tag0Gap2:CellOracle\"),balance_oracle:load(\"Tag0Gap2:BalanceOracle\"),reused_authorities:{small_return_root881:load(\"M1Sixteen:SmallReturnRootReview\").pin,small_pairs_finite_cap1471:load(\"Tag0Gap2:Prerequisite1471\").pin,old_ten_clock1084:load(\"Tag0Gap2:TenBaselineReview\").pin,ten_alias_provenance:load(\"Tag0Gap2:TenAliasProvenance\").pin,ten_alias_delta:load(\"Tag0Gap2:TenAliasDelta\").pin,earlier_clock_qualification:load(\"ShortActual:ClockQualification\").pin},closure:closure.counts,readiness_conditions:[\"Independent review of the two new sources.\",\"Independent binding of the additive five-alias TenClock successor281eac.\",\"Strict compilation/replay/imported-axiom verification of every selected pending source before any acceptance.\"],execution:{native:0,Lean:0,kernel:0,AST:0,proof_helper:0,accepted_binary_decode:0,accepted_rebuild:0,gate_mutation:0,activation:0},decimal196_resolved:false};\n store(\"Tag0Gap2:AuthorAudit\",object);return object.counts;\n}",
    "build_api_package": "function(){\n const F=k=>Function(\"return (\"+load(k)+\")\")(),P=F(\"Gate10GitTextPinFunction\"),E=F(\"M4Physical:ExtractFunction\");\n const clean=s=>s.replace(/\\n\\/--[\\s\\S]*$/,\"\").trimEnd()+\"\\n\";\n const groups=[\n  {key:\"Tag0Gap2:TenAliases\",namespace:\"Actual196AZeroTenClockGapBound\",names:[\"Frame\",\"Guard\",\"step\",\"Next\",\"Certificate\",\"initial\",\"level\",\"certificate_mem\",\"next_mem\",\"TenRows\",\"physicalFrame\",\"physical_initial\",\"physical_next\",\"outer_one_forces_overflow_ten\",\"joined_tag_zero_gap_le_three\",\"ten_certificate_mem\",\"ten_next_mem\",\"ten_physical_initial\",\"ten_physical_next\",\"outer_one_overflow_ten\"]},\n  {key:\"M4Physical:Tagged\",namespace:\"Actual196AZeroTaggedClock.Base\",scope:[\"namespace Base\",\"end Base\"],names:[\"SixRows\"]},\n  {key:\"M4Physical:Tagged\",namespace:\"Actual196AZeroTaggedClock\",scope:[\"end Base\",null],names:[\"UpperFrame\",\"Frame\",\"PrefixGuard\",\"upperStep\",\"step\",\"initial\",\"UpperRows\",\"NineRows\",\"physicalUpper\",\"physicalFrame\",\"SixWitness\",\"ThreeWitness\",\"JoinedNine\",\"joined_rows\"]},\n  {key:\"M4Actual:SixClockCurrent\",namespace:\"Actual196AZeroSixClockGapBound\",names:[\"Frame\",\"step\"]},\n  {key:\"Onset14:FoundationSource\",namespace:\"Foundation defining namespaces\",names:[\"columnSum\",\"columnSum_bounded\",\"output\",\"output_bounded\",\"Canonical\",\"Admissible\",\"canonical_admissible\",\"nextColumns\",\"nextWidth\"]},\n  {key:\"SixteenTen:AcceptedPrevious\",namespace:\"ZeroGapASecondActual\",names:[\"previous_columns\"]},\n  {key:\"ShortActual:MainSource\",namespace:\"Actual196AZeroTagTwoSmallReturnActual\",names:[\"actual_A0_tag_two_gap_one\"]}\n ];\n const apis=[],checks=[];\n for(const g of groups){\n  const source=load(g.key),computed=P(source.raw);\n  const eq=computed.blob===source.pin.blob&&computed.sha256===source.pin.sha256&&computed.bytes===source.pin.bytes;\n  if(!eq)throw Error(\"source pin \"+g.key);\n  let scoped=source.raw;\n  if(g.scope){const start=scoped.indexOf(g.scope[0]),end=g.scope[1]?scoped.indexOf(g.scope[1],start):scoped.length;if(start<0||end<0)throw Error(\"scope\");scoped=scoped.slice(start,end);}\n  for(const name of g.names){\n   const span=clean(E(scoped,name).text);\n   if(!span.startsWith(\"def \"+name)&&!span.startsWith(\"structure \"+name)&&!span.startsWith(\"theorem \"+name)&&!span.startsWith(\"private theorem \"+name))throw Error(\"declaration \"+name);\n   apis.push({namespace:g.namespace,name,source:source.pin,defining_key:g.key,complete_body:span,span_pin:P(span)});\n   checks.push({name:\"exact full API \"+g.namespace+\".\"+name,pass:true});\n  }\n }\n const declarations=[];\n for(const row of load(\"Tag0Gap2:Sources\")){\n  const source=load(row.key);\n  for(const m of source.raw.matchAll(/^(?:private )?(?:theorem|def|structure|abbrev) (\\S+)/gm)){\n   const body=clean(E(source.raw,m[1]).text);\n   declarations.push({module:row.module,name:m[1],source:row.source,complete_body:body,span_pin:P(body)});\n  }\n }\n const full_sources=load(\"Tag0Gap2:FullSourceKeys\").map(key=>({key,pin:load(key).pin,raw:load(key).raw}));\n const object={schema:\"p196.actual196-tag0-gap2.full-source-api.v1\",status:\"SOURCE_ONLY_STRICT_PENDING\",sources:load(\"Tag0Gap2:Sources\"),full_sources,defining_apis:apis,candidate_declarations:declarations,checks,counts:{full_source_bodies:full_sources.length,full_source_bytes:full_sources.reduce((a,x)=>a+x.pin.bytes,0),defining_apis:apis.length,candidate_declarations:declarations.length},copied_construction:load(\"Tag0Gap2:ActualCopiedConstruction\"),preserved_actual_header:load(\"Tag0Gap2:ActualCopiedHeader\"),closure:load(\"Tag0Gap2:Closure\"),scope:\"Complete current source and exact defining bodies; metadata closure authority reused. No proof/compiler/AST/native invocation.\"};\n store(\"Tag0Gap2:APIObject\",object);return object.counts;\n}",
    "build_source_closure": "function(){\n const map=JSON.parse(JSON.stringify(load(\"M1Sixteen:ModuleMap\")));\n map[\"P196.Actual196AZeroTenClockGapBound\"]={...map[\"P196.Actual196AZeroTenClockGapBound\"],source:load(\"Tag0Gap2:TenAliases\").pin,body_key:\"Tag0Gap2:TenAliases\",qualification:\"Exact additive five-alias successor; original implementation bodies unchanged, independent alias review pending at author time.\"};\n for(const r of load(\"Tag0Gap2:Sources\"))map[r.module]={module:r.module,status:\"SOURCE_ONLY_STRICT_PENDING\",source:r.source,imports:r.imports,body_key:r.key};\n const roots=load(\"Tag0Gap2:Sources\").map(r=>r.module),seen=new Set(),active=new Set(),order=[],edges=[],std=[];\n function visit(m){\n  if(m===\"Std\"||m.startsWith(\"Std.\"))return;\n  if(seen.has(m))return;\n  if(active.has(m))throw Error(\"import cycle \"+m);\n  if(!map[m])throw Error(\"missing import \"+m);\n  active.add(m);\n  for(const d of map[m].imports){if(d===\"Std\"||d.startsWith(\"Std.\"))std.push([m,d]);else {edges.push([m,d]);visit(d);}}\n  active.delete(m);seen.add(m);order.push(m);\n }\n roots.forEach(visit);\n const records=order.map(m=>map[m]),accepted=records.filter(r=>r.status.startsWith(\"ACCEPTED\")).length;\n const closure={roots,accepted_authority:load(\"ActualHistory01:Metadata139Draft\").pin,current_earlier_clock_qualification:load(\"ShortActual:ClockQualification\").pin,ten_clock_additive_overlay:{source:load(\"Tag0Gap2:TenAliases\").pin,delta:load(\"Tag0Gap2:TenAliasDelta\").pin,provenance:load(\"Tag0Gap2:TenAliasProvenance\").pin},records,topological_order:order,project_edges:edges,std_edges:std,counts:{nodes:records.length,accepted_metadata:accepted,pending_source:records.length-accepted,project_edges:edges.length,std_edges:std.length},scope:\"Source dependency closure only. Accepted metadata is reused; no accepted binary read, rebuild or proof execution. Current global registry changes are not inferred.\"};\n store(\"Tag0Gap2:ModuleMap\",map);store(\"Tag0Gap2:Closure\",closure);\n return closure;\n}"
  },
  "input_for_reproduce_gap_two": {
    "ten_clock_source": "import P196.Actual196AZeroTaggedClock\n\n/-!\nThe tag0 history has a ninth predecessor with leading coefficient1.\nIts actual tenth predecessor must overflow with leading coefficient10.\nThis module adds that same predecessor to the exact tagged-row machine.\nThe closed finite certificates exclude six coefficient nines followed by9\nor16, giving tag0 m<=3 and the actual late A0 bound m<=4.\nAll dependencies and this source remain strict-pending.\n-/\n\nnamespace Actual196AZeroTenClockGapBound\n\nopen Lychrel196 DecimalDigits FoldedDecimal DecimalWidthGrowth\nopen OverflowCarryNormalization NormalizationBridge CarryHistory\nopen SevenColumnProjection Direct196Overflow\nopen Actual196AZeroEarlierInverse\n\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n\nstructure Frame where\n  rPrev : Nat\n  rLow : Nat\n  rHigh : Nat\n  inner : Actual196AZeroTaggedClock.Frame\n  deriving DecidableEq\n\ndef Guard (s : Frame) (a br : Nat) : Prop :=\n  s.rHigh = (s.rPrev + br) / 10 ∧\n    (br = a / 10 ∨ br = (a + 1) / 10) ∧\n    (a + s.rLow) % 10 + (s.rPrev + br) % 10 ≤ 18\n\ndef step (i wanted : Nat) (s : Frame)\n    (a br bx byy bz bw bu z4 z3 z2 z1 : Nat) : Option Frame :=\n  let x := (a + s.rLow) % 10 + (s.rPrev + br) % 10\n  if Guard s a br then\n    match Actual196AZeroTaggedClock.step 0 i wanted s.inner\n        x bx byy bz bw bu z4 z3 z2 z1 with\n    | none => none\n    | some q => some ⟨a,(a+s.rLow)/10,br,q⟩\n  else none\n\ndef Next (i wanted : Nat) (s t : Frame) : Prop :=\n  ∃ a : Fin 19, ∃ br bx byy bz bw bu z4 z3 z2 z1 : Fin 2,\n    step i wanted s a.val br.val bx.val byy.val bz.val\n      bw.val bu.val z4.val z3.val z2.val z1.val = some t\n\n/-- The upper four bit choices are checked before the six inner choices.\nThis is the same complete finite domain as Next, with early rejection. -/\ndef Certificate (i wanted : Nat) (s : Frame) (next : List Frame) : Prop :=\n  ∀ a : Fin 19, ∀ br bx byy bz : Fin 2,\n    if Guard s a.val br.val then\n      match Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper\n        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10) bx.val byy.val bz.val with\n      | none => True\n      | some (w,t) =>\n        ∀ bw bu z4 z3 z2 z1 : Fin 2,\n          match Actual196AZeroSixClockGapBound.step wanted s.inner.base w\n            bw.val bu.val z4.val z3.val z2.val z1.val with\n          | none => True\n          | some q => (⟨a.val,(a.val+s.rLow)/10,br.val,⟨t,q⟩⟩ : Frame) ∈ next\n    else True\n\ndef initial : Frame := ⟨10,1,1,Actual196AZeroTaggedClock.initial 0⟩\n\ndef level : Nat → List Frame\n  | 0 => [⟨10,1,1,⟨⟨0,0,0,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩⟩]\n  | 1 => [⟨1,0,0,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩,\n    ⟨10,1,1,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩]\n  | 2 => [⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩,\n    ⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩,\n    ⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩,\n    ⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩]\n  | 3 => [⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩⟩,\n    ⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩⟩]\n  | 4 => [⟨11,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩,\n    ⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩,\n    ⟨12,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩⟩⟩,\n    ⟨12,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩,\n    ⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩]\n  | 5 => [⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩,\n    ⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩]\n  | 6 => [⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,\n    ⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,\n    ⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,\n    ⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩,\n    ⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩,\n    ⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩]\n  | _ => []\n\nprivate theorem row_0_0 :\n    Certificate 1 9 (⟨10,1,1,⟨⟨0,0,0,0,0,0,0,1⟩,⟨9,0,1,10,1,1,0,0,0,0,0,0,0,0⟩⟩⟩) (level 1) := by\n  decide +kernel\n\nprivate theorem row_1_0 :\n    Certificate 2 9 (⟨1,0,0,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩) (level 2) := by\n  decide +kernel\n\nprivate theorem row_1_1 :\n    Certificate 2 9 (⟨10,1,1,⟨⟨0,0,0,0,0,1,0,1⟩,⟨9,0,1,9,1,0,0,1,0,0,0,0,0,1⟩⟩⟩) (level 2) := by\n  decide +kernel\n\nprivate theorem row_2_0 :\n    Certificate 3 9 (⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩) (level 3) := by\n  decide +kernel\n\nprivate theorem row_2_1 :\n    Certificate 3 9 (⟨7,0,0,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩) (level 3) := by\n  decide +kernel\n\nprivate theorem row_2_2 :\n    Certificate 3 9 (⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,0,0,0,0,1,0,1⟩⟩⟩) (level 3) := by\n  decide +kernel\n\nprivate theorem row_2_3 :\n    Certificate 3 9 (⟨16,1,1,⟨⟨0,0,1,0,1,1,1,1⟩,⟨11,1,1,1,0,0,1,1,0,1,0,0,1,1⟩⟩⟩) (level 3) := by\n  decide +kernel\n\nprivate theorem row_3_0 :\n    Certificate 4 9 (⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,0,1⟩⟩⟩) (level 4) := by\n  decide +kernel\n\nprivate theorem row_3_1 :\n    Certificate 4 9 (⟨9,0,1,⟨⟨0,1,0,0,1,0,1,1⟩,⟨0,0,0,2,0,0,0,1,0,1,1,0,1,1⟩⟩⟩) (level 4) := by\n  decide +kernel\n\nprivate theorem row_4_0 :\n    Certificate 5 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by\n  decide +kernel\n\nprivate theorem row_4_1 :\n    Certificate 5 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨2,0,0,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) (level 5) := by\n  decide +kernel\n\nprivate theorem row_4_2 :\n    Certificate 5 9 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,0⟩,⟨9,0,1,10,1,1,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by\n  decide +kernel\n\nprivate theorem row_4_3 :\n    Certificate 5 9 (⟨12,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨10,1,1,1,0,0,0,1,0,0,1,0,0,1⟩⟩⟩) (level 5) := by\n  decide +kernel\n\nprivate theorem row_4_4 :\n    Certificate 5 9 (⟨13,1,1,⟨⟨0,0,0,0,0,0,1,0⟩,⟨11,1,1,2,0,0,0,0,0,0,1,1,1,1⟩⟩⟩) (level 5) := by\n  decide +kernel\n\nprivate theorem row_5_0 :\n    Certificate 6 9 (⟨7,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩) (level 6) := by\n  decide +kernel\n\nprivate theorem row_5_1 :\n    Certificate 6 9 (⟨16,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,2,0,0,0,0,0,0,1,1,1,0⟩⟩⟩) (level 6) := by\n  decide +kernel\n\nprivate theorem row_6_0 :\n    Certificate 7 9 (⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem row_6_1 :\n    Certificate 7 9 (⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem row_6_2 :\n    Certificate 7 9 (⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem row_6_3 :\n    Certificate 7 9 (⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem row_6_4 :\n    Certificate 7 9 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem row_6_5 :\n    Certificate 7 9 (⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) (level 7) := by\n  decide +kernel\n\nprivate theorem level_step (n : Nat) (hn : n < 7) (s : Frame)\n    (hs : s ∈ level n) : Certificate (n+1) 9 s (level (n+1)) := by\n  have hcases : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega\n  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl\n    exact row_0_0\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl\n    · exact row_1_0\n    · exact row_1_1\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl | rfl | rfl\n    · exact row_2_0\n    · exact row_2_1\n    · exact row_2_2\n    · exact row_2_3\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl\n    · exact row_3_0\n    · exact row_3_1\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl | rfl | rfl | rfl\n    · exact row_4_0\n    · exact row_4_1\n    · exact row_4_2\n    · exact row_4_3\n    · exact row_4_4\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl\n    · exact row_5_0\n    · exact row_5_1\n  · simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl\n    · exact row_6_0\n    · exact row_6_1\n    · exact row_6_2\n    · exact row_6_3\n    · exact row_6_4\n    · exact row_6_5\n\nprivate theorem return_row_0 :\n    Certificate 7 16 (⟨2,0,0,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem return_row_1 :\n    Certificate 7 16 (⟨7,0,0,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem return_row_2 :\n    Certificate 7 16 (⟨9,0,1,⟨⟨0,1,0,0,1,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem return_row_3 :\n    Certificate 7 16 (⟨9,0,1,⟨⟨0,1,1,0,1,0,1,0⟩,⟨1,0,0,1,0,0,0,1,0,0,1,0,1,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem return_row_4 :\n    Certificate 7 16 (⟨11,1,1,⟨⟨0,0,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem return_row_5 :\n    Certificate 7 16 (⟨16,1,1,⟨⟨0,1,1,0,0,1,1,1⟩,⟨0,0,0,0,0,0,0,1,0,1,1,1,0,0⟩⟩⟩) [] := by\n  decide +kernel\n\nprivate theorem no_return_certificate (s : Frame) (hs : s ∈ level 6) :\n    Certificate 7 16 s [] := by\n  simp only [level,List.mem_cons,List.not_mem_nil,or_false] at hs\n  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl\n  · exact return_row_0\n  · exact return_row_1\n  · exact return_row_2\n  · exact return_row_3\n  · exact return_row_4\n  · exact return_row_5\n\nprivate theorem certificate_mem (i wanted : Nat) (s t : Frame)\n    (next : List Frame) (hc : Certificate i wanted s next)\n    (hn : Next i wanted s t) : t ∈ next := by\n  obtain ⟨a,br,bx,byy,bz,bw,bu,z4,z3,z2,z1,hstep⟩ := hn\n  have htop := hc a br bx byy bz\n  by_cases hg : Guard s a.val br.val\n  · simp only [if_pos hg] at htop\n    cases hu : Actual196AZeroTaggedClock.upperStep 0 i s.inner.upper\n        ((a.val+s.rLow)%10+(s.rPrev+br.val)%10)\n        bx.val byy.val bz.val with\n    | none =>\n        have hbad : (none : Option Frame) = some t := by\n          simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu]\n            using hstep\n        cases hbad\n    | some pair =>\n        obtain ⟨w,upper⟩ := pair\n        simp only [hu] at htop\n        have hlow := htop bw bu z4 z3 z2 z1\n        cases hb : Actual196AZeroSixClockGapBound.step wanted s.inner.base w\n            bw.val bu.val z4.val z3.val z2.val z1.val with\n        | none =>\n            have hbad : (none : Option Frame) = some t := by\n              simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu,hb]\n                using hstep\n            cases hbad\n        | some base =>\n            have ht :\n                (⟨a.val,(a.val+s.rLow)/10,br.val,⟨upper,base⟩⟩ : Frame) = t :=\n              Option.some.inj (by\n                simpa only [step,if_pos hg,Actual196AZeroTaggedClock.step,hu,hb]\n                  using hstep)\n            have hm :\n                (⟨a.val,(a.val+s.rLow)/10,br.val,⟨upper,base⟩⟩ : Frame) ∈ next := by\n              simpa only [hb] using hlow\n            exact ht ▸ hm\n  · have hbad : (none : Option Frame) = some t := by\n      simpa only [step,if_neg hg] using hstep\n    cases hbad\n\nprivate theorem next_mem (n : Nat) (hn : n < 7) (s t : Frame)\n    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :\n    t ∈ level (n+1) :=\n  certificate_mem (n+1) 9 s t (level (n+1)) (level_step n hn s hs) hst\n\nprivate theorem no_seventh_step (f : Nat → Frame)\n    (h0 : f 0 = initial)\n    (hnext : ∀ n, n < 6 → Next (n+1) 9 (f n) (f (n+1)))\n    (htail : Next 7 9 (f 6) (f 7) ∨ Next 7 16 (f 6) (f 7)) :\n    False := by\n  have hmem : ∀ n, n ≤ 6 → f n ∈ level n := by\n    intro n\n    induction n with\n    | zero =>\n        intro _hn\n        rw [h0]\n        decide +kernel\n    | succ n ih =>\n        intro hn\n        exact next_mem n (by omega) (f n) (f (n+1))\n          (ih (by omega)) (hnext n (by omega))\n  rcases htail with h9 | h16\n  · have hbad := next_mem 6 (by decide) (f 6) (f 7)\n      (hmem 6 (by decide)) h9\n    simpa only [level,List.not_mem_nil] using hbad\n  · have hbad := certificate_mem 7 16 (f 6) (f 7) []\n      (no_return_certificate (f 6) (hmem 6 (by decide))) h16\n    exact List.not_mem_nil hbad\n\n/-- The same nine actual rows plus their genuine overflowing predecessor. -/\nstructure TenRows (L : Nat) (p v1 v2 v3 v4 u w z y x r : Nat → Nat) : Prop where\n  nine : Actual196AZeroTaggedClock.NineRows 0 L p v1 v2 v3 v4 u w z y x\n  ar : Admissible (L-3) r\n  cr : carry r (L-3) = 1\n  head : r 0 = 10\n  rx : ∀ i, i < L-2 → nextColumns r (L-3) i = x i\n\ndef physicalFrame (L i : Nat) (v1 v2 v3 v4 u w z y x r : Nat → Nat) : Frame :=\n  ⟨r (i-1),carry r i,carry r (L-3-i+1),\n    Actual196AZeroTaggedClock.physicalFrame 0 L i v1 v2 v3 v4 u w z y x⟩\n\n/- The next three scalar helpers are exact attributed reuse from\nActual196AZeroSixClockGapBound; only the added row is new here. -/\nprivate theorem reverse_choice (q : Nat → Nat) (N i : Nat)\n    (ha : Admissible N q) (hi : i < N) :\n    carry q (N-i) = q i / 10 ∨ carry q (N-i) = (q i + 1) / 10 := by\n  have h := (folded_carry_transition q N i hi ha.2.2.2.1).2\n  have hb := carry_bounded q N ha.2.2.1 (N-1-i) (by omega)\n  have hcases : carry q (N-1-i) = 0 ∨ carry q (N-1-i) = 1 := by omega\n  rcases hcases with hz | ho\n  · rw [hz,Nat.add_zero] at h\n    exact Or.inl h\n  · rw [ho] at h\n    exact Or.inr h\n\nprivate theorem overflow_adjacent_digits (q : Nat → Nat) (N i : Nat)\n    (ha : Admissible N q) (hc : carry q N = 1)\n    (hi0 : 0 < i) (hi : i < N) :\n    nextColumns q N i =\n      (q i + carry q i) % 10 + (q (i-1) + carry q (N-i)) % 10 := by\n  have hd := folded_delay_update q N (i-1) (by omega) ha.2.2.2.1\n  rw [show i-1+1=i by omega,\n    show N-1-(i-1)=N-i by omega] at hd\n  rw [folded_emission_overflow q N i hi hc,hd]\n\nprivate theorem preceding_reverse (q : Nat → Nat) (N i : Nat)\n    (ha : Admissible N q) (hi0 : 0 < i) (hi : i < N) :\n    carry q (N-i+1) = (q (i-1) + carry q (N-i)) / 10 := by\n  have h := (folded_carry_transition q N (i-1) (by omega) ha.2.2.2.1).2\n  simpa only [show N-(i-1)=N-i+1 by omega,\n    show N-1-(i-1)=N-i by omega] using h\n\n\nprivate theorem carry_lt_two (q : Nat → Nat) (N k : Nat)\n    (ha : Admissible N q) (hk : k ≤ N) : carry q k < 2 := by\n  have h := carry_bounded q N ha.2.2.1 k hk\n  omega\n\nprivate theorem physical_initial (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :\n    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial := by\n  have hwidth := h.nine.base.width\n  have hi : L-3-1+1 = L-3 := by omega\n  have hlow : carry r 1 = 1 := by\n    change (r 0 + 0) / 10 = 1\n    rw [h.head]\n  have hb := Actual196AZeroTaggedClock.physical_initial 0 L\n    p v1 v2 v3 v4 u w z y x h.nine\n  simp only [physicalFrame,initial,Nat.reduceSub,hi,h.head,hlow,h.cr,hb]\n\nprivate theorem physical_step_eq (wanted L i : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r)\n    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :\n    step i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (r i) (carry r (L-3-i))\n      (carry x (L-3-i)) (carry y (L-3-i)) (carry z (L-3-i))\n      (carry w (L-2-i)) (carry u (L-1-i))\n      (carry v4 (L-1-i)) (carry v3 (L-1-i))\n      (carry v2 (L-1-i)) (carry v1 (L-1-i)) =\n      some (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) := by\n  have h8 : eighthGrowth 0 = 0 := rfl\n  have h9 : ninthGrowth 0 = 0 := rfl\n  have ax : Admissible (L-2) x := by\n    simpa only [h8,h9,Nat.sub_zero] using h.nine.upper.ax\n  have hemit : x i =\n      (r i + carry r i) % 10 + (r (i-1) + carry r (L-3-i)) % 10 :=\n    (h.rx i (by omega)).symm.trans\n      (overflow_adjacent_digits r (L-3) i h.ar h.cr hi0 hi)\n  have hback := preceding_reverse r (L-3) i h.ar hi0 hi\n  have hchoice := reverse_choice r (L-3) i h.ar hi\n  have hguard : Guard (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (r i) (carry r (L-3-i)) := by\n    dsimp only [Guard,physicalFrame]\n    refine ⟨hback,hchoice,?_⟩\n    rw [←hemit]\n    exact ax.2.2.1 i (by omega)\n  have hb := Actual196AZeroTaggedClock.physical_step_eq 0 wanted L i\n    p v1 v2 v3 v4 u w z y x h.nine hi0 (by omega) hemitted\n  have hbase :\n      Actual196AZeroTaggedClock.step 0 i wanted\n        (Actual196AZeroTaggedClock.physicalFrame 0 L i v1 v2 v3 v4 u w z y x)\n        (x i) (carry x (L-3-i)) (carry y (L-3-i)) (carry z (L-3-i))\n        (carry w (L-2-i)) (carry u (L-1-i))\n        (carry v4 (L-1-i)) (carry v3 (L-1-i))\n        (carry v2 (L-1-i)) (carry v1 (L-1-i)) =\n        some (Actual196AZeroTaggedClock.physicalFrame 0 L (i+1)\n          v1 v2 v3 v4 u w z y x) := by\n    simpa only [h8,h9,Nat.sub_zero,Nat.add_zero,\n      show L-2-1-i=L-3-i by omega] using hb\n  dsimp only [step,physicalFrame]\n  rw [if_pos hguard,←hemit,hbase]\n  simp only [show i+1-1=i by omega,\n    show L-3-(i+1)+1=L-3-i by omega,carry]\n\nprivate theorem physical_next (wanted L i : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r)\n    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :\n    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) := by\n  have h8 : eighthGrowth 0 = 0 := rfl\n  have h9 : ninthGrowth 0 = 0 := rfl\n  have ax : Admissible (L-2) x := by\n    simpa only [h8,h9,Nat.sub_zero] using h.nine.upper.ax\n  have ay : Admissible (L-2) y := by\n    simpa only [h8,Nat.sub_zero] using h.nine.upper.ay\n  refine ⟨⟨r i,by have := h.ar.2.2.1 i hi; omega⟩,\n    ⟨carry r (L-3-i),carry_lt_two r (L-3) _ h.ar (by omega)⟩,\n    ⟨carry x (L-3-i),carry_lt_two x (L-2) _ ax (by omega)⟩,\n    ⟨carry y (L-3-i),carry_lt_two y (L-2) _ ay (by omega)⟩,\n    ⟨carry z (L-3-i),carry_lt_two z (L-2) _ h.nine.upper.az (by omega)⟩,\n    ⟨carry w (L-2-i),carry_lt_two w (L-2) _ h.nine.base.aw (by omega)⟩,\n    ⟨carry u (L-1-i),carry_lt_two u (L-1) _ h.nine.base.au (by omega)⟩,\n    ⟨carry v4 (L-1-i),carry_lt_two v4 L _ h.nine.base.a4 (by omega)⟩,\n    ⟨carry v3 (L-1-i),carry_lt_two v3 L _ h.nine.base.a3 (by omega)⟩,\n    ⟨carry v2 (L-1-i),carry_lt_two v2 L _ h.nine.base.a2 (by omega)⟩,\n    ⟨carry v1 (L-1-i),carry_lt_two v1 L _ h.nine.base.a1 (by omega)⟩,?_⟩\n  exact physical_step_eq wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted\n\n/-- The extra overflowing row excludes six initial nines followed by9 or16.\nAll ten rows and their ordinary links are the same throughout. -/\ntheorem tag_zero_no_seventh_nine_or_return (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) (hL : 11 ≤ L)\n    (hnines : ∀ i, 1 ≤ i → i ≤ 6 → p i = 9)\n    (htail : p 7 = 9 ∨ p 7 = 16) : False := by\n  apply no_seventh_step\n    (fun n => physicalFrame L (n+1) v1 v2 v3 v4 u w z y x r)\n  · exact physical_initial L p v1 v2 v3 v4 u w z y x r h\n  · intro n hn\n    exact physical_next 9 L (n+1) p v1 v2 v3 v4 u w z y x r h\n      (by omega) (by omega) (hnines (n+1) (by omega) (by omega))\n  · rcases htail with h9 | h16\n    · exact Or.inl (physical_next 9 L 7 p v1 v2 v3 v4 u w z y x r h\n        (by decide) (by omega) h9)\n    · exact Or.inr (physical_next 16 L 7 p v1 v2 v3 v4 u w z y x r h\n        (by decide) (by omega) h16)\n\nprivate theorem outer_one_forces_overflow_ten (q : Nat → Nat) (N : Nat)\n    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :\n    carry q N = 1 ∧ q 0 = 10 := by\n  have hpos := ha.2.1\n  have hq0 := ha.2.2.1 0 ha.1\n  have hb := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)\n  have hlb := carry_bounded q N ha.2.2.1 1 (by have := ha.1; omega)\n  have hrb := carry_bounded q N ha.2.2.1 (N-1) (by omega)\n  have hl : carry q 1 = q 0 / 10 := by\n    change (q 0 + 0) / 10 = q 0 / 10\n    rw [Nat.add_zero]\n  have hr := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2\n  simp only [Nat.sub_zero] at hr\n  by_cases hg : carry q N = 0\n  · have he := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hg\n    have hc0 : carry q 0 = 0 := rfl\n    simp only [Nat.zero_add,Nat.sub_zero,hg,hc0,Nat.add_zero] at he\n    exfalso\n    omega\n  · have hone : carry q N = 1 := by omega\n    have he := next_column_overflow_outer q N ha.1 hone\n    exact ⟨hone,by omega⟩\n\n/-- The common tag0 witness has a genuine tenth predecessor. Its\noverflowing head10 supplies the extra row used in the finite obstruction. -/\ntheorem joined_tag_zero_gap_le_three (t L m : Nat)\n    (d e1 e2 e3 e4 e5 e6 e7 e8 e9 : Nat → Nat)\n    (hjoined : Actual196AZeroTaggedClock.JoinedNine t L 0\n      d e1 e2 e3 e4 e5 e6 e7 e8 e9)\n    (ht : 10 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+7 ≤ L)\n    (hhead : columnSum d L 0 = 16)\n    (hnines : ∀ i, 1 ≤ i → i < m+3 → columnSum d L i = 9)\n    (htail : columnSum d L (m+3) = 16) : m ≤ 3 := by\n  apply Classical.byContradiction\n  intro hmnot\n  have hm4 : 4 ≤ m := by omega\n  have rows := Actual196AZeroTaggedClock.joined_rows t L 0\n    d e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hhead\n  have hthree := hjoined.2\n  obtain ⟨_hj,_he7,_he8,he9,_hc7,_hp7,_hsecond,_hc8,_hp8,_hc9,hp9,\n    _hs7,_hs8,_hs9⟩ := hthree\n  have h8 : eighthGrowth 0 = 0 := rfl\n  have h9 : ninthGrowth 0 = 0 := rfl\n  simp only [h8,h9,Nat.sub_zero] at he9 hp9\n  obtain ⟨e10,K,he10,hW,hcols⟩ :=\n    ZeroGapASecondActual.previous_columns (t-6-3) (L-2) e9 (by omega) he9\n  let p := columnSum d L\n  let v1 := columnSum e1 L\n  let v2 := columnSum e2 L\n  let v3 := columnSum e3 L\n  let v4 := columnSum e4 L\n  let u := columnSum e5 (L-1)\n  let w := columnSum e6 (L-2)\n  let z := columnSum e7 (L-2)\n  let y := columnSum e8 (L-2)\n  let x := columnSum e9 (L-2)\n  let r := columnSum e10 K\n  change nextWidth r K = L-2 at hW\n  change (∀ i, i < L-2 → nextColumns r K i = x i) at hcols\n  have ha : Admissible K r := canonical_admissible _ _ _ he10\n  have hp0 : nextColumns r K 0 = 1 :=\n    (hcols 0 (by omega)).trans hp9.1\n  obtain ⟨hc,hr0⟩ := outer_one_forces_overflow_ten r K ha hp0\n  have hKL : K = L-3 := by\n    have hw := hW\n    simp only [nextWidth,hc,Nat.one_ne_zero,if_false] at hw\n    omega\n  subst K\n  have hten : TenRows L p v1 v2 v3 v4 u w z y x r :=\n    ⟨rows,ha,hc,hr0,hcols⟩\n  have hlast : p 7 = 9 ∨ p 7 = 16 := by\n    by_cases hm_eq : m = 4\n    · right\n      simpa only [hm_eq,Nat.reduceAdd] using htail\n    · exact Or.inl (hnines 7 (by decide) (by omega))\n  exact tag_zero_no_seventh_nine_or_return L p v1 v2 v3 v4 u w z y x r\n    hten (by omega) (fun i hi hi6 => hnines i hi (by omega)) hlast\n\n/-- The late actual nonfull A0 family has only the four small positive gaps.\nThe canonical nine-row tag and its genuine extra tag0 predecessor are\nretained; no scalar completion substitutes for an actual orbit row. -/\ntheorem actual_A0_gap_le_four (t L m : Nat) (d : Nat → Nat)\n    (ht : 113 ≤ t) (hm : 1 ≤ m) (hwide : 2*m+9 ≤ L)\n    (hcan : Canonical (orbit 196 t) d L)\n    (hp : wordPrefix (columnSum d L) (m+5) = ZeroGapA.target m 0) :\n    m ≤ 4 := by\n  obtain ⟨e,f,g,h,_he,_hf,_hg,_hh,_hce,_hcf,_hcg,_hch,\n    _hsource,_hrow,hh0,hrun,hreturn,_hse,_hsf,_hsg,_hsh,\n    j,e1,e2,e3,e4,e5,e6,e7,e8,e9,hjoined,htags,_hm6⟩ :=\n    Actual196AZeroTaggedClock.actual_A0_tagged_earlier\n      t L m d ht hm hwide hcan hp\n  rcases htags with hz | htwo\n  · subst j\n    have hm3 := joined_tag_zero_gap_le_three (t-4) (L-2) m\n      h e1 e2 e3 e4 e5 e6 e7 e8 e9 hjoined (by omega) hm\n      (by omega) hh0 (fun i hi him => (hrun i hi him).1) hreturn\n    omega\n  · exact htwo.2\n\n/- Public proof aliases for exact same-row continuation. Every existing\nstatement, proof body, finite certificate and printed endpoint is unchanged. -/\n\ntheorem ten_certificate_mem (i wanted : Nat) (s t : Frame)\n    (next : List Frame) (hc : Certificate i wanted s next)\n    (hn : Next i wanted s t) : t ∈ next :=\n  certificate_mem i wanted s t next hc hn\n\ntheorem ten_next_mem (n : Nat) (hn : n < 7) (s t : Frame)\n    (hs : s ∈ level n) (hst : Next (n+1) 9 s t) :\n    t ∈ level (n+1) :=\n  next_mem n hn s t hs hst\n\ntheorem ten_physical_initial (L : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r) :\n    physicalFrame L 1 v1 v2 v3 v4 u w z y x r = initial :=\n  physical_initial L p v1 v2 v3 v4 u w z y x r h\n\ntheorem ten_physical_next (wanted L i : Nat)\n    (p v1 v2 v3 v4 u w z y x r : Nat → Nat)\n    (h : TenRows L p v1 v2 v3 v4 u w z y x r)\n    (hi0 : 0 < i) (hi : i < L-3) (hemitted : p i = wanted) :\n    Next i wanted (physicalFrame L i v1 v2 v3 v4 u w z y x r)\n      (physicalFrame L (i+1) v1 v2 v3 v4 u w z y x r) :=\n  physical_next wanted L i p v1 v2 v3 v4 u w z y x r h hi0 hi hemitted\n\ntheorem outer_one_overflow_ten (q : Nat → Nat) (N : Nat)\n    (ha : Admissible N q) (hp : nextColumns q N 0 = 1) :\n    carry q N = 1 ∧ q 0 = 10 :=\n  outer_one_forces_overflow_ten q N ha hp\n\n#print axioms tag_zero_no_seventh_nine_or_return\n#print axioms joined_tag_zero_gap_le_three\n#print axioms actual_A0_gap_le_four\n\nend Actual196AZeroTenClockGapBound\n",
    "specs": [
      {
        "grow": 1,
        "prefix": [
          10
        ]
      },
      {
        "grow": 0,
        "prefix": [
          1,
          2,
          8
        ]
      },
      {
        "grow": 0,
        "prefix": [
          2,
          4,
          17
        ]
      },
      {
        "grow": 0,
        "prefix": [
          4,
          9,
          15
        ]
      },
      {
        "grow": 1,
        "prefix": [
          9
        ]
      },
      {
        "grow": 1,
        "prefix": [
          10
        ]
      },
      {
        "grow": 0,
        "prefix": [
          1
        ]
      },
      {
        "grow": 0,
        "prefix": [
          2
        ]
      },
      {
        "grow": 0,
        "prefix": [
          4
        ]
      },
      {
        "grow": 0,
        "prefix": [
          8
        ]
      }
    ]
  },
  "expected_reproduction": {
    "checks": [
      {
        "column": 5,
        "frame": 0,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      },
      {
        "column": 5,
        "frame": 1,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 2
      },
      {
        "column": 5,
        "frame": 2,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      },
      {
        "column": 5,
        "frame": 3,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      },
      {
        "column": 5,
        "frame": 4,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      },
      {
        "column": 6,
        "frame": 0,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      },
      {
        "column": 6,
        "frame": 1,
        "pass": true,
        "direct_vectors": 19456,
        "edges": 0
      }
    ],
    "frontiers": [
      [
        [
          11,
          1,
          1,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          0,
          1,
          0,
          0,
          1,
          0,
          0,
          0,
          1,
          0,
          0,
          1,
          0,
          0,
          1
        ],
        [
          11,
          1,
          1,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          1,
          2,
          0,
          0,
          2,
          0,
          0,
          0,
          0,
          0,
          0,
          1,
          1,
          1,
          1
        ],
        [
          12,
          1,
          1,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          0,
          9,
          0,
          1,
          10,
          1,
          1,
          0,
          1,
          0,
          0,
          1,
          0,
          0,
          1
        ],
        [
          12,
          1,
          1,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          1,
          10,
          1,
          1,
          1,
          0,
          0,
          0,
          1,
          0,
          0,
          1,
          0,
          0,
          1
        ],
        [
          13,
          1,
          1,
          0,
          0,
          0,
          0,
          0,
          0,
          1,
          0,
          11,
          1,
          1,
          2,
          0,
          0,
          0,
          0,
          0,
          0,
          1,
          1,
          1,
          1
        ]
      ],
      [
        [
          7,
          0,
          0,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          1,
          0,
          0,
          0,
          2,
          0,
          0,
          0,
          1,
          0,
          0,
          1,
          0,
          1,
          1
        ],
        [
          16,
          1,
          1,
          0,
          0,
          1,
          0,
          0,
          1,
          1,
          1,
          0,
          0,
          0,
          2,
          0,
          0,
          0,
          1,
          0,
          0,
          1,
          0,
          1,
          1
        ]
      ],
      []
    ],
    "transitions": [
      {
        "column": 5,
        "wanted": 16,
        "edges": [
          {
            "output": 16,
            "next": [
              7,
              0,
              0,
              0,
              0,
              1,
              0,
              0,
              1,
              1,
              1,
              0,
              0,
              0,
              2,
              0,
              0,
              0,
              1,
              0,
              0,
              1,
              0,
              1,
              1
            ],
            "input": 7,
            "bits": [
              0,
              1,
              1,
              1,
              0,
              0,
              1,
              0,
              0,
              1
            ],
            "from": 1
          },
          {
            "output": 16,
            "next": [
              16,
              1,
              1,
              0,
              0,
              1,
              0,
              0,
              1,
              1,
              1,
              0,
              0,
              0,
              2,
              0,
              0,
              0,
              1,
              0,
              0,
              1,
              0,
              1,
              1
            ],
            "input": 16,
            "bits": [
              1,
              1,
              1,
              1,
              0,
              0,
              1,
              0,
              0,
              1
            ],
            "from": 1
          }
        ]
      },
      {
        "column": 6,
        "wanted": null,
        "edges": []
      }
    ],
    "input_count": 136192,
    "scope": "Pure finite data only; no Lean or kernel execution."
  },
  "source_snapshot_locator": {
    "api_package": {
      "blob": "ec0ae8a42ac6016ed05c04a3c86a047f317e5bfd",
      "sha256": "7debab3f854964a4c4e0bd155ef51ae2d4f37d8e2a5ec3142ca411831d82cd60",
      "bytes": 623131,
      "mode": 292
    },
    "full_source_array": "full_sources",
    "keys": [
      "Tag0Gap2:FiniteSource",
      "Tag0Gap2:ActualSource",
      "Tag0Gap2:TenAliases",
      "M4Physical:Tagged",
      "M4Actual:SixClockCurrent",
      "Onset14:FoundationSource",
      "SixteenTen:AcceptedPrevious",
      "ShortActual:MainSource"
    ]
  },
  "author_checks_locator": {
    "audit_package": {
      "blob": "13ba15c608153b08bafd464972418c2b89ef58de",
      "sha256": "0e91d1c96aa3cee56e48158c6122aa13ac35eaa77a9c344cc32ebae819aa2295",
      "bytes": 104398,
      "mode": 292
    },
    "checks": "checks"
  },
  "declaration_extractor": "function(raw,name,index=0){const hits=[...raw.matchAll(new RegExp(\"^(?:private )?(?:def|theorem|structure|abbrev) \"+name+\"(?=[\\\\s(:])\",\"gm\"))];if(!hits[index])throw Error(name);const start=hits[index].index,tail=raw.slice(start+1),endHit=/\\n(?:private )?(?:def|theorem|structure|abbrev|instance|end|namespace|#print)\\b/.exec(tail),end=endHit?start+1+endHit.index+1:raw.length;return{start,end,text:raw.slice(start,end)};}",
  "pin_function": "function(raw){const F=k=>Function(\"return (\"+load(k)+\")\")(),utf8=F(\"DataUtf8Function\"),b=utf8(raw),h=utf8(\"blob \"+b.length+\"\\0\"),all=new Uint8Array(h.length+b.length);all.set(h);all.set(b,h.length);return{blob:F(\"DataSha1BytesFunction\")(all),sha256:F(\"DataSha256BytesFastFunction\")(b),bytes:b.length,mode:292};}",
  "codec_bundle": {
    "blob": "c730c21af7cff9de7ddbd667d6105909d6e1e3d0",
    "sha256": "61f7d7ab76d8f29177d16451b1520c34011e98013debde6fbe7c5d70a397cec3",
    "bytes": 11407
  },
  "harness_corrections": [
    {
      "location": "alias header extraction",
      "original_expectation": "all five original proofs use := by",
      "actual": "next_mem is a term-bodied theorem using :=",
      "correction": "split the exact old header at := for both term and tactic bodies",
      "candidate_source_changed": false
    }
  ],
  "qualifications": [
    "reproduce_gap_two is self-contained except its explicitly passed JSON input.",
    "complete_author_audit documents the store-keyed author orchestration; its exact full sources and extracted declarations are in the API package.",
    "The TenClock additive alias review is a separate independent condition at package creation."
  ]
}
