"use strict";
function declarations(source) {
  const starts=[...source.matchAll(/^(?:private )?(?:def|theorem) ([A-Za-z0-9_]+)\b/gm)],out={};
  for(let i=0;i<starts.length;i++){
    const start=starts[i].index;
    let end=i+1<starts.length?starts[i+1].index:source.indexOf("\nend ",start);
    if(end<0)end=source.length;
    const doc=source.indexOf("\n/--",start);
    if(doc>=0&&doc<end)end=doc;
    out[starts[i][1]]=source.slice(start,end).trimEnd();
  }
  return out;
}
function stripComments(source){
  let result="",depth=0;
  for(let i=0;i<source.length;i++){
    if(source.slice(i,i+2)==="/-"){depth++;i++;continue;}
    if(depth&&source.slice(i,i+2)==="-/"){depth--;i++;continue;}
    if(depth)continue;
    if(source.slice(i,i+2)==="--"){while(i<source.length&&source[i]!=="\n")i++;result+="\n";continue;}
    result+=source[i];
  }
  if(depth)throw new Error("Unclosed Lean comment");
  return result;
}
function headers(source,module,isAudit){
  return [...source.matchAll(isAudit?/^example\b/gm:/^theorem ([A-Za-z0-9_]+)\b/gm)].map(m=>({name:isAudit?null:module+"."+m[1],raw:source.slice(m.index+m[0].length,source.indexOf(":=",m.index+m[0].length))}));
}
function binderNames(raw){
  let depth=0,end=-1;
  for(let i=0;i<raw.length;i++){
    if("([{".includes(raw[i]))depth++;
    if(")]}".includes(raw[i]))depth--;
    if(raw[i]===":"&&depth===0){end=i;break;}
  }
  if(end<0)throw new Error("Missing declaration result colon");
  return [...raw.slice(0,end).matchAll(/\(([^:()]+):/g)].flatMap(m=>m[1].trim().split(/\s+/));
}
function run(input,H){
  const checks=[],check=(group,name,pass,details=null)=>checks.push({group,name,pass:!!pass,...(details===null?{}:{details})});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),refs=new Map();
  for(const ref of input.references){
    check("custody","whole reference pin: "+ref.alias,typeof ref.text==="string"&&eq(H(ref.text),ref.pin));
    check("custody","unique reference: "+ref.alias,!refs.has(ref.alias));refs.set(ref.alias,ref);
  }
  const get=alias=>{if(!refs.has(alias))throw new Error("Missing reference "+alias);return refs.get(alias).text;},parse=alias=>JSON.parse(get(alias));
  const source=get("core/sources/TenThirteenThreeNineObstruction.lean.txt"),audit=get("core/sources/ImportedAudit.lean.txt");
  const api=parse("bound/API_BINDINGS.json"),types=parse("core/PUBLIC_TYPES.json"),donors=parse("core/DONOR_BINDINGS.json"),binding=parse("bound/binding/ACTUAL_SOURCE_BINDING.json");
  const metadata=parse("actual-git-evidence"),author=parse("current/author_checks/AUTHOR_REPORT.json");
  const module="P196.Actual196NongrowthAdjacency.TenThirteenThreeNineObstruction";
  const names=["admissible_one_six_twelve_thirteen_incoming","actual196_one_six_twelve_thirteen_incoming","admissible_one_six_twelve_thirteen_fifth_ge_five","actual196_one_six_twelve_thirteen_fifth_ge_five","actual196_ten_thirteen_three_nine_impossible"],endpoints=names.map(n=>module+"."+n);
  const rawLengths=[620,1154,226,239,219],counts=[8,9,8,9,9],publicHeaders=headers(source,module,false),auditHeaders=headers(audit,module,true);
  const current=declarations(source),utility=declarations(get("utility_donor")),scalar=declarations(get("scalar_donor"));
  check("scope","exact source authority",input.source_commit==="b30f67d84b8745f0c375d73d4712bcfabd19094e");
  check("scope","exact author final",input.author_final==="053de33db13497df80c8e27adabdcd323f69dc9f");
  check("scope","fixed module",input.module===module&&api.module===module);
  check("scope","exact two source imports",eq([...source.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"]));
  check("scope","audit imports exact current module",eq([...audit.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[module]));
  check("scope","complete42 declarations",Object.keys(current).length===42);
  check("scope","37 private declarations",[...source.matchAll(/^private (?:def|theorem) /gm)].length===37);
  check("scope","five public endpoints only",eq(publicHeaders.map(x=>x.name),endpoints));
  check("scope","five complete audit examples",auditHeaders.length===5);
  check("scope","no introduced axiom or proof placeholder",!/^\s*(?:axiom|constant|opaque|unsafe)\b|\b(?:sorry|admit|sorryAx|native_decide|run_tac|run_elab)\b/m.test(stripComments(source)));
  check("scope","Std-compatible proof vocabulary",!/\b(?:by_contra|norm_num|linarith|nlinarith|aesop)\b/.test(stripComments(source)));
  check("scope","strict source options",source.includes("set_option autoImplicit false")&&source.includes("set_option Elab.async false")&&source.includes("set_option maxHeartbeats 4000000"));
  const maps={full_public_types:{},full_expanded_types:{},raw_public_types:{},raw_expanded_types:{}},orders={},callers={};
  for(let i=0;i<endpoints.length;i++){
    const name=endpoints[i],p=publicHeaders[i],a=auditHeaders[i];
    maps.raw_public_types[name]=p.raw;maps.raw_expanded_types[name]=a.raw;maps.full_public_types[name]=p.raw.trim();maps.full_expanded_types[name]=a.raw.trim();orders[name]=binderNames(p.raw);
    const callLines=[...audit.matchAll(new RegExp("^  exact "+name.replaceAll(".","\\.")+" ([^\\n]+)$","gm"))],args=callLines.length===1?callLines[0][1].trim().split(/\s+/):[];
    callers[name]={name,args};
    check("API","raw bytes "+names[i],H(p.raw).bytes===rawLengths[i]&&H(a.raw).bytes===rawLengths[i]);
    check("API","whole raw source/audit equality "+names[i],p.raw===a.raw);
    check("API","explicit binder count "+names[i],orders[name].length===counts[i]);
    check("API","exact qualified caller "+names[i],callLines.length===1&&eq(args,orders[name]));
    for(const key of Object.keys(maps)){
      check("API",key+" current API "+names[i],api[key][name]===maps[key][name]);
      check("API",key+" PUBLIC_TYPES "+names[i],types[key][name]===maps[key][name]);
    }
    check("API","argument order "+names[i],eq(api.argument_order[name],orders[name]));
    check("API","caller vector "+names[i],eq(api.audit_callers[name],callers[name]));
    check("API","caller count "+names[i],api.explicit_argument_counts[name]===counts[i]);
  }
  check("API","complete endpoint order",eq(api.endpoints,endpoints));
  check("API","numeric imported five",api.explicit_imported_types===5&&api.full_type_count===5&&api.full_endpoint_count===5);
  check("API","four maps have exact keys",Object.keys(maps).every(k=>eq(Object.keys(api[k]),endpoints)&&eq(Object.keys(types[k]),endpoints)));
  check("API","trimmed endpoint-map representation",api.source_review_representation==="standard-endpoint-maps-trimmed");
  for(const role of ["source","audit"]){
    check("API",role+" authority",api[role].commit===input.source_commit);
    for(const alias of role==="source"?["source_commit","source_origin_commit","source_origin"]:["audit_commit","audit_origin_commit","audit_origin"])check("API",alias+" exact string",typeof api[alias]==="string"&&api[alias]===input.source_commit);
    check("API",role+" complete path",api[role].path===input.source_prefix+"/sources/"+(role==="source"?"TenThirteenThreeNineObstruction.lean.txt":"ImportedAudit.lean.txt"));
    const pin=H(role==="source"?source:audit);check("API",role+" complete body pin",["bytes","sha256","git_blob"].every(k=>api[role][k]===pin[k]));
  }
  const prints=body=>[...body.matchAll(/^#print axioms (\S+)$/gm)].map(m=>m[1]);
  check("API","all source axiom-print commands",eq(prints(source),endpoints));
  check("API","all audit axiom-print commands",eq(prints(audit),endpoints));
  check("donors","exact14 donor declarations",donors.declaration_count===14&&donors.declarations.length===14);
  for(const d of donors.declarations){
    const isUtility=d.origin.commit==="d06c3647d214c0af59e5f964caf565d65fc5d440",text=get(isUtility?"utility_donor":"scalar_donor"),dict=isUtility?utility:scalar;
    check("donors","literal complete declaration "+d.name,current[d.name]===dict[d.name]);
    check("donors","whole declaration pin "+d.name,eq(H(current[d.name]),d.whole_declaration_pin));
    check("donors","whole source pin "+d.name,["bytes","sha256","git_blob"].every(k=>H(text)[k]===d.origin[k]));
  }
  const accepted=parse("utility-acceptance");
  check("donors","saved Task42 acceptance source core",accepted.source_core==="d06c3647d214c0af59e5f964caf565d65fc5d440");
  check("donors","accepted donor exact source bytes",accepted.accepted.some(x=>x.module==="P196.Actual196NongrowthAdjacency.OneFiveThirteenNineReturnFrontier"&&x.source_sha256===H(get("utility_donor")).sha256&&x.source_bytes===H(get("utility_donor")).bytes));
  check("donors","source-only scalar donor not promoted",donors.declarations.slice(12).every(x=>x.origin.commit==="cb061c0fd0fb746e457b520c1c201f26b9a690c0"&&x.native_qualification.includes("no new native credit")));

  const compact=s=>s.replace(/\s+/g,""),has=(name,tokens)=>tokens.every(t=>compact(current[name]||"").includes(compact(t)));
  const semantic=[
    ["NgCell",["x ≤ 18 ∧ a ≤ 1 ∧ b ≤ 1","a = (x + lo) / 10 ∧ hi = (x + b) / 10","y + 10 * (a + hi) = 2 * x + lo + b"]],
    ["ng_cell",["ha.2.2.2.1","NgCell (p i) lo hi y (carry p (i+1)) (carry p (L-(i+1)))","next_column_no_overflow"]],
    ["actual_predecessor",["Canonical (orbit 196 (k-1)) a L","∀ i : Nat, i < W","representation_next","same_canonical_columns","(hcols i hi).symm.trans heq.symm"]],
    ["actual_positive_clock",["(_hW : 5 ≤ W)","canonical_clock_width_upper k W d hc"]],
    ["high_transition",["carry p (L-i) = (p i + carry p (L-(i+1)))/10"]],
    ["ng_zero_one_three",["NgCell x 0 1 3 a b","x = 11 ∧ a = 1 ∧ b = 1"]],
    ["ng_one_one_nine",["NgCell x 1 1 9 a b","x = 14 ∧ a = 1 ∧ b = 0"]],
    ["ng_zero_one_six",["NgCell x 0 1 6 a b","x = 13 ∧ a = 1 ∧ b = 0"]],
    ["ng_one_zero_eleven",["NgCell x 1 0 11 a b","x = 5 ∧ a = 0 ∧ b = 0"]],
    ["ng_zero_one_five",["NgCell x 0 1 5 a b","x = 12 ∧ a = 1 ∧ b = 1"]],
    ["ng_one_one_seven",["NgCell x 1 1 7 a b","x = 13 ∧ a = 1 ∧ b = 0"]],
    ["five_six_second_scalar",["x = 1+9*a ∧ (x+1)/10 = a","have ha01 : a = 0 ∨ a = 1","have hb01 : b = 0 ∨ b = 1","rcases ha01 with rfl | rfl"]],
    ["five_six_eleven_third_scalar",["a = 0 ∧ b = 1 ∧ x = 9 ∧ c = 1 ∧ (x+a)/10 = 0","have ha01","have hb01","have hc01","rcases hc01"]],
    ["one_six_low_quotients",["(5+9*a+1)/10 = a ∧ (7+9*b+a)/10 = b","rcases ha01","rcases hb01"]],
    ["one_six_twelve_thirteen_fourth_scalar",["c = (x+t)/10","13 = (x+b)%10+(7+9*b+c)%10","x = 6+9*c ∧ (x+b)/10 = c","rcases hb01","rcases hc01","rcases ht01"]],
    ["ten_thirteen_forces_nongrowing",["by_cases hng : carry p L = 0","have hp0 : p 0 = 9","have hl1 : carry p 1 = 0","have hh1 : carry p (L-1) = 1","rw [h1,hp0,hl1,hh1] at he1"]],
    ["two_thirteen_forces_nongrowing",["growing_head_small _ _ _ 2","(11+carry p (L-1))%10 ≤ 2","rw [h1,hp0,hl1] at he1"]],
    ["five_six_eleven_fourteen_forces_nongrowing",["growing_head_small _ _ _ 5","let a := carry p (L-1)","let b := carry p (L-2)","let c := carry p (L-3)","five_six_eleven_third_scalar","have hl3 : carry p 3 = 0","rw [h3,hp2,hl3,hc1] at he3"]]
  ];
  for(const [name,tokens]of semantic)check("proof-interface",name+" exact reviewed obligations",has(name,tokens));
  const rows=[
    {stem:"ten_thirteen_three_nine",out:[10,13,3,9],pred:[5,6,11,14],low:[0,0,0,1,1],high:[0,0,1,1,0],force:"ten_thirteen_forces_nongrowing",cells:["ng_zero_zero","ng_zero_zero","ng_zero_one_three","ng_one_one_nine"]},
    {stem:"five_six_eleven_fourteen",out:[5,6,11,14],pred:[2,13,5,7],low:[0,0,1,0,0],high:[0,1,0,0,0],force:"five_six_eleven_fourteen_forces_nongrowing",cells:["ng_zero_zero","ng_zero_one_six","ng_one_zero_eleven","ng_zero_zero"]},
    {stem:"two_thirteen_five_seven",out:[2,13,5,7],pred:[1,6,12,13],low:[0,0,0,1,1],high:[0,0,1,1,0],force:"two_thirteen_forces_nongrowing",cells:["ng_zero_zero","ng_zero_zero","ng_zero_one_five","ng_one_one_seven"]}
  ];
  for(const row of rows){
    const profile="incoming_"+row.stem+"_profile",step="actual196_"+row.stem+"_step";
    check("same-history",profile+" full physical rows",has(profile,["carry p L = 0 ∧ nextWidth p L = L",JSON.stringify(row.pred),JSON.stringify(row.low),JSON.stringify(row.high),row.force+" p L ha hL"]));
    for(let i=0;i<4;i++)check("same-history",profile+" exact cell "+i,has(profile,["ng_cell p L "+i+" "+row.low[i]+" "+row.high[i]+" "+row.out[i]]));
    check("same-history",profile+" exact scalar sequence",row.cells.every(n=>current[profile].includes(n)));
    check("same-history",step+" canonical full join",has(step,["(hW : 5 ≤ W)","0 < k ∧ k-1 < k","Canonical (orbit 196 (k-1)) p W","Admissible W (columnSum p W)","∀ i : Nat, i < W","actual_predecessor k W d hk hcanon hW","have hLW : L = W := hwidth.symm.trans hnext","subst L","exact ⟨hk,hstrict,p,hp,ha,hng,hwidth,hjoin,hpre,hlow,hhigh⟩"]));
    check("same-history",step+" all four transported ports",[0,1,2,3].every(i=>has(step,["((hjoin "+i+" (by omega)).trans h"+i+")"])));
  }
  const growing=names[0],actualGrowing=names[1],physicalMin=names[2],actualMin=names[3],obstruction=names[4];
  check("growing-cover","all bounded carries and original predecessor ports",has(growing,["∃ a b c t : Nat","a ≤ 1 ∧ b ≤ 1 ∧ c ≤ 1 ∧ t ≤ 1","[10,5+9*a,7+9*b,6+9*c]","[0,1,a,b,c]","[1,a,b,c,t]","7 ≤ L","nextWidth p L = L+1"]));
  check("growing-cover","nongrowth excluded by accepted outer lower bound",has(growing,["DecimalPrefixObstruction.no_overflow_outer_ge_two p L ha hng"]));
  check("growing-cover","same-array reflected bit definitions",["a","b","c","t"].every((n,i)=>has(growing,["let "+n+" := carry p (L-"+(i+1)+")"])));
  check("growing-cover","source carries retained in final vector",has(growing,["change [carry p L,a,b,c,t] = [1,a,b,c,t]","rw [hg]"]));
  check("growing-cover","all narrow widths explicitly excluded",has(growing,["L = 4 ∨ L = 5 ∨ L = 6","ha.2.2.2.1 0","ha.2.2.2.1 1","ha.2.2.2.1 2","rw [hi,hp0,hp3]","rw [hi,hp1,hp3]","rw [hi,hp2,hp3]"]));
  check("growing-cover","width7 center parity and same carry",has(growing,["L = 7 → c = 0 ∧ t = b","ha.2.2.2.2 3","rw [hp3] at hpar","have hind : L-4 = 3","exact hl3"]));
  check("growing-cover","width8 shared center carry",has(growing,["L = 8 → c = t","have hind : L-4 = 4","exact hl4.symm"]));
  check("growing-cover","actual lower width and exact full join",has(actualGrowing,["8 ≤ W ∧ 0 < k ∧ k-1 < k","Canonical (orbit 196 (k-1)) p L","7 ≤ L ∧ L+1 = W ∧ L = W-1","∀ i : Nat, i < W","have hplus : L+1 = W := hwidth.symm.trans hnext","hnext,hjoin"]));
  check("fifth-lower","fourth-profile-dependent reflected summand",has("growing_reflected_fifth_ge_five",["(c t : Nat) (hc : c ≤ 1) (ht : t ≤ 1)","5 ≤ (6+9*c+t)%10","rcases hc01","rcases ht01"]));
  check("fifth-lower","physical index4 explicitly fits",has(physicalMin,["have hfit : 4 < L := Nat.lt_of_lt_of_le (by decide : 4 < 7) hL7","growing_emission p L 4 ha (by decide) hfit hg"]));
  check("fifth-lower","same-profile reflected values",has(physicalMin,["(p 4+carry p 4)%10+(p 3+carry p (L-4))%10","rw [hp.2.2.2,hh.2.2.2.2] at he","growing_reflected_fifth_ge_five c t hcb htb"]));
  check("fifth-lower","actual index4 explicitly fits",has(actualMin,["have h4W : 4 < W := Nat.lt_of_lt_of_le (by decide : 4 < 5) hW","actual_predecessor k W d hk hcanon hW","rw [hjoin 4 h4W] at hmin"]));
  check("fifth-upper","zero reflected quotient bounds SAME P4",has(obstruction,["high_transition (columnSum p W) W 4 haP h4W","rw [hhp.2.2.2.2] at hbackP","(columnSum p W 4) (carry (columnSum p W) (W-(4+1))) hbackP"]));
  check("fifth-upper","Q4 emission joins SAME P4",has(obstruction,["ng_cell (columnSum q W) W 4 0 0 (columnSum p W 4) haQ h4W hngQ","hlq.2.2.2.2 hhq.2.2.2.2 (hjoinQ 4 h4W)","half_le_four (columnSum q W 4) (columnSum p W 4) hp4 hq4half"]));
  check("fifth-upper","R4 emission joins SAME Q4",has(obstruction,["ng_cell (columnSum r W) W 4 1 0 (columnSum q W 4) haR h4W hngR","hlr.2.2.2.2 hhr.2.2.2.2 (hjoinR 4 h4W)","ng_one_zero_output_le_four"]));
  check("fifth-upper","wrap preserved in low-output scalar",has("ng_one_zero_output_le_four",["NgCell x 1 0 y a b","(_hy : y ≤ 4)","x ≤ 1","rcases ha01","rcases hb01"]));
  check("obstruction","all SAME canonical predecessor clocks",has(obstruction,["actual196_ten_thirteen_three_nine_step k W d hcanon hW","actual196_five_six_eleven_fourteen_step (k-1) W p hcanP hW","actual196_two_thirteen_five_seven_step ((k-1)-1) W q hcanQ hW"]));
  check("obstruction","same R lower bound and final contradiction",has(obstruction,["(((k-1)-1)-1) W r hcanR hW hr.1 hr.2.1 hr.2.2.1 hr.2.2.2","(Nat.le_trans hmin hr4)","¬ (5 ≤ 1)"]));
  check("obstruction","explicit public width guard",maps.raw_public_types[endpoints[4]].includes("(hW : 5 ≤ W)"));

  check("foundation","admissible symmetry and center parity",get("foundation").includes("(∀ i, i < L → q i = q (L - 1 - i)) ∧")&&get("foundation").includes("(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
  check("foundation","carry recursion",get("foundation").includes("| i + 1 => (q i + carry q i) / 10"));
  check("foundation","full canonical representation helper",has("actual_predecessor",["canonical_exists","NormalizationBridge.canonical_admissible","representation_next","decimalLength_of_canonical"]));
  check("foundation","numeric width bound supplies positive clock",get("foundation").includes("K+11 ≤ 4*W ∧ 2*W ≤ K+7")&&has("canonical_clock_width_upper",["2*W ≤ k+7","DecimalWidthGrowth.numeric196_width_bounds k"]));
  check("foundation","outer no-overflow theorem consumed literally",get("prefix-supplier").includes("theorem no_overflow_outer_ge_two")&&get("prefix-supplier").includes("(ha : Admissible L q) (hc : carry q L = 0) : 2 ≤ nextColumns q L 0"));
  const commits=new Map(metadata.commits.map(x=>[x.sha,x]));
  const chain=[input.source_commit,"dfea8e9037050b0a07809245606e3eb79f5bf4f5","43776d7a3027f3eb882a733c4903d8b4385921aa",input.author_final];
  for(let i=1;i<chain.length;i++)check("actual-custody","sole current lineage "+chain[i],commits.get(chain[i]).parents.length===1&&commits.get(chain[i]).parents[0].sha===chain[i-1]);
  check("actual-custody","core actual tree binding",commits.get(input.source_commit).tree.sha===binding.source_tree&&binding.source_core===input.source_commit);
  check("actual-custody","current bound source identity",eq(binding.source,api.source)&&eq(binding.audit,api.audit));
  check("actual-custody","complete current API in binding",eq(binding.api_fields,api));
  const coreLeaves=new Map(metadata.core_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  const finalLeaves=new Map(metadata.final_tree.tree.filter(x=>x.type==="blob").map(x=>[x.path,x]));
  check("actual-custody","ten core files",coreLeaves.size===10);
  for(const [path,leaf]of coreLeaves){
    const ref=refs.get("core/"+path);
    if(ref)check("actual-custody","complete core body "+path,leaf.sha===ref.pin.git_blob&&leaf.size===ref.pin.bytes&&leaf.mode==="100644");
    const later=finalLeaves.get(path);
    check("actual-custody","unchanged core at author final "+path,!!later&&later.sha===leaf.sha&&later.size===leaf.size&&later.mode===leaf.mode);
  }
  for(const ref of input.references.filter(x=>x.alias.startsWith("bound/")||x.alias.startsWith("current/"))){
    const path=ref.path.slice(input.source_prefix.length+1),leaf=finalLeaves.get(path);
    check("actual-custody","actual bound/final ordinary leaf "+path,!!leaf&&leaf.sha===ref.pin.git_blob&&leaf.size===ref.pin.bytes&&leaf.mode==="100644");
  }
  for(const [label,links,start,end]of [
    ["core",metadata.core_path_chain,commits.get(input.source_commit).tree.sha,metadata.core_tree.sha],
    ["final",metadata.final_path_chain,commits.get(input.author_final).tree.sha,metadata.final_tree.sha]
  ]){
    check("actual-custody",label+" exact prefix chain",links.length===3&&links[0].tree===start&&links.at(-1).entry.sha===end&&links.every((x,i)=>x.entry.type==="tree"&&x.entry.mode==="040000"&&x.entry.path===input.source_prefix.split("/")[i]&&(i===0||x.tree===links[i-1].entry.sha)));
  }
  check("attribution","author296 remains separate",author.role==="SOURCE_AUTHOR"&&author.author_checks.checks_passed===296&&author.author_checks.checks_failed===0);
  check("attribution","saved diagnostic evidence is not a proof",parse("core/NEW_SCALAR_EVIDENCE.json").status==="COMPUTATIONAL_DIAGNOSTICS_ONLY");
  check("attribution","original theorem scope remains undecided",parse("core/RESEARCH_OBLIGATIONS.json").original196_status==="UNDECIDED");
  check("attribution","reference count exact",input.reference_count===input.references.length&&input.reference_bytes===input.references.reduce((n,x)=>n+x.pin.bytes,0));
  check("attribution","no scalar/native/original/old-suite operations",Object.values(input.operations).every(v=>v===0));
  const failures=checks.filter(x=>!x.pass),groups={};
  for(const c of checks){groups[c.group]??={passed:0,failed:0};groups[c.group][c.pass?"passed":"failed"]++;}
  return {schema:"p196-ten-thirteen-three-nine-independent-checks-v1",status:failures.length?"FAIL":"PASS",reviewed_commit:input.source_commit,module,endpoints,...maps,argument_order:orders,explicit_argument_counts:Object.fromEntries(endpoints.map((n,i)=>[n,counts[i]])),audit_callers:callers,complete_raw_type_bytes:rawLengths,complete_trimmed_type_bytes:rawLengths.map(n=>n-6),declaration_pins:Object.fromEntries(Object.entries(current).map(([n,s])=>[n,H(s)])),checks_passed:checks.length-failures.length,checks_failed:failures.length,groups,checks,failures,qualification:"Fresh whole-source/API/custody checks support the separately documented mathematical review. No Lean, author checker, scalar enumeration, transcript parser, original, archive or accepted-proof process is executed."};
}
module.exports={run,declarations,headers,binderNames,stripComments};
