"use strict";
function reviewTwoIncomingCompositionSource(input,U){
  const checks=[];
  function ck(name,condition,details=null){checks.push({name,pass:condition===true,details});if(condition!==true)throw Error("Composition source check failed: "+name);}
  const pins={
    index:"9feae99858779e16c3df41250ab31ba4867a350c",
    source:"2bb59ac74118c060395eb4e7880bd217fe2c2bca",
    audit:"700b9373a6a3f8fbf0bb45d5b2e7d6f6094048ce",
    incoming:"0432472794dde11f3fff61182f8777806be25481",
    incomingPeer:"4cf0d5eb8adfc7b7f79d92a7811df04334f69544",
    priorEdge:"fe4d806fad2299f4486dd56a380b9249c967dca4",
    history:"533001dcb7b08d8988b36817cea754455f686f62"
  };
  ck("input schema",input.schema==="p196-two-incoming-composition-independent-source-input-v1");
  ck("exact seven source roles",JSON.stringify(Object.keys(input.files).sort())===JSON.stringify(Object.keys(pins).sort()));
  function norm(t){return t.replace(/\s+/g,"");}
  function same(a,b){return U.equalLosslessValues(a,b);}
  const files={};
  for(const [role,pin] of Object.entries(pins)){
    const r=input.files[role];
    ck(role+" body present",typeof r.body==="string");
    const id=U.rawIdentity(U.utf8Encode(r.body,1048576));
    U.assertIdentity(id,r.record,role);
    ck(role+" exact raw Git",id.computed_git_blob===pin,id);
    files[role]=r.body;
  }
  const utilityId=U.rawIdentity(U.utf8Encode(input.utility.body,1048576));
  U.assertIdentity(utilityId,input.utility.record,"utility");
  ck("fixed byte utility",utilityId.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
  const ix=JSON.parse(files.index),peer=JSON.parse(files.incomingPeer),history=JSON.parse(files.history);
  function project(r){return{bytes:r.bytes,computed_git_blob:r.computed_git_blob,sha256:r.sha256};}
  for(const role of ["source","audit","history"])ck("index "+role+" identity",same(project(ix[role]),input.files[role].record));
  ck("incoming source index binding",same(project(ix.dependencies.new_incoming.source),input.files.incoming.record));
  ck("incoming peer index binding",same(project(ix.dependencies.new_incoming.peer),input.files.incomingPeer.record));
  ck("prior edge index binding",same(project(ix.dependencies.prior_edge.source),input.files.priorEdge.record));
  ck("incoming peer selects exact source",same(project(peer.selected.source),input.files.incoming.record));
  ck("incoming peer preserves source-only status",peer.status==="PASS275_NEW_INCOMING_EDGE_SOURCE_ONLY_PENDING_LEAN");
  ck("incoming peer count reused without invocation",peer.source_gate.checks_count===275&&input.operations.inherited_gate_invocations===0);
  ck("both dependency native admissions NULL",ix.dependencies.new_incoming.native_admission===null&&ix.dependencies.prior_edge.native_admission===null);
  ck("index source-only",ix.status==="SOURCE_ONLY_UNCOMPILED_AWAITING_BOTH_ACTUAL_DEPENDENCIES"&&ix.native_invocations===0);
  function clean(t){const s=t.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");ck("closed comment removal",!s.includes("/-")&&!s.includes("-/"));return s;}
  const source=clean(files.source),audit=clean(files.audit),incoming=clean(files.incoming),prior=clean(files.priorEdge);
  function imports(t){return [...t.matchAll(/^import ([A-Za-z0-9_.]+)$/gm)].map(x=>x[1]);}
  const incomingModule="P196.Direct196Nongrowth.RelaxedNinePrefixOneIncomingWitness";
  const priorModule="P196.Direct196Nongrowth.RelaxedNinePrefixOneWitness";
  const module="P196.Direct196Nongrowth.RelaxedNinePrefixOneTwoIncoming";
  const publicName="complete_two_incoming_ninth_one_witness";
  const fullName=module+"."+publicName;
  ck("exact two composition imports",same(imports(source),[incomingModule,priorModule]));
  ck("exact audit import",same(imports(audit),[module]));
  ck("incoming Foundation-only import unchanged",same(imports(incoming),["P196.Foundations.LychrelDigitSums"]));
  ck("prior Foundation-only import unchanged",same(imports(prior),["P196.Foundations.LychrelDigitSums"]));
  for(const text of [source,audit])for(const name of [incomingModule,priorModule])ck("fully qualified opened dependency "+name,text.includes("open "+name+"\n"));
  ck("composition namespace and end",source.includes("namespace "+module+"\n")&&source.trim().endsWith("end "+module));
  ck("autoImplicit false",source.includes("set_option autoImplicit false\n"));
  ck("Elab.async false",source.includes("set_option Elab.async false\n"));
  ck("one public theorem",same([...source.matchAll(/^theorem ([A-Za-z0-9_']+)/gm)].map(x=>x[1]),[publicName]));
  function theorem(t,name){
    const re=new RegExp("theorem\\s+"+name+"\\s*:\\s*([\\s\\S]*?)\\s*:=\\s*by\\b");
    const m=t.match(re);ck("zero-argument complete type "+name,!!m);
    return{type:m[1],end:m.index+m[0].length};
  }
  function conjuncts(t){
    const out=[];let start=0;const stack=[];const opens={"(":")","[":"]","{":"}"};
    for(let i=0;i<t.length;i++){const c=t[i];if(opens[c])stack.push(opens[c]);else if([")","]","}"].includes(c)){if(stack.pop()!==c)throw Error("Unbalanced type");}else if(c==="∧"&&stack.length===0){out.push(t.slice(start,i).trim());start=i+1;}}
    if(stack.length)throw Error("Unclosed type");out.push(t.slice(start).trim());return out;
  }
  function word(t,name){
    const m=t.match(new RegExp("def\\s+"+name+"\\s*:\\s*List Nat\\s*:=\\s*(\\[[0-9,\\s]+\\])"));
    ck("literal complete list "+name,!!m);
    return{literal:m[1],values:JSON.parse(m[1])};
  }
  const pword=word(incoming,"incomingWord"),qword=word(prior,"predecessorWord");
  const pdigits=word(incoming,"incomingDigitsWord"),qdigits=word(prior,"inputDigitsWord");
  const pExpected=[2,11,7,12,10,11,17,15,9,9,15,17,11,10,12,7,11,2];
  const qExpected=[5,2,16,5,2,4,16,12,0,0,12,16,4,2,5,16,2,5];
  const xExpected=[10,5,12,11,4,9,13,5,1,1,5,13,9,4,11,12,5,10];
  ck("incoming complete 18 row",same(pword.values,pExpected));
  ck("predecessor complete 18 row",same(qword.values,qExpected));
  ck("incoming digits complete18",pdigits.values.length===18);
  ck("second digits complete18",qdigits.values.length===18);
  ck("incoming peer p row",same(peer.exact_result.incoming_word,pword.values));
  ck("incoming peer full q row",same(peer.exact_result.next_column_word,qword.values));
  ck("incoming peer output digits match next input digits",same(peer.exact_result.output_digits_least_significant_first,qdigits.values));
  ck("prior predecessor is exact list projection",/def predecessor \(i : Nat\) : Nat := predecessorWord\[i\]!/.test(prior));
  const groups=[
    {body:incoming,name:"admissible18_incoming_to_ninth_one_predecessor",count:4,variables:["hAd0","hCarry0","hWidth0","hMap0"]},
    {body:prior,name:"admissible18_ninth_one_image",count:5,variables:["hAd1","hCarry1","hWidth1","hMap1","hGrowth"]},
    {body:incoming,name:"numeric_incoming_to_ninth_one_predecessor",count:5,variables:["hPositive0","hCanonical0","hColumns0","hStep0","hOutput0"]},
    {body:prior,name:"numeric_ninth_one_image",count:5,variables:["hPositive1","hCanonical1","hColumns1","hStep1","hOutput1"]}
  ];
  for(const g of groups){g.type=theorem(g.body,g.name).type;g.parts=conjuncts(g.type);ck(g.name+" exact full conjunct count",g.parts.length===g.count);}
  const target=theorem(source,publicName),parts=conjuncts(target.type),expected=groups.flatMap(g=>g.parts);
  ck("all19 complete conjuncts",parts.length===19&&expected.length===19);
  const expand=t=>norm(t.replace(/\bpredecessorWord\b/g,qword.literal));
  const projection=[];let offset=0;
  for(const g of groups)for(let j=0;j<g.parts.length;j++){
    ck("literal conjunct "+(offset+1),expand(parts[offset])===norm(g.parts[j]),{source_theorem:g.name,source_conjunct:j+1});
    projection.push({conclusion_conjunct:offset+1,source_theorem:g.name,source_conjunct:j+1,proof_variable:g.variables[j],complete_type:parts[offset]});offset++;
  }
  ck("first map exactly joins complete predecessorWord",norm(groups[0].parts[3]).endsWith("="+norm(qword.literal))&&parts[3].trim().endsWith("predecessorWord"));
  ck("second full image retained",norm(parts[7]).endsWith("="+JSON.stringify(xExpected)));
  ck("both terminal nongrowing carries zero",norm(parts[1])==="carryincoming18=0"&&norm(parts[5])==="carrypredecessor18=0");
  ck("both next widths18",norm(parts[2])==="nextWidthincoming18=18"&&norm(parts[6])==="nextWidthpredecessor18=18");
  ck("following growth carry1 remains distinct",norm(parts[8])==="carry(nextColumnspredecessor18)18=1");
  const chain=["120312860999999791","318312860068212812","536525720136426625"];
  ck("exact numeric first edge",norm(parts[12])==="Lychrel196.step"+chain[0]+"="+chain[1]);
  ck("exact numeric second edge",norm(parts[17])==="Lychrel196.step"+chain[1]+"="+chain[2]);
  ck("first successor equals second positive input",parts[14].includes(chain[1])&&parts[15].includes(chain[1]));
  ck("first positivity retained",norm(parts[9])==="0<("+chain[0]+":Nat)");
  ck("second positivity retained",norm(parts[14])==="0<("+chain[1]+":Nat)");
  ck("first all-column equation retained",norm(parts[11])==="(∀i,i<18→columnSumincomingDigits18i=incomingi)");
  ck("second all-column equation retained",norm(parts[16])==="(∀i,i<18→columnSuminputDigits18i=predecessori)");
  ck("both output Canonical conclusions retained",norm(parts[13])==="Canonical(Lychrel196.step"+chain[0]+")(outputincoming)18"&&norm(parts[18])==="Canonical(Lychrel196.step"+chain[1]+")(outputpredecessor)18");
  ck("incoming peer exact chain join",peer.exact_result.input===chain[0]&&peer.exact_result.reverse_add_successor===chain[1]);
  const proof=source.slice(target.end,source.indexOf("#print axioms")).trim();
  const expectedProof=groups.map(g=>"rcases "+g.name+" with ⟨"+g.variables.join(", ")+"⟩").join("\n")+"\nexact ⟨"+groups.flatMap(g=>g.variables).join(", ")+"⟩";
  ck("exact four eliminations and one complete introduction",norm(proof)===norm(expectedProof));
  ck("all19 proof variables distinct",new Set(groups.flatMap(g=>g.variables)).size===19);
  ck("no discarded proof projection",!/\b_\b/.test(proof));
  ck("no new arithmetic proof instruction",!/\b(decide|native_decide|omega|simp|simp_all|rw|rfl|norm_num|linarith|nlinarith)\b/.test(proof));
  ck("no unsound proof escapes",!/\b(sorry|admit|axiom|unsafe|run_tac)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  const am=audit.match(/example\s*:\s*([\s\S]*?)\s*:=\s*([A-Za-z0-9_.]+)\s*\n/);
  ck("one full imported example",!!am&&[...audit.matchAll(/\bexample\s*:/g)].length===1);
  ck("audit literal complete type",norm(am[1])===norm(target.type));
  ck("audit qualified public call",am[2]===fullName);
  ck("source exact one axiom query",same([...source.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[publicName]));
  ck("audit exact one axiom query",same([...audit.matchAll(/^#print axioms ([A-Za-z0-9_.]+)$/gm)].map(m=>m[1]),[fullName]));
  ck("no hidden variables or section premise",!/\b(variable|variables|axiom|section)\b/.test(source.replace(/^#print axioms.*$/gm,"")));
  ck("no high-history premise or actual196 claim",!/\b(M6|actual196|Actual196|first_hit|firstHit)\b/.test(target.type+proof));
  ck("index endpoint and zero explicit arguments",ix.module===module&&ix.public_endpoint===fullName&&ix.explicit_arguments===0);
  ck("index complete quantitative scope",ix.literal_conjuncts===19&&ix.complete_admissible_words===2&&same(ix.nongrowing_widths,[18,18])&&ix.following_growth_carry===1&&same(ix.numeric_chain,chain));
  ck("whole construction history schema",history.schema==="p196-complete-ninth-one-composition-source-history-v1"&&history.status==="SOURCE_ONLY_NO_NATIVE_OR_GATE_INVOCATION");
  const inverse=[];
  for(const role of ["source","audit"]){
    const before=history["before_"+role],after=history["after_"+role];
    for(const [tag,r] of [["before",before],["after",after]]){const id=U.rawIdentity(U.utf8Encode(r.body,1048576));U.assertIdentity(id,r.record,role+" "+tag);ck(role+" history "+tag+" exact identity",id.computed_git_blob===r.record.computed_git_blob);}
    ck(role+" complete after body selected",after.body===files[role]);
    let prefix=0;while(prefix<before.body.length&&prefix<after.body.length&&before.body[prefix]===after.body[prefix])prefix++;
    let suffix=0;while(suffix<before.body.length-prefix&&suffix<after.body.length-prefix&&before.body[before.body.length-1-suffix]===after.body[after.body.length-1-suffix])suffix++;
    const oldText=before.body.slice(prefix,before.body.length-suffix),newText=after.body.slice(prefix,after.body.length-suffix);
    ck(role+" lossless forward whole-span",before.body.slice(0,prefix)+newText+before.body.slice(prefix+oldText.length)===after.body);
    ck(role+" lossless inverse whole-span",after.body.slice(0,prefix)+oldText+after.body.slice(prefix+newText.length)===before.body);
    inverse.push({role,before:project(before.record),after:project(after.record),position_utf16:prefix,old_text:oldText,new_text:newText,representation:"DERIVED_FOR_THIS_REVIEW_FROM_COMPLETE_AUTHOR_BEFORE_AFTER_NOT_AN_AUTHOR_EDIT_JOURNAL"});
  }
  const oldSource=clean(history.before_source.body),oldParts=conjuncts(theorem(oldSource,publicName).type),retained=[0,1,2,3,4,5,6,7,8,10,12,15,17];
  ck("original13 strengthened to complete19",oldParts.length===13);
  for(let i=0;i<13;i++)ck("historical conjunct "+(i+1)+" retained",expand(oldParts[i])===expand(parts[retained[i]]));
  for(const key of ["lean_invocations","native_invocations","actual_reader_invocations","decoder_invocations","fixture_invocations","inherited_gate_invocations","provider_original_requests","archive_requests","ref_mutations","current177_scope_changes","current222_scope_changes"])
    ck("operation boundary "+key,input.operations[key]===0);
  ck("selected source edits zero",input.operations.selected_source_edits===0);
  return{schema:"p196-two-incoming-composition-independent-source-checks-v1",status:"PASS_SOURCE_ONLY_COMPLETE19_CONJUNCTION_COMPOSITION_PENDING_NATIVE",check_count:checks.length,checks,selected:Object.fromEntries(Object.keys(pins).map(k=>[k,input.files[k].record])),endpoint:fullName,explicit_arguments:0,literal_conjuncts:19,conjunct_projection:projection,complete_type:target.type,complete_words:{incoming:pword.values,predecessor:qword.values,second_image:xExpected},numeric_chain:chain,complete_history_inverse:inverse,source_changes:0,concrete_defects:[],native_dependency_admissions:{incoming:null,prior_edge:null},qualification:"This pure source review checks literal theorem types, word/numeric joins, complete conjunction projection and source recovery. It does not rerun either dependency proof or arithmetic gate, invoke Lean, infer observed axioms, or establish an actual196/high-history/first-hit claim.",operations:input.operations};
}
