return function buildFourFollowingWrap(I) {
 const {H,U}=new Function(I.utils+"return {H,U};")();
 const records=[],ck=(name,passed,evidence=null)=>{records.push({name,passed:!!passed,evidence});if(!passed)throw Error(name);};
 for(const[k,v]of Object.entries(I.dependencies)){const p=H.textPin(v.raw);ck("Whole dependency "+k,p.bytes===v.pin.bytes&&p.sha256===v.pin.sha256&&p.git_blob===v.pin.git_blob,p);}
 const G="P196.Direct196Nongrowth.GroupThreeCutEightFourFollowing",A="P196.Direct196Nongrowth.GroupThreeCutEightActualFourFollowing";
 const wn="tenth_eighth_excludes_tenth_thirteenth_ninth",bn="nongrowing_following_ten_thirteen_restricts_back_bits",an="actual_tenth_eighth_following_wrap_restrictions";
 let proof=I.fragments.start+I.fragments.wrap_proof;
 const originalProof=proof,normalizations=[];
 function repl(re,make,kind){proof=proof.replace(re,(...args)=>{const after=make(...args);normalizations.push({kind,before:args[0],after});return after;});}
 repl(/^([ \t]*)have (\w+) := low_bounds (\w+) (\d+)$/gm,(old,ind,n,q,i)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : 10 * carry "+q+" "+j+" ≤ "+q+" "+i+" + carry "+q+" "+i+" ∧\n"+
    ind+"    "+q+" "+i+" + carry "+q+" "+i+" ≤ 10 * carry "+q+" "+j+" + 9 :=\n"+ind+"  low_bounds "+q+" "+i;
 },"low");
 repl(/^([ \t]*)have (\w+) := back_bounds (\w+) (L|N|\(L\+1\)|\(L\+2\)|\(N\+1\)) (\d+) (\w+) \(by omega\)$/gm,(old,ind,n,q,w,i,h)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : 10 * backCarry "+q+" "+w+" "+i+" ≤ "+q+" "+i+" + backCarry "+q+" "+w+" "+j+" ∧\n"+
    ind+"    "+q+" "+i+" + backCarry "+q+" "+w+" "+j+" ≤ 10 * backCarry "+q+" "+w+" "+i+" + 9 :=\n"+
    ind+"  back_bounds "+q+" "+w+" "+i+" "+h+" (by omega)";
 },"back");
 repl(/^([ \t]*)have (\w+) := column_equation (\w+) (\d+)$/gm,(old,ind,n,q,i)=>{
   const j=String(Number(i)+1);
   return ind+"have "+n+" : output "+q+" "+i+" + 10 * carry "+q+" "+j+" = "+q+" "+i+" + carry "+q+" "+i+" :=\n"+
    ind+"  column_equation "+q+" "+i;
 },"column");
 let inverse=proof;for(const e of normalizations.slice().reverse())inverse=U.one(inverse,e.after,e.before,"literal index inverse");
 ck("Every literal result type has exact inverse",inverse===originalProof,normalizations.length);
 ck("No inferred literal-bound result remains",!/^([ \t]*)have \w+ := (?:low_bounds \w+ \d+|back_bounds \w+ (?:L|N|\(L\+1\)|\(L\+2\)|\(N\+1\)) \d+|column_equation \w+ \d+)/m.test(proof));

 const gOld=I.dependencies.generic_source.raw,aOld=I.dependencies.actual_source.raw;
 const ap=U.signature(aOld,"actual_tenth_eighth_following_restrictions");
 const gAdd="\n"+I.fragments.wrap_header+proof+"\n"+I.fragments.bit_public+"\n";
 const aAdd="\ntheorem "+an+ap.binderText+":\n    ("+ap.returnType.trim()+") ∧\n    ("+I.fragments.actual_extra+") := by\n"+I.fragments.actual_proof+"\n";
 const gEnd="\nend "+G+"\n",aEnd="\nend "+A+"\n";
 const gSrc=U.one(gOld,gEnd,gAdd+"end "+G+"\n","generic append");
 const aSrc=U.one(aOld,aEnd,aAdd+"end "+A+"\n","actual append");
 ck("Whole generic source inverse",U.one(gSrc,gAdd+"end "+G+"\n",gEnd,"generic inverse")===gOld);
 ck("Whole actual source inverse",U.one(aSrc,aAdd+"end "+A+"\n",aEnd,"actual inverse")===aOld);
 let wrapInverse=I.fragments.wrap_proof;
 for(const[e0,e1]of I.wrap_edits.slice().reverse())wrapInverse=U.one(wrapInverse,e1,e0,"wrap span inverse");
 ck("Every wrap derivation change has exact inverse",wrapInverse===I.original_future_proof,I.wrap_edits.length);
 const ex=JSON.parse(I.dependencies.prior_provenance.raw).guard_expansions;
 const out={},modules=[];
 for(const C of [{key:"generic",module:G,source:gSrc,names:[wn,bn],arities:[6,11],expansion:ex.generic,counts:[1,0]},
                  {key:"actual",module:A,source:aSrc,names:[an],arities:[7],expansion:ex.actual,counts:[1]}]){
  const oldMeta=JSON.parse(I.dependencies[C.key+"_metadata"].raw),newEntries=[],newAudits=[];
  for(let i=0;i<C.names.length;i++){
   const name=C.names[i],sig=U.signature(C.source,name),type=sig.binderText+" :\n    "+sig.returnType.trim();
   ck("Exact new public arity "+name,sig.names.length===C.arities[i],sig.names);
   ck("Exact guard count "+name,U.count(type,C.expansion.before)===C.counts[i]);
   const expanded=type.split(C.expansion.before).join(C.expansion.after);
   ck("Whole expanded audit inverse "+name,expanded.split(C.expansion.after).join(C.expansion.before)===type);
   ck("No named guard in literal audit "+name,!expanded.includes("DoubleLowGuard"));
   const fq=C.module+"."+name;
   newEntries.push({name,fully_qualified_name:fq,argument_count:C.arities[i],arguments:sig.names,complete_type:type,expanded_audit_type:expanded});
   newAudits.push("example "+expanded+" :=\n  @"+fq+" "+sig.names.join(" ")+"\n\n#check @"+fq+"\n#print axioms "+fq+"\n");
  }
  const oldAudit=I.dependencies[C.key+"_audit"].raw,audit=oldAudit+"\n"+newAudits.join("\n");
  ck("Whole old audit is literal prefix "+C.key,audit.slice(0,oldAudit.length)===oldAudit);
  for(const ep of oldMeta.endpoints){
   ck("Old public declaration literal "+ep.name,U.decl(C.source,ep.name)===U.decl(I.dependencies[C.key+"_source"].raw,ep.name));
   ck("Old complete type literal "+ep.name,U.signature(C.source,ep.name).binderText+" :\n    "+U.signature(C.source,ep.name).returnType.trim()===ep.complete_type);
  }
  const meta={...oldMeta,schema:"p196-cut-eight-four-following-"+C.key+"-endpoints-v2",status:"SOURCE_ONLY_UNCOMPILED",
   source:H.textPin(C.source),audit:H.textPin(audit),endpoints:oldMeta.endpoints.concat(newEntries)};
  out[C.key+"_source"]=C.source;out[C.key+"_audit"]=audit;out[C.key+"_metadata"]=meta;modules.push(meta);
 }
 ck("Actual old caller bytes remain literal",U.signature(aSrc,an).binderText===ap.binderText);
 ck("Actual whole parent retained",U.signature(aSrc,an).returnType.startsWith("("+ap.returnType.trim()+") ∧"));
 ck("New actual wrap case stays conclusion-side",I.fragments.actual_extra.includes("columnSum f W 8=10 →")&&U.signature(aSrc,an).names.length===7);
 ck("Actual original guard used without new premise",I.fragments.actual_proof.includes("hParent.1.2 hPal")&&I.fragments.actual_proof.includes("hGuards 8"));
 for(const token of ["have hFBackNine : backCarry f L 9=1","have hFOutput : output f 9+9=f 9","have hANine : a 9+8=f 9",
  "have hENine : e 9+8=f 9","have hDNine : d 9+7=f 9","hRNine hRNineValue","hRTen hRTenValue"])
  ck("Exact wrapped carry step "+token,proof.includes(token));
 ck("Reflected-bit point keeps actual current back0",I.fragments.bit_public.includes("(hBack : backCarry b L i=0)"));
 ck("Reflected-bit point has all actual map assumptions",I.fragments.bit_public.includes("(hBF : nextColumns b L i=f i)")&&I.fragments.bit_public.includes("(hNG : carry b L=0)"));
 ck("Reflected-bit alternatives are exact",I.fragments.bit_public.includes("(b i=4 ∨ b i=9)")&&I.fragments.bit_public.includes("(b i=6 → backCarry b L (i+1)=1)"));
 const peers=JSON.parse(I.dependencies.parent_peer.raw);
 ck("Current450 source-only authority reused",peers.checks===450&&peers.candidate.generic_source==="96bf5d91c3a7aba836c95746213fec8df2bd2016");
 const data=JSON.parse(I.dependencies.correlation_report.raw);
 ck("Saved necessary projection excludes the two new values",[10,13].every(x=>!data.F9_by_F8["10"].includes(x)));
 ck("No old computation or proof oracle",!proof.includes("retained_states")&&!/\b(sorry|admit|axiom|native_decide|unsafe|by_contra)\b/.test(gSrc+aSrc));
 const findings=[
  "All three previous public declarations and their complete imported audit bodies remain literal.",
  "The two wrapped F9 values10 and13 produce the same A9 values2 and5 as the earlier values1 and4.",
  "The new proof derives F-back9=1 and F-output9+9=F9 from actual carry equations.",
  "The same growing chain gives A9+8=E9+8=F9 and D9+7=F9.",
  "The old S8 guard excludes the resulting D9=3 or6 possibilities exactly as in the unwrapped proof.",
  "The conclusion is F9≠10 and F9≠13 under F8=10, without constraining arbitrary inner carries.",
  "A separate actual nongrowth point turns those two exclusions into B4/B9 reflected-next0 and B6 reflected-next1.",
  "The B9 wrap is treated using its actual current low1 and back0; neither bit is silently replaced.",
  "The actual seven-caller endpoint retains the entire previous result and keeps F8=10 conclusion-side.",
  "Its width and S8 guard come from the same retained actual palindrome, with no new actual premise.",
  "Every literal result type is explicitly normalized, and all seven derivation edits have exact inverses.",
  "Complete new imported examples apply every argument and expand each guard; all old examples remain literal.",
  "The saved projection is not rerun or used as a proof oracle; no old graph, solver or producer is invoked.",
  "The new constraints narrow the K9=5 continuation without excluding either original M8 phase or claiming actual occurrence.",
  "The older128 packet remains immutable source-only history; its author report is not represented as independent or native verification.",
  "Both current modules remain uncompiled source-only candidates, pending independent review and original native evidence."
 ];
 out.provenance={schema:"p196-cut-eight-four-following-wrap-provenance-v1",
  dependencies:Object.fromEntries(Object.entries(I.dependencies).map(([k,v])=>[k,v.pin])),
  append_spans:{generic:gAdd,actual:aAdd},wrap_derivation_edits:I.wrap_edits,
  literal_index_normalizations:normalizations,guard_expansions:ex,
  actions:{host:false,native:false,old_solver:false,old_graph:false,ref:false},
  previous_packet:I.dependencies.previous_packet.pin,
  qualification:"Exact source successor. No frozen predecessor, old source review, original evidence or admission is changed."};
 out.report={schema:"p196-cut-eight-four-following-wrap-author-v1",status:"PASS_AUTHOR_SOURCE_DATA_ONLY_UNCOMPILED",
  checks:records.length,findings:findings.length,records,finding_records:findings,
  modules:modules.map(m=>({module:m.module,source:m.source,audit:m.audit,arities:m.endpoints.map(e=>e.argument_count)})),
  actions:out.provenance.actions};
 return out;
};
