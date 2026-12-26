function verifyNative285HelperRepair(I) {
  "use strict";
  const U=Function(I.byte_utility.source+";return P196RawDataBytes;")();
  const identity=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes));
  const checks=[],check=(name,pass)=>{checks.push({name,pass:!!pass});if(!pass)throw Error(name);};
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b),count=(s,t)=>s.split(t).length-1;
  const old=I.old_files.source.content,S=I.files.source.content;
  const J=JSON.parse(I.files.inverse.content),A=JSON.parse(I.files.api.content),OA=JSON.parse(I.old_files.api.content);
  const T=JSON.parse(I.files.types.content),OT=JSON.parse(I.old_files.types.content);
  const C=JSON.parse(I.files.closure.content),OC=JSON.parse(I.old_files.closure.content),E=JSON.parse(I.files.evidence.content);
  const M="P196.Actual196NongrowthAdjacency.ZeroGapActualSource35NextGrowingOutput";
  const F=I.sources["P196.Foundations.LychrelDigitSums"],audit=I.files.audit.content;
  const bad="NormalizationBridge.outer_large_overflow",good="OverflowNormalizationNine.outer_large_overflow";
  check("selected byte utility exact",identity(I.byte_utility.source).computed_git_blob===I.byte_utility.git_blob);
  for(const [k,f]of Object.entries(I.files)){const z=identity(f.content);check("selected full identity "+k,z.bytes===f.bytes&&z.computed_git_blob===f.git_blob&&z.sha256===f.sha256);}
  for(const [k,f]of Object.entries(I.old_files)){const z=identity(f.content);check("original full identity "+k,z.bytes===f.bytes&&z.computed_git_blob===f.git_blob&&z.sha256===f.sha256);}
  check("original source exact22264",identity(old).computed_git_blob==="22264a3314a5dc9af5a1a1e6137de5bf03ea936d");
  check("selected source exactd109",identity(S).computed_git_blob==="d109976d9f33b38c40453a4758911400c616c729");
  check("accepted Foundation source exact",identity(F).computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
  check("original index unchanged",identity(I.original_source_index.content).computed_git_blob===I.original_source_index.git_blob);
  check("single failed qualifier occurrence",count(old,bad)===1&&count(S,bad)===0&&count(S,good)===1);
  check("every other proof byte preserved",old.replace(bad,good)===S&&S.replace(good,bad)===old);
  check("exact six-byte increase",identity(S).bytes-identity(old).bytes===6);
  check("same source lines",old.split("\n").length===S.split("\n").length);
  check("reported source site247 only",old.split("\n")[246].includes(bad)&&S.split("\n")[246]===old.split("\n")[246].replace(bad,good));
  check("same actual application",S.includes(good+" (columnSum r W) W hrAdm (by omega)"));
  check("derived ten bound immediately retained",S.includes("have hRZero : columnSum r W 0 = 10 := by omega\n  have hrG : carry (columnSum r W) W = 1 :=\n    "+good));
  check("same r admissibility source",old.includes("hrAdm")&&S.includes("NormalizationBridge.canonical_admissible (orbit 196 (k+1)) r W hr"));
  check("no namespace opening mutation",eq(old.match(/^open .+$/gm),S.match(/^open .+$/gm)));
  check("imports literal",eq(old.match(/^import .+$/gm),S.match(/^import .+$/gm)));
  check("options literal",eq(old.match(/^set_option .+$/gm),S.match(/^set_option .+$/gm)));
  check("no new proof bypass",!/\b(?:sorry|admit|native_decide|implemented_by|run_tac)\b/.test(S));
  check("four full modified documents",J.file_count===4&&J.files.length===4);
  let stages=0,positions=0;
  for(const f of J.files){
    check("file full preimage "+f.key,f.before===I.old_files[f.key].content);
    check("file full selected body "+f.key,f.after===I.files[f.key].content);
    let current=f.before;
    for(const q of f.stages){stages++;positions+=q.occurrences;
      check("stage exact preimage "+q.label+" "+f.key,current===q.before);
      check("stage literal forward "+q.label+" "+f.key,count(current,q.find)===q.occurrences&&current.split(q.find).join(q.replace)===q.after);
      check("stage inverse map "+q.label+" "+f.key,q.forward.remove===q.find&&q.forward.insert===q.replace&&q.inverse.remove===q.replace&&q.inverse.insert===q.find);
      check("stage complete identities "+q.label+" "+f.key,identity(q.before).computed_git_blob===q.before_identity.git_blob&&identity(q.after).computed_git_blob===q.after_identity.git_blob);
      current=q.after;
    }
    check("file complete forward "+f.key,current===f.after);
    for(const q of f.stages.slice().reverse()){if(current!==q.after)throw Error("reverse preimage "+f.key);current=current.split(q.replace).join(q.find);if(current!==q.before)throw Error("reverse stage "+f.key);}
    check("file complete inverse "+f.key,current===f.before);
  }
  check("eight stages nine exact positions",stages===8&&positions===9&&J.stage_count===8&&J.position_count===9);
  check("only one Lean source stage",J.files[0].key==="source"&&J.files[0].stages.length===1);
  const declAt=F.indexOf("theorem outer_large_overflow ");
  const declEnd=F.indexOf(" := by",declAt),declHeader=F.slice(declAt,declEnd);
  check("existing public helper full type",declHeader==="theorem outer_large_overflow (q : Nat → Nat) (L : Nat)\n    (ha : Admissible L q) (hlarge : 10 ≤ q 0) : carry q L = 1");
  check("accepted declaration unique",count(F,"theorem outer_large_overflow ")===1);
  check("accepted helper metadata exact",E.accepted_foundation.full_header===declHeader&&E.accepted_foundation.qualified_name===good&&E.accepted_foundation.explicit_arguments===4);
  check("accepted full declaration exact",F.includes(E.accepted_foundation.complete_declaration));
  check("actual namespace opening exact",F.includes(E.accepted_foundation.namespace_opening));
  const scopes=[];
  for(const line of F.slice(0,declAt).split("\n")){
    let m=line.match(/^namespace\s+(\S+)/);if(m)scopes.push(m[1]);
    m=line.match(/^end(?:\s+(\S+))?\s*$/);if(m){if(m[1]){const at=scopes.lastIndexOf(m[1]);if(at>=0)scopes.splice(at);}else scopes.pop();}
  }
  check("actual public qualified namespace",eq(scopes,["OverflowNormalizationNine"]));
  check("failed namespace is not the declaration namespace",E.accepted_foundation.namespace!=="NormalizationBridge");
  check("accepted bound satisfied by ten",10<=10&&S.includes("columnSum r W 0 = 10"));
  const a=A.endpoints.find(x=>x.module===M),oa=OA.endpoints.find(x=>x.module===M);
  check("actual full13 metadata retained",a.arity===13&&oa.arity===13&&eq(a.argument_order,oa.argument_order));
  check("public full header literal",a.full_header===oa.full_header&&S.includes(a.full_header+a.header_delimiter)&&old.includes(a.full_header+a.header_delimiter));
  check("public full result literal",a.full_result===oa.full_result);
  check("complete full example literal",a.full_example_header===oa.full_example_header&&count(audit,a.full_example_header+a.header_delimiter)===1);
  check("unchanged full13 imported audit identity",identity(audit).computed_git_blob==="3ae30c13466874cec9561ea5b670835c3e824ac6"&&a.audit.git_blob==="3ae30c13466874cec9561ea5b670835c3e824ac6");
  check("audit direct public endpoint retained",audit.includes("exact "+a.endpoint)&&audit.includes("#print axioms "+a.endpoint));
  check("source axiom print retained",S.includes("#print axioms "+a.theorem_name));
  check("metadata only source pins changed",I.files.api.content===I.old_files.api.content.split("22264a3314a5dc9af5a1a1e6137de5bf03ea936d").join("d109976d9f33b38c40453a4758911400c616c729").replace('"bytes": 19149','"bytes": 19155').replace("799aa352559fa60e00ba6a8733733f9b01eebadf0942123b677fed3696f02784","00e5110f1809410a930dc1182ad93a1411c47b0a0d7f11743665d8a44c3f54bc"));
  check("all full support definitions unchanged",eq(A.full_support_definitions,OA.full_support_definitions)&&eq(T.full_support_definitions,OT.full_support_definitions));
  check("unaffected generic endpoint literal",eq(A.endpoints.filter(x=>x.module!==M),OA.endpoints.filter(x=>x.module!==M)));
  check("original pair arities11/13 remain",A.fresh_modules===2&&A.full_endpoints===2&&A.total_explicit_arguments===24&&eq(A.endpoints.map(x=>x.arity),[11,13]));
  check("full type file identity-only substitution",I.files.types.content===I.old_files.types.content.replace("22264a3314a5dc9af5a1a1e6137de5bf03ea936d","d109976d9f33b38c40453a4758911400c616c729"));
  for(const key of ["same_parent","retention","generic_calculation","actual_conclusion","copied_proofs","native","runtime_admission"])check("API field unchanged "+key,eq(A[key],OA[key]));
  check("source closure cardinality22 unchanged",C.module_count===22&&OC.module_count===22&&C.rows.length===22&&Object.keys(I.sources).length===22);
  check("source closure roots/order unchanged",eq(C.roots,OC.roots)&&eq(C.ordered,OC.ordered));
  for(const r of C.rows){const z=identity(I.sources[r.module]),o=OC.rows.find(x=>x.module===r.module);
    check("complete selected closure identity "+r.module,z.bytes===r.bytes&&z.computed_git_blob===r.computed_git_blob&&z.sha256===r.sha256);
    if(r.module!==M)check("unchanged sibling source record "+r.module,eq(r,o));
    else check("only failed row identity rebound",eq(r.imports,o.imports)&&r.computed_git_blob===I.files.source.git_blob&&o.computed_git_blob===I.old_files.source.git_blob);
  }
  check("reported failure explicitly parent supplied",E.observed_failure_reported_by==="Root"&&E.this_agent_original_log_fetches===0&&E.this_agent_provider_acquisitions===0&&E.this_agent_native_runs===0);
  check("exact reported unknown identifier",E.diagnostic.line===247&&E.diagnostic.column===4&&E.diagnostic.message==="unknown identifier 'NormalizationBridge.outer_large_overflow'");
  check("exact original log pointer only",E.original_log_git_blob==="3b3fec597c2751d380a609ff4fb813946541e76d");
  check("no future native or carrier authority",Object.values(E.future).every(x=>x===null)&&J.native===null&&A.native===null&&A.runtime_admission===null);
  check("source-only operations",I.operations.pure_js_integrity_and_source_checks===true&&Object.entries(I.operations).filter(([k])=>k!=="pure_js_integrity_and_source_checks").every(([,v])=>v===false));
  return {schema:"p196-native285-helper-namespace-repair-author-checks-v1",status:"PASS",checks_passed:checks.length,checks,
    scope:{changed_lean_modules:1,lean_identifier_replacements:1,source_byte_delta:6,unchanged_actual_arity:13,unchanged_audit:"3ae30c13466874cec9561ea5b670835c3e824ac6",metadata_documents:3,full_file_pairs:4,stages:8,positions:9,source_closure:22},
    operations:I.operations,qualification:"Bounded exact source/type/namespace/inverse checks using the accepted Foundation source. No Lean execution, accepted proof replay, original log/provider acquisition or ref action. Subsequent native outcome remains unknown."};
}
